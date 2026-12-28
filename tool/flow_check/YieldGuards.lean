import GuardIBF
import YieldLaw

/-! Ordinary blocks: attach declared facts to positional parameters on
    each entry, then check complete traces with the existing guard rules. -/
namespace YieldGuards
open Flow Machine GuardFlow
open GuardIBF (depth work frames)

-- The call operand references this particular block, not just a method
-- with the same spelling somewhere in the containing ISeq.
def caller (a b : IBF.Raw) (i : Nat) (x : IBF.Body) : Option String := do
  let some (j+1) := x.frame.metadata[11]? | none
  guard (j < i && decide (a.records[j]? = b.records[j]?))
  let parent ← Site.program (Array.range a.literals.size) (← a.records[j]?)
  let [mid] := parent.code.toList.filterMap (fun op => match op.label with
    | ⟨"send",_,[.call (k+1) _ _ _,.word block]⟩ => if block == i+1 then some k else none
    | _ => none) | none
  let name ← Site.sym a.literals mid
  guard (!name.isEmpty && !name.contains ':')
  return name

-- Only plain required positional parameters. Local slot zero in the
-- machine is getlocal_WC_0 3, the LAST entry in the IBF local table.
def plain (x : IBF.Body) : Bool :=
  match x.frame.metadata.toList with
  | 2 :: flags :: size :: n :: _ =>
    [1,129].contains flags && size == n && n > 0 && n ≤ x.frame.locals.size
  | _ => false

def parameter (p : Pool) (x : IBF.Body) (slot : Nat) : Option String := do
  let locals := x.frame.locals
  guard (slot < locals.size)
  let i := locals.size - 1 - slot
  guard (i < (← x.frame.metadata[3]?))
  let name ← Site.sym p (← locals[i]?)
  guard (!name.isEmpty && !name.contains ':')
  return name

def entry (args : List String) (visit : String) (p : Pool) (x : IBF.Body) : Facts.Env :=
  { locals := fun i =>
      match parameter p x i with
      | none => {}
      | some name =>
        let t := args.contains (Repeat.inputKey visit name true)
        ⟨t,t || args.contains (Repeat.inputKey visit name false),false⟩ }

variable {H : Type} {args : List String} {visit : String} {p : Pool} {x y : IBF.Body}

def Inputs (args : List String) (visit : String) (p : Pool) (x : IBF.Body) (s : State H) :=
  ∀ i name, parameter p x i = some name →
    YieldLaw.Promised args visit name (s.locals[i]?.getD .nil)

theorem initial {s : State H} (ok : Inputs args visit p x s) :
    Facts.Holds (entry args visit p x) s := by
  refine ⟨trivial,?_,by simp [entry],(Facts.empty s).aliases⟩
  intro i
  cases h : parameter p x i with
  | none => simp [entry,h,Facts.Info.ok]
  | some name =>
    have given := ok i name h
    simp only [entry,h,Facts.Info.ok,Bool.or_eq_true,List.contains_iff_mem]
    exact ⟨fun a => (given.1 a).2,(fun a => a.elim (fun b => (given.1 b).1) given.2),by simp⟩

-- Only a normal return can request another entry. The next arguments
-- and heap can depend on both the result and all preceding side effects.
abbrev BodyRun (H : Type) := State H → Log H
abbrev Next (H : Type) := Value → State H → Option (State H)

def resume (next : Next H) : Log H → Option (State H)
  | .emit _ t => resume next t
  | .stop (.returned v s) => next v s
  | _ => none

def atEntry (run : BodyRun H) (next : Next H) (start : Option (State H)) :
    Nat → Option (State H)
  | 0 => start
  | k+1 => (atEntry run next start k).bind (fun s => resume next (run s))

def Repeated (left right : BodyRun H) (input : State H → Prop) :=
  ∀ next start, (∀ k s, atEntry left next start k = some s → input s) →
    ∀ k, atEntry left next start k = atEntry right next start k ∧
      (atEntry left next start k).map left = (atEntry right next start k).map right

theorem compose {left right : BodyRun H} {input : State H → Prop}
    (same : ∀ s, input s → left s = right s) : Repeated left right input := by
  intro next start ok k
  induction k with
  | zero =>
    refine ⟨rfl,?_⟩
    cases h : start with
    | none => rfl
    | some s => exact congrArg some (same s (ok 0 s h))
  | succ k ih =>
    have eq : atEntry left next start (k+1) = atEntry right next start (k+1) := by
      simpa [atEntry,Option.bind_map] using congrArg (fun t => t.bind (resume next)) ih.2
    refine ⟨eq,?_⟩
    rw [← eq]
    cases h : atEntry left next start (k+1) with
    | none => rfl
    | some s => exact congrArg some (same s (ok _ s h))

def Agreement (args : List String) (visit : String) (p : Pool) (x y : IBF.Body) :=
  ∃ xs ys, Linear.Program x xs ∧ Linear.Program y ys ∧
    ∀ {H : Type} (rt : Runtime H), Facts.Allocations p rt →
      ∀ n m, 2*depth < n → 2*depth < m →
      Repeated (fun s => project (Linear.execute xs (step p rt) n (some 0) s))
               (fun s => project (Linear.execute ys (step p rt) m (some 0) s))
               (Inputs args visit p x)

def Evidence (args : List String) (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) :=
  ∃ visit, caller a b i x = some visit ∧ caller b a i y = some visit ∧
    ("sync-yield:" ++ visit) ∈ args ∧ plain x ∧ plain y ∧
    Images.supported x ∧ Images.supported y ∧ frames x.frame y.frame ∧
    Agreement args visit a.literals x y

def check (args : List String) (a b : IBF.Raw) (i : Nat) (x y : IBF.Body) :
    Option (PLift (Evidence args a b i x y)) := do
  match hx : caller a b i x, hg : Linear.graph x, hh : Linear.graph y with
  | some visit, some g, some h =>
    if ha : caller b a i y = some visit ∧ ("sync-yield:" ++ visit) ∈ args ∧
        plain x ∧ plain y ∧ Images.supported x ∧ Images.supported y ∧ frames x.frame y.frame then
      if wf : wellFormed g ∧ wellFormed h then
        let result ← walk a.literals g h depth work (entry args visit a.literals x) 0 0
        return ⟨by
          obtain ⟨hy,sync,px,py,sx,sy,f⟩ := ha
          obtain ⟨xs,ix,lg⟩ := Linear.program hg (shape.mp wf.1)
          obtain ⟨ys,iy,lh⟩ := Linear.program hh (shape.mp wf.2)
          refine ⟨visit,hx,hy,sync,px,py,sx,sy,f,xs,ys,ix,iy,?_⟩
          intro H rt alloc n m en em
          apply compose
          intro s ok
          rw [Linear.simulation lg,Linear.simulation lh]
          exact result.property rt alloc s (initial ok) n m en em⟩
    none
  | _, _, _ => none

def batch (a b : IBF.Raw) (args : List String) : Bool :=
  decide (a.literals = b.literals ∧ a.records.length = b.records.length ∧ a.records ≠ b.records) &&
    (a.records.zip b.records).zipIdx.all fun ((x,y),i) =>
      decide (x = y) || (check args a b i x y).isSome

def verify (args : List String) (left right : IBF.Input) : Except String (Option Nat) := do
  let a ← IBF.decode left
  let b ← IBF.decode right
  if batch a b args then
    return some ((a.records.zip b.records).filter (fun (x,y) => decide (x ≠ y))).length
  return none

theorem binary {args : List String} {left right : IBF.Input} {n : Nat}
    (ok : verify args left right = .ok (some n)) :
    ∃ a b, IBF.decode left = .ok a ∧ IBF.decode right = .ok b ∧
      a.literals = b.literals ∧ a.records.length = b.records.length ∧ a.records ≠ b.records ∧
      ∀ x y i, ((x,y),i) ∈ (a.records.zip b.records).zipIdx →
        x = y ∨ Evidence args a b i x y := by
  cases hl : IBF.decode left <;> cases hr : IBF.decode right <;>
    simp [verify, hl, hr, bind, Except.bind, pure, Except.pure] at ok
  rename_i a b
  by_cases h : batch a b args
  · simp only [batch,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine ⟨a,b,rfl,rfl,h.1.1,h.1.2.1,h.1.2.2,?_⟩
    intro x y i atIndex
    have accepted := h.2 _ atIndex
    simp only [Bool.or_eq_true,decide_eq_true_eq] at accepted
    rcases accepted with eq | someProof
    · exact .inl eq
    obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp someProof
    exact .inr proof.down
  · simp [h] at ok

end YieldGuards
