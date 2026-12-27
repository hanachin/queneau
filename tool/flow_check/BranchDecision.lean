import BranchSimulation
import DecisionContracts
import BodyCompatibility

/-! Only a failed earlier comparison may request this additional
    route. Check every frame, carry both masks, and enforce the same
    operand and declaration screens as a non-projected comparison. -/
namespace Site.Exec.Elision
open Flow Flow.Machine Stack Jumps

structure PlanData where
  plan : Plan
  left : List Nat
  right : List Nat
  used : Nat

structure Pick (m : Nat) (args : List String) (a b : Image) (i : Nat) extends PlanData where
  blocks : Blocks.check a b i plan
  sound :
    (left = [] ∧ Prior m args a.pool (atIndex a i) (atIndex b i) plan right) ∨
    Checked ⟨m,args,a.pool⟩ (atIndex a i) (atIndex b i) plan left right
  jumps : right = [] ∨ Jumps.enabled args ∨ ∀ pc ∈ right, isTest (atIndex b i) pc

def choose (m : Nat) (args : List String) (a b : Image) (i : Nat) :
    Option (Pick m args a b i) := do
  if same : atIndex a i = atIndex b i then
    return ⟨⟨[],[],[],0⟩,by simp [Blocks.check],.inl ⟨rfl,.inl ⟨rfl,by rw [same]; exact .same⟩⟩,.inl rfl⟩
  if let some old := Jumps.choose m args a b i then
    if useOld : old.extra = [] ∨ Jumps.enabled args then
      return ⟨⟨old.plan,[],old.extra,old.used⟩,old.blocks,.inl ⟨rfl,old.sound⟩,useOld.imp_right Or.inl⟩
  let d : Policy := ⟨m,args,a.pool⟩
  let x := atIndex a i
  let y := atIndex b i
  let w ← discover d x y
  let left := cutMarks x y true w
  let right := cutMarks x y false w
  if ok : check d x y w left right ∧ Blocks.check a b i w then
    let h : Checked d x y w left right := ⟨ok.1⟩
    let base := if w.any (fork ·.part) then mode else Jumps.mode
    return ⟨⟨w,left,right,w.foldl (fun n t => n ||| families t.part) base⟩,ok.2,.inr h,
      .inr (by
        by_cases on : Jumps.enabled args
        · exact .inl on
        · right
          intro pc mem
          exact (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (h.facts.2.2.1 pc mem)).2).resolve_left on)⟩
  else none

def data (m : Nat) (args : List String) (a b : Image) (i : Nat) :=
  ((choose m args a b i).map Pick.toPlanData).getD ⟨[],[],[],0⟩

def maps (m : Nat) (args : List String) (a b : Image) : Maps := fun i => (data m args a b i).plan
def leftMask (m : Nat) (args : List String) (a b : Image) : Masks := fun i => (data m args a b i).left
def rightMask (m : Nat) (args : List String) (a b : Image) : Masks := fun i => (data m args a b i).right

def leftDue (m : Nat) (args : List String) (a b : Image) : Masks :=
  obligations a true (maps m args a b) (leftMask m args a b)

def rightDue (m : Nat) (args : List String) (a b : Image) : Masks :=
  obligations b false (maps m args a b) (rightMask m args a b)

def requested (m : Nat) (args : List String) :=
  (m == 4096 && enabled args) || ((m == 4096 || m == Jumps.mode) && Jumps.enabled args)

def family (m : Nat) (args : List String) (a b : Image) (rows : List (Option Nat)) :=
  let uses := fun bit => rows.any fun r => r.any fun n => n &&& bit != 0
  -- A branch table can stand alone in combined mode. Pure jumps can
  -- stand alone only in their dedicated mode. Other families still
  -- pass the same refinement and multi-family checks.
  let branch := m == 4096 && enabled args && uses mode
  (branch || (Jumps.enabled args && uses Jumps.mode)) &&
    familiesOK (if branch then mode else m) a b rows

private def flowOK (m : Nat) (args : List String) (a b : Image) : Bool :=
  requested m args &&
    decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies) &&
    (let rows := (List.range a.bodies.size).map fun i => (choose m args a b i).map (·.used)
     rows.all Option.isSome && family m args a b rows && Compatibility.approved args a (maps m args a b))

def accept (m : Nat) (args : List String) (a b : Image) :=
  flowOK m args a b && Reassignment.screen args a b

variable {m : Nat} {args : List String} {a b : Image}

theorem captures (ok : accept m args a b) : Reassignment.screen args a b :=
  (Bool.and_eq_true_iff.mp ok).2

theorem accepted (ok : accept m args a b) :
    requested m args ∧ Matched m args a b (maps m args a b) (leftMask m args a b) (rightMask m args a b) ∧
    (∀ i, Blocks.check a b i (maps m args a b i)) ∧
    (Jumps.enabled args = false → ∀ i pc, pc ∈ rightMask m args a b i → isTest (atIndex b i) pc) ∧
    Compatibility.approved args a (maps m args a b) := by
  have ok := (Bool.and_eq_true_iff.mp ok).1
  simp only [flowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,
    Function.comp_apply,Option.isSome_map] at ok
  have size := ok.1.2.2.1
  have each (i : Nat) : ∃ c, choose m args a b i = some c := by
    by_cases lt : i < a.bodies.size
    · exact Option.isSome_iff_exists.mp (ok.2.1.1 i (List.mem_range.mpr lt))
    have eq : atIndex a i = atIndex b i := by
      have hi : b.bodies.size ≤ i := by omega
      simp [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt lt),Array.getElem?_eq_none hi]
    simp [choose,eq]
  refine ⟨ok.1.1,⟨ok.1.2.1,size,?_⟩,?_,?_,ok.2.2⟩
  · intro i
    obtain ⟨c,h⟩ := each i
    simp only [maps,leftMask,rightMask,data,h,Option.map_some,Option.getD_some]
    exact c.sound
  · intro i
    obtain ⟨c,h⟩ := each i
    simp only [maps,data,h,Option.map_some,Option.getD_some]
    exact c.blocks
  · intro off i pc mem
    obtain ⟨c,h⟩ := each i
    simp only [rightMask,data,h,Option.map_some,Option.getD_some] at mem
    rcases c.jumps with no | on | branch
    · simp [no] at mem
    · simp [off] at on
    · exact branch pc mem

def evaluate (m : Nat) (args : List String) (inputs : Except String (Option (Image × Image))) :
    Except String (Option Nat) := do
  let some (a,b) ← inputs | return none
  if accept m args a b then
    return some ((a.bodies.zip b.bodies).filter (fun (x,y) => decide (x ≠ y))).size
  return none

def verify (m : Nat) (args : List String) (left right : IBF.Input) :=
  evaluate m args (readPair args left right)

variable {left right : IBF.Input} {n : Nat}

theorem decoded (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b := by
  cases hl : readPair args left right <;>
    simp [verify,evaluate,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i pair
  cases pair <;> simp at ok
  rename_i v
  obtain ⟨a,b⟩ := v
  by_cases h : accept m args a b
  · exact ⟨a,b,rfl,h⟩
  · simp [h] at ok

theorem binary (ok : verify m args left right = .ok (some n)) :
    ∃ a b, readPair args left right = .ok (some (a,b)) ∧ accept m args a b ∧
      ∀ {H : Type} (host : Host H) (i x y : Nat) (s : State H),
        ((x = 0 ∧ y = 0) ∨
          (x,y) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Demands args a (maps m args a b) host (start i x s) →
        (∀ j, ControlsAt a host j) → (∀ j, ControlsAt b host j) →
        Silent a host (leftMask m args a b) (leftDue m args a b) (start i x s) →
        Silent b host (rightMask m args a b) (rightDue m args a b) (start i y s) →
        VisibleAgreement a b host (leftMask m args a b) (rightMask m args a b)
          (start i x s) (start i y s) := by
  obtain ⟨a,b,read,pass⟩ := decoded ok
  have h := (accepted pass).2.1
  refine ⟨a,b,read,pass,?_⟩
  intro H host i x y s entry need ca cb qa qb
  apply visibleAgreement (simulation h _ need ca cb qa qb)
  refine ⟨.nil,.pc ?_⟩
  rcases entry with ⟨rfl,rfl⟩ | option
  · exact (h.connections.bodies i).entry
  · exact (h.connections.bodies i).optional.2 _ option

def dispatch (m : Nat) (args : List String) (prior : Option Batch.Saved) (left right : IBF.Input) :
    Except String (Option Nat) × Option Batch.Saved :=
  let previous := Compatibility.dispatch m args prior left right
  if requested m args then
    match previous.1 with
    | .ok none =>
      let (inputs,next) := Batch.inputs args previous.2 left right
      (evaluate m args inputs,some next)
    | _ => previous
  else previous

theorem dispatch_sound {prior : Option Batch.Saved}
    (ok : (dispatch m args prior left right).1 = .ok (some n)) :
    (Compatibility.dispatch m args prior left right).1 = .ok (some n) ∨
      verify m args left right = .ok (some n) := by
  unfold dispatch at ok
  dsimp only at ok
  split at ok
  · split at ok
    · right
      simpa only [Batch.inputs_eq,verify] using ok
    · exact .inl ok
  · exact .inl ok

end Site.Exec.Elision
