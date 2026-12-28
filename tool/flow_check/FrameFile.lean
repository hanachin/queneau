import FrameParent
import ClosedGuards

/-! Preserve the original pool, all call data and frame identities. Use
    the shared word decoder with identity object numbers. No catalog,
    external declarations, inferred facts or provider answers enter here. -/
namespace Site.Exec.Frames
open Flow Flow.Machine Stack

def project (raw : IBF.Raw) : Option Image := do
  let ids := Array.range raw.literals.size
  linkBodies (← raw.records.toArray.mapM (decodeBody true ids)) raw.literals

def compatible (x y : IBF.Body) :=
  let f := x.frame
  let g := y.frame
  let header := f.metadata.setIfInBounds 19 (g.metadata[19]?.getD 0)
  decide (x.count = y.count ∧ x.calls = y.calls ∧
    {f with handlers := g.handlers, optional := g.optional, metadata := header} = g)

def screen (x y : IBF.Raw) :=
  decide (x.literals = y.literals ∧ x.records.length = y.records.length) &&
    (x.records.zip y.records).all (fun (l,r) => compatible l r)

def proposal (a b : Body) : List Span :=
  if a = b then [] else (propose a b).getD []

def edited (xs : List Span) := xs.any fun t =>
  match t.change with
  | .shift .. | .tail .. => true
  | _ => false

def linkedBody (a b : Image) (i : Nat) :=
  let l := atIndex a i
  let r := atIndex b i
  if l = r then true
  else
    let xs := proposal l r
    edited xs && validate a.pool l r xs && xs.all (Parent.checked a b i)

def accept (a b : Image) :=
  decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies) &&
    (List.finRange a.bodies.size).all fun i => linkedBody a b i.val

def inspect (x y : IBF.Raw) : Option (Image × Image) := do
  unless screen x y do none
  let a ← project x
  let b ← project y
  if accept a b then some (a,b) else none

def count (a b : Image) := ((a.bodies.zip b.bodies).filter fun (l,r) => decide (l ≠ r)).size

def compare (x y : IBF.Raw) : Option Nat := do
  let (a,b) ← inspect x y
  if count a b > 0 then some (count a b) else none

def verify (left right : IBF.Input) : Except String (Option Nat) := do
  return compare (← IBF.decode left) (← IBF.decode right)

def maps (a b : Image) : Maps :=
  fun i => points (proposal (atIndex a i) (atIndex b i))

variable {a b : Image} {x y : IBF.Raw}

theorem preserved (ok : screen x y) : x.literals = y.literals ∧
    x.records.length = y.records.length ∧
    ∀ pair ∈ x.records.zip y.records, pair.1.count = pair.2.count ∧
      pair.1.calls = pair.2.calls ∧ compatible pair.1 pair.2 := by
  simp only [screen,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  rintro ⟨l,r⟩ mem
  have h : compatible l r := ok.2 _ mem
  have copy := h
  simp only [compatible,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,copy⟩

theorem accepted (ok : inspect x y = some (a,b)) :
    screen x y ∧ project x = some a ∧ project y = some b ∧ accept a b := by
  by_cases pass : screen x y
  · simp [inspect,pass,Option.bind_eq_some_iff] at ok
    obtain ⟨l,left,r,right,h,rfl,rfl⟩ := ok
    exact ⟨pass,left,right,h⟩
  · simp [inspect,pass] at ok

def Addresses (a b : Image) :=
  ∀ i : Fin a.bodies.size, ∀ t ∈ proposal (atIndex a i.val) (atIndex b i.val),
    ∀ l n k, t.change = .shift l (.parent n) k →
      ∃ addr, Parent.valid a i.val t.u n k addr ∧ Parent.valid b i.val t.v n k addr

private theorem memberIndex {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩

theorem addresses (ok : accept a b) : Addresses a b := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true] at ok
  intro i t member l n k moved
  have valid := ok.2 i (memberIndex i)
  simp only [linkedBody] at valid
  split at valid
  · rename_i eq
    simp [proposal,eq] at member
  · simp only [Bool.and_eq_true,List.all_eq_true] at valid
    exact Parent.same (valid.2 t member) moved

theorem linked (ok : accept a b) :
    Connections a b (maps a b) ∧ Steps a b (maps a b) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨pool,len,_⟩,all⟩ := ok
  have each (i : Nat) :
      FrameMap (atIndex a i) (atIndex b i) (maps a b i) ∧
      ∀ {H : Type} (view : View H) (rt : Services H) j k, links (maps a b i) j k → ∀ s log,
        Transit a.pool (withParent view rt) (atIndex a i) (atIndex b i)
          (links (maps a b i)) localOp j k s log := by
    by_cases eq : atIndex a i = atIndex b i
    · simp only [maps,eq,proposal,if_true,points,List.map_nil]
      have reflPair : Pair 0 [] a.pool (atIndex b i) (atIndex b i) [] := .same
      exact ⟨reflPair.frameMap,fun v rt _ _ found _ _ =>
        reflPair.transit (rt := withParent v rt) found (by simp)⟩
    have hi : i < a.bodies.size := by
      apply Classical.byContradiction
      intro h
      have hk : b.bodies.size ≤ i := len ▸ Nat.le_of_not_lt h
      apply eq
      simp only [atIndex,Array.getElem?_eq_none (Nat.le_of_not_lt h),Array.getElem?_eq_none hk]
    have valid := all _ (memberIndex (⟨i,hi⟩ : Fin a.bodies.size))
    simp only [linkedBody,eq,if_false,Bool.and_eq_true] at valid
    exact checked valid.1.2
  exact ⟨⟨pool,len,fun i => (each i).1⟩,fun u i => (each i).2 (u.parent i) (service u.host i)⟩

def entry (i pc : Nat) (s : State H) : Run H := (Stack.start i pc s,[])

theorem binary {left right : IBF.Input} {n : Nat} (ok : verify left right = .ok (some n)) :
    ∃ x y a b, IBF.decode left = .ok x ∧ IBF.decode right = .ok y ∧
      screen x y ∧ project x = some a ∧ project y = some b ∧ count a b = n ∧ 0 < n ∧
      Addresses a b ∧ Connections a b (maps a b) ∧ Steps a b (maps a b) ∧
      ∀ {H : Type} (u : Engine H) i j k (s : State H),
        ((j = 0 ∧ k = 0) ∨ (j,k) ∈ (entries (atIndex a i)).zip (entries (atIndex b i))) →
        Agreement a b u (entry i j s) (entry i k s) := by
  cases hl : IBF.decode left <;> cases hr : IBF.decode right <;>
    simp [verify,hl,hr,bind,Except.bind,pure,Except.pure] at ok
  rename_i x y
  unfold compare at ok
  obtain ⟨⟨a,b⟩,found,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pass,pa,pb,proof⟩ := accepted found
  obtain ⟨conn,steps⟩ := linked proof
  simp at done
  refine ⟨x,y,a,b,rfl,rfl,pass,pa,pb,done.2,done.2 ▸ done.1,addresses proof,conn,steps,?_⟩
  intro H u i j k s h
  apply agreement conn steps
  refine ⟨⟨.nil,.pc ?_⟩,rfl⟩
  rcases h with ⟨rfl,rfl⟩ | option
  · exact (conn.bodies i).entry
  · exact (conn.bodies i).optional.2 _ option

-- The original guard proof stays first. Reuse its decoded images.
def guards (left right : IBF.Input) : Except String (Option Nat) := do
  let x ← IBF.decode left
  let y ← IBF.decode right
  unless x.literals = y.literals do return none
  if let some n := ClosedGuards.rows x y 0 x.records y.records then return some n
  return compare x y

theorem guards_sound {left right : IBF.Input} {n : Nat} (ok : guards left right = .ok (some n)) :
    ClosedGuards.verify left right = .ok (some n) ∨ verify left right = .ok (some n) := by
  cases hl : IBF.decode left <;> cases hr : IBF.decode right <;>
    simp [guards,ClosedGuards.verify,verify,hl,hr,bind,Except.bind,pure,Except.pure] at ok ⊢
  split at ok
  · split at ok <;> simp_all
  · simp at ok

end Site.Exec.Frames
