import BodyBlocks

/-! Production entry point. A successful body comparison still supplies
    the original Site certificate, with the very same family mask. -/
namespace Site.Exec

def result (m : Nat) (args : List String) (a b : Image) (i : Fin a.bodies.size) : Option Nat := do
  let x ← a.bodies[i.val]?
  let y ← b.bodies[i.val]?
  let cert ← pair m args a.pool x y
  if x = y then return cert.used
  let plan ← schedule x y cert.hints
  unless Index.validate m args a.pool x y plan && Blocks.check a b i.val plan do none
  return cert.used

def check (m : Nat) (args : List String) (a b : Image) : Bool :=
  decide (a.pool = b.pool ∧ a.bodies.size = b.bodies.size ∧ a.bodies ≠ b.bodies) &&
    (let rows := (List.finRange a.bodies.size).map (result m args a b)
     rows.all Option.isSome && familiesOK m a b rows)

def verify (m : Nat) (args : List String) (x y : IBF.Input) : Except String (Option Nat) := do
  let some a ← readFor args x | return none
  let some b ← readFor args y | return none
  if check m args a b then
    return some ((a.bodies.zip b.bodies).filter (fun (l,r) => decide (l ≠ r))).size
  return none

variable {m : Nat} {args : List String} {a b : Image}

-- The same executable plan is available to independent clients which
-- discharge the conditional obligations for a concrete runtime.
def selected (m : Nat) (args : List String) (p : Pool) (x y : Body) : Plan :=
  if x = y then [] else
    ((pair m args p x y).bind fun cert => schedule x y cert.hints).getD []

def Certified (m : Nat) (args : List String) (a b : Image) (i : Fin a.bodies.size) :=
  ∃ x y, a.bodies[i.val]? = some x ∧ b.bodies[i.val]? = some y ∧
    Blocks.check a b i.val (selected m args a.pool x y) ∧
    (x = y ∨ Verified m args a.pool x y (selected m args a.pool x y))

private theorem row {i : Fin a.bodies.size} (ok : (result m args a b i).isSome) :
    Site.result m args a b i = result m args a b i ∧ Certified m args a b i := by
  unfold Site.result result at *
  simp only [Index.validate_eq] at *
  cases hx : a.bodies[i.val]? <;> cases hy : b.bodies[i.val]? <;>
    rw [hx,hy] at ok <;> try contradiction
  rename_i x y
  cases h : pair m args a.pool x y with
  | none => simp [h] at ok
  | some cert =>
    by_cases same : x = y
    · exact ⟨by simp [same],x,y,hx,hy,by simp [selected,same,Blocks.check],.inl same⟩
    cases hs : schedule x y cert.hints with
    | none => simp [h,hs,same] at ok
    | some plan =>
      by_cases valid : validate m args a.pool x y plan && Blocks.check a b i.val plan
      · simp only [Bool.and_eq_true] at valid
        obtain ⟨proof,blocks⟩ := valid
        exact ⟨by simp [h,hs,same,proof,blocks],x,y,hx,hy,by simp [selected,same,h,hs,blocks],
          .inr (by simp [selected,same,h,hs]; exact sound proof)⟩
      · simp [h,hs,same] at ok
        simp_all

theorem checked (ok : check m args a b) :
    Site.check m args a b ∧ ∀ i : Fin a.bodies.size, Certified m args a b i := by
  have all : ∀ i : Fin a.bodies.size, (result m args a b i).isSome := by
    intro i
    have hi : i ∈ List.finRange a.bodies.size :=
      List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
    simp only [check,Bool.and_eq_true,List.all_map,List.all_eq_true,Function.comp_apply] at ok
    exact ok.2.1 i hi
  have same : Site.result m args a b = result m args a b :=
    funext fun i => (row (all i)).1
  refine ⟨?_,fun i => (row (all i)).2⟩
  unfold Site.check
  rw [same]
  exact ok

-- No loss of Site.binary_windows. In addition, every changed body
-- has the whole-execution theorem, for normal and optional entries.
theorem binary {left right : IBF.Input} {n : Nat}
    (ok : verify m args left right = .ok (some n)) :
    Site.verify m args left right = .ok (some n) ∧
    ∃ a b, readFor args left = .ok (some a) ∧ readFor args right = .ok (some b) ∧
      Evidence m args a b ∧ ∀ i : Fin a.bodies.size, Certified m args a b i := by
  cases hl : readFor args left <;> simp [verify,hl,bind,Except.bind,pure,Except.pure] at ok
  rename_i a
  cases a <;> simp at ok
  rename_i a
  cases hr : readFor args right <;> simp [hr] at ok
  rename_i b
  cases b <;> simp at ok
  rename_i b
  by_cases h : check m args a b
  · obtain ⟨old,all⟩ := checked h
    refine ⟨?_,a,b,rfl,rfl,evidence old,all⟩
    simp [Site.verify,hl,hr,bind,Except.bind,pure,Except.pure,old]
    simpa [h] using ok
  · simp [h] at ok

end Site.Exec
