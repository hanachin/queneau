import BodyIndex

/-! A postcondition on a call with a literal block applies to a retained
    operation. Link the block to its caller and compare the entire
    lexical subtree in the shared, normalized literal pool. -/
namespace Site.Exec.Blocks
open Flow

def child : Part → Option Nat
  | .pick (.literal src _) .. => src.block
  | .decision d .. => d.gate.block
  | .skip c .. => ReturnLaw.literalBlock c.call
  | .identity c .. => ReturnLaw.literalBlock c.load
  | .observed c .. =>
    match c.source with
    | .returned l .. => ReturnLaw.literalBlock l
    | _ => none
  | _ => none

def parent (a : Image) (i : Nat) : Option Nat := do
  let b ← a.bodies[i]?
  let some (j+1) := b.frame.metadata[11]? | none
  return j

-- Only descend via links already checked to point to earlier records.
def under (a : Image) (root i : Nat) : Bool :=
  if i == root then true else
  match parent a i with
  | some j => if _h : j < i then under a root j else false
  | none => false
termination_by i

inductive Inside (a : Image) (root : Nat) : Nat → Prop
  | first : Inside a root root
  | next {i j : Nat} : Inside a root j → parent a i = some j → Inside a root i

def linked (a b : Image) (root i : Nat) :=
  decide (parent a i = parent b i) && (parent a i).all (· < i) &&
    (!under a root i || decide (a.bodies[i]? = b.bodies[i]?))

def same (a b : Image) (owner root : Nat) :=
  decide (a.bodies.size = b.bodies.size) &&
    decide (parent a root = some owner) &&
    decide ((a.bodies[root]? >>= (·.frame.metadata[0]?)) = some 2) &&
    (List.range a.bodies.size).all (linked a b root)

def check (a b : Image) (owner : Nat) (plan : Plan) :=
  plan.all fun t => (child t.part).all (same a b owner)

variable {a b : Image} {owner root i j : Nat} {plan : Plan}

private theorem bounded (p : parent a i = some j) : i < a.bodies.size := by
  rcases Nat.lt_or_ge i a.bodies.size with h | h
  · exact h
  simp [parent,Array.getElem?_eq_none h] at p

private theorem row (ok : same a b owner root) (lt : i < a.bodies.size) :
    parent a i = parent b i ∧ (parent a i).all (· < i) ∧
      (under a root i → a.bodies[i]? = b.bodies[i]?) := by
  simp only [same,Bool.and_eq_true,List.all_eq_true] at ok
  have r := ok.2 i (List.mem_range.mpr lt)
  simp [linked] at r
  exact ⟨r.1.1,r.1.2,fun h => r.2.resolve_left (by simp [h])⟩

theorem descend (ok : same a b owner root) (inside : Inside a root i) :
    i < a.bodies.size ∧ under a root i := by
  induction inside with
  | first =>
    simp only [same,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨bounded ok.1.1.2, by rw [under]; simp⟩
  | @next i j _ p ih =>
    have lt := bounded p
    have order := (row ok lt).2.1
    simp [p] at order
    refine ⟨lt,?_⟩
    rw [under]
    simp [p,order,ih.2]

theorem inside_iff (ok : same a b owner root) : Inside a root i ↔ Inside b root i := by
  have size : a.bodies.size = b.bodies.size := by
    simp only [same,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1
  constructor
  · intro inside
    induction inside with
    | first => exact .first
    | next _ p ih => exact .next ih ((row ok (bounded p)).1.symm.trans p)
  · intro inside
    induction inside with
    | first => exact .first
    | @next i _ _ p ih =>
      have lt : i < a.bodies.size := size.symm ▸ bounded p
      exact .next ih ((row ok lt).1.trans p)

theorem subtree (ok : check a b owner plan) {t : Point} (mem : t ∈ plan)
    (ref : child t.part = some root) (inside : Inside a root i ∨ Inside b root i) :
    parent a root = some owner ∧
    (a.bodies[root]? >>= (·.frame.metadata[0]?)) = some 2 ∧
    ∃ body, a.bodies[i]? = some body ∧ b.bodies[i]? = some body := by
  have h := List.all_eq_true.mp ok t mem
  simp only [ref,Option.all] at h
  obtain ⟨lt,path⟩ := descend h (inside.elim id (inside_iff h).mpr)
  have eq := (row h lt).2.2 path
  simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.2,h.1.2,_,Array.getElem?_eq_getElem lt,eq.symm.trans (Array.getElem?_eq_getElem lt)⟩

end Site.Exec.Blocks
