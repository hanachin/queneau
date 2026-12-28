import BodyCheck

/-! The whole-body specification uses linear scans. Construct one
    index per comparison, with a proof that it returns exactly the
    same answer for every input, including duplicate or absent PCs. -/
namespace Site.Exec.Index
open Flow Std

private def words (xs : List Op) : HashMap Nat Op :=
  xs.foldr (fun op m => m.insert op.pc op) ∅

private theorem first (xs : List Op) (pc : Nat) :
    (words xs)[pc]? = xs.find? (·.pc == pc) := by
  induction xs with
  | nil => simp [words]
  | cons op rest ih =>
    change ((words rest).insert op.pc op)[pc]? = _
    rw [HashMap.getElem?_insert,List.find?_cons,ih]
    cases op.pc == pc <;> rfl

private def read (idx : HashMap Nat Op) (pc : Nat) := idx[pc]?

theorem read_eq (b : Body) : read (words b.code.toList) = fetch b := by
  funext pc
  rw [read,first,Array.find?_toList]
  rfl

private def pairs (plan : Plan) : HashSet (Nat × Nat) :=
  .ofList (plan.map fun t => (t.x,t.y))

private def contains (seen : HashSet (Nat × Nat)) : Links := fun x y => seen.contains (x,y)

theorem contains_eq (plan : Plan) : contains (pairs plan) = link plan := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp [contains,pairs,HashSet.contains_ofList,link_iff]

def lookup (b : Body) := read (words b.code.toList)
def relation (plan : Plan) := contains (pairs plan)

theorem lookup_eq (b : Body) : lookup b = fetch b := read_eq b
theorem relation_eq (plan : Plan) : relation plan = link plan := contains_eq plan

private def protect (rows : List Handler) (pc : Nat) :=
  rows.filter fun h => h.start < pc && pc ≤ h.stop

private def handlers (a : Body) := (table a.frame.handlers.toList).getD []

private theorem active_eq (a : Body) : protect (handlers a) = active a := rfl

def validate (m : Nat) (args : List String) (p : Pool) (a b : Body) (plan : Plan) : Bool :=
  let r := contains (pairs plan)
  let l := handlers a
  let k := handlers b
  frameUsing a b r &&
    plan.all (fun t => rowCheck r (protect l t.x) (protect k t.y)) &&
    plan.all (checkUsing (read (words a.code.toList)) (read (words b.code.toList)) m args p a b r)

theorem validate_eq (m : Nat) (args : List String) (p : Pool) (a b : Body) (plan : Plan) :
    validate m args p a b plan = Exec.validate m args p a b plan := by
  simp only [validate,contains_eq,read_eq,active_eq]
  rfl

end Site.Exec.Index
