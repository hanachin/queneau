import Literals

/-! Index literal slots without changing which equal occurrence wins.
    Hashes are only a lookup aid. Keys include the full bytes, fields
    and type flags. The finished IBF graph is independently checked. -/
namespace Site.LiteralIndex

open IBF (Literal)
local instance : Hashable Literal := ⟨fun v => hash (v.tag,v.fields,v.bytes)⟩
abbrev Index := Std.HashMap Literal Nat

def add (d : Index) (v : Literal) (i : Nat) : Index := d.insertIfNew v i

def find (d : Index) (v : Literal) := d[v]?

private def build : List Literal → Nat → Index → Index
  | [],_,d => d
  | v :: tail,i,d => build tail (i+1) (add d v i)

def make (p : Array Literal) := build p.toList 0 ∅

private theorem indexed (xs : List Literal) (i : Nat) (d : Index) (v : Literal) :
    find (build xs i d) v =
      (find d v).orElse fun _ => (xs.findIdx? (fun x => decide (x = v))).map (i+·) := by
  induction xs generalizing i d with
  | nil => simp only [build]; cases find d v <;> rfl
  | cons x xs ih =>
    rw [build,ih]
    simp only [find,add,Std.HashMap.getElem?_insertIfNew,beq_iff_eq,List.findIdx?_cons,decide_eq_true_eq]
    by_cases h : x = v
    · subst x
      cases get : d[v]? with
      | none =>
        have absent : v ∉ d := by simp [Std.HashMap.mem_iff_isSome_getElem?,get]
        simp [absent]
      | some value =>
        have present : v ∈ d := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [get])
        simp [present]
    · simp [h,Option.map_map,Function.comp_def,Nat.add_right_comm,Nat.add_assoc]

theorem same (p : Array Literal) (v : Literal) :
    find (make p) v = p.findIdx? (fun x => decide (x = v)) := by
  rw [make,indexed,← List.findIdx?_toArray (fun x => decide (x = v)) p.toList]
  simp [find,Option.orElse]

private def scan : List Nat → Std.HashSet Nat → Bool
  | [],_ => true
  | i :: xs,seen => !seen.contains i && scan xs (seen.insert i)

def unique (ids : Array Nat) := scan ids.toList ∅

private theorem scanned (xs : List Nat) (seen : Std.HashSet Nat) :
    scan xs seen ↔ xs.Nodup ∧ ∀ i ∈ xs, i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [scan]
  | cons i xs ih =>
    simp only [scan,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      ih,Std.HashSet.mem_insert,beq_iff_eq,List.nodup_cons,List.mem_cons]
    grind

theorem distinct (ids : Array Nat) : unique ids ↔ ids.toList.Nodup := by
  simp [unique,scanned]

end Site.LiteralIndex
