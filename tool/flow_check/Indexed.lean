import Flow

/-! Index PCs and witness pairs once per graph. The executable uses this
    implementation. Its result equals the list-based specification even
    for graphs with duplicate keys or dangling edges. -/
namespace Flow.Indexed
open Std

abbrev Nodes := HashMap Nat Node
abbrev Pairs := HashSet (Nat × Nat)

private def unique (seen : HashSet Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !seen.contains k && unique (seen.insert k) ks

private theorem unique_spec (ks : List Nat) (seen : HashSet Nat) :
    unique seen ks = true ↔ ks.Nodup ∧ ∀ x ∈ ks, x ∉ seen := by
  induction ks generalizing seen with
  | nil => simp [unique]
  | cons k ks ih =>
    simp only [unique, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      HashSet.contains_iff_mem, ih, List.nodup_cons, List.forall_mem_cons, HashSet.mem_insert,
      beq_iff_eq]
    constructor
    · rintro ⟨fresh, nd, rest⟩
      exact ⟨⟨fun hk => rest k hk (.inl rfl), nd⟩, fresh, fun x hx h => rest x hx (.inr h)⟩
    · rintro ⟨⟨h, nd⟩, fresh, rest⟩
      refine ⟨fresh, nd, fun x hx => ?_⟩
      rintro (rfl | mem)
      · exact h hx
      · exact rest x hx mem

private theorem lookup (g : Graph) (nd : (g.map Prod.fst).Nodup) (k : Nat) :
    (HashMap.ofList g)[k]? = g.lookup k := by
  cases eq : g.lookup k with
  | none =>
    apply HashMap.getElem?_ofList_of_contains_eq_false
    simp only [← Bool.not_eq_true, List.contains_iff_mem, List.mem_map]
    rintro ⟨p, mem, key⟩
    have neq := List.lookup_eq_none_iff.mp eq p mem
    simp [key] at neq
  | some v =>
    apply HashMap.getElem?_ofList_of_mem (k := k) (by simp)
    · simpa [List.nodup_iff_pairwise_ne, List.pairwise_map] using nd
    · obtain ⟨l, r, he, _⟩ := List.lookup_eq_some_iff.mp eq
      simp [he]

private def edges (pairs : Pairs) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => pairs.contains (x,y) && edges pairs xs ys
  | _, _ => false

private def row (left right : Nodes) (pairs : Pairs) (p : Nat × Nat) : Bool :=
  match left[p.1]?, right[p.2]? with
  | some u, some v => decide (u.label = v.label) && edges pairs u.edges v.edges
  | _, _ => false

private def valid (g : Graph) (m : Nodes) : Bool :=
  unique ∅ (g.map Prod.fst) && g.all fun (_, n) => n.edges.all fun k => m[k]?.isSome

def check (a b : Graph) (r : Relation) : Bool :=
  let left := HashMap.ofList a
  let right := HashMap.ofList b
  let pairs := HashSet.ofList r
  valid a left && valid b right && pairs.contains (0,0) && r.all (row left right pairs)

private theorem member (r : Relation) (p : Nat × Nat) :
    r.contains p = decide (p ∈ r) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem edges_eq (r : Relation) (xs ys : List Nat) :
    edges (HashSet.ofList r) xs ys = checkEdges r xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [edges, checkEdges, ih, HashSet.contains_ofList]

theorem check_eq (a b : Graph) (r : Relation) : check a b r = checkGraph a b r := by
  have keys (g : Graph) : unique ∅ (g.map Prod.fst) = decide (g.map Prod.fst).Nodup := by
    apply Bool.eq_iff_iff.mpr
    simp [unique_spec]
  by_cases ha : (a.map Prod.fst).Nodup
  · by_cases hb : (b.map Prod.fst).Nodup
    · have rows : row (HashMap.ofList a) (HashMap.ofList b) (HashSet.ofList r) = checkRow a b r := by
        funext p
        simp only [row, checkRow, lookup a ha, lookup b hb, edges_eq]
        cases a.lookup p.1 <;> cases b.lookup p.2 <;> rfl
      simp only [check, checkGraph, valid, keys, wellFormed, rows,
        lookup a ha, lookup b hb, HashSet.contains_ofList, member]
    · simp [check, checkGraph, valid, keys, wellFormed, hb]
  · simp [check, checkGraph, valid, keys, wellFormed, ha]

end Flow.Indexed
