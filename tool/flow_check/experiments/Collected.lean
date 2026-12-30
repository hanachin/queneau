import BodyContext

namespace Site.Exec.Stack.Context

-- The reverse of contained. Each emitted claim comes from one of
-- the inputs, not merely from an overapproximation of the output.
theorem sourceOfMember {α β : Type} {f : α → Option (List β)} {xs : List α} {ys : List β} {y : β}
    (ok : collect f xs = some ys) (mem : y ∈ ys) :
    ∃ x ∈ xs, ∃ zs, f x = some zs ∧ y ∈ zs := by
  induction xs generalizing ys with
  | nil => simp [collect] at ok; subst ys; contradiction
  | cons x xs ih =>
    simp [collect,Option.bind_eq_some_iff] at ok
    obtain ⟨first,found,last,more,rfl⟩ := ok
    rcases List.mem_append.mp mem with here | later
    · exact ⟨x,by simp,first,found,here⟩
    · obtain ⟨z,h,rest⟩ := ih more later
      exact ⟨z,by simp [h],rest⟩

#print axioms sourceOfMember

end Site.Exec.Stack.Context
