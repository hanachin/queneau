import ArrayIndex

namespace ArrayIndex

-- Distinguish universally valid offsets from coincidental equal elements.
example (n : Nat) : position n (n - (1 : Int)) = position n (-1) := by
  apply Classical.byContradiction
  intro diff
  have := (position_diff n 1 (by decide)).mp diff
  omega

example (k : Nat) (h : 2 ≤ k) :
    position (k-1) ((↑(k-1) : Int) - k) ≠ position (k-1) (-(k : Int)) :=
  (position_diff _ k (by omega)).mpr (by omega)

example (n : Nat) (s : Int) : slice n s (n - (2 : Int)) false = slice n s (-2) false := by
  apply Classical.byContradiction
  intro diff
  have := (slice_diff n 2 (by decide) s false).mp diff
  simp at this
  omega

end ArrayIndex
