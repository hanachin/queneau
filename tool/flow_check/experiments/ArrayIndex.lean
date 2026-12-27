import Std

/-! Exploratory arithmetic only. Assume one stable Array, an integer offset,
    ordinary built-in operations and no exception during range construction.
    The functions compute positions, independent of the values in the Array. -/
namespace ArrayIndex

def adjust (size : Nat) (i : Int) : Int :=
  if i < 0 then size + i else i

-- internal/array.h, rb_ary_entry_internal
def position (size : Nat) (i : Int) : Option Int :=
  let pos := adjust size i
  if 0 ≤ pos ∧ pos < size then some pos else none

theorem position_diff (n k : Nat) (positive : k > 0) :
    position n (n - (k : Int)) ≠ position n (-(k : Int)) ↔ n < k ∧ k ≤ 2*n := by
  simp only [position, adjust]
  repeat' split
  all_goals simp <;> omega

-- range.c, rb_range_component_beg_len, err = 0. Include the endpoint
-- for .., exclude it for ... . Cap at the size before taking the length.
def slice (size : Nat) (start finish : Int) (inclusive : Bool) : Option (Int × Int) :=
  let b := adjust size start
  let e := min (size : Int) (adjust size finish + (if inclusive then 1 else 0))
  if b < 0 ∨ size < b then none else some (b, max 0 (e-b))

theorem slice_diff (n k : Nat) (positive : k > 0) (start : Int) (incl : Bool) :
    slice n start (n - (k : Int)) incl ≠ slice n start (-(k : Int)) incl ↔
      n < k ∧ 0 ≤ adjust n start ∧ adjust n start ≤ n ∧
      adjust n start < 2 * (n : Int) - k + (if incl then 1 else 0) := by
  unfold slice
  have neg : -(k : Int) < 0 := by omega
  simp only [adjust, if_pos neg]
  repeat' split
  all_goals simp <;> omega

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
