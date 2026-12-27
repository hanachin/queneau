import Std

/-! Assume one stable Array, an integer offset,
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

-- The kind of observation is fixed across the rewrite. An empty
-- slice is some (i, 0). This is distinct from an invalid start.
inductive Form where
  | item
  | range (start : Int) (inclusive : Bool)
  deriving DecidableEq, Repr

def Form.address : Form → Nat → Int → Option (Int × Int)
  | .item,n,i => (position n i).map (·,1)
  | .range s incl,n,i => slice n s i incl

abbrev Form.same (form : Form) (k n : Nat) :=
  form.address n (n - (k : Int)) = form.address n (-(k : Int))

-- For all three forms, if there is a counterexample, k-1 is one.
-- For a negative start both the start and the upper bound move, but
-- the latter moves twice as fast until the endpoint becomes nonnegative.
theorem witness (form : Form) (k : Nat) (pos : 0 < k) :
    form.same k (k-1) ↔ ∀ n, form.same k n := by
  refine ⟨fun limit n => ?_,fun h => h _⟩
  cases form with
  | item =>
    by_cases h : k = 1
    · have same : position n (n - (k : Int)) = position n (-(k : Int)) := by
        apply Classical.byContradiction
        intro diff
        have := (position_diff n k pos).mp diff
        omega
      simp [Form.same,Form.address,same]
    · have bad := (position_diff (k-1) k pos).mpr (by omega)
      simp [Form.same,Form.address,Option.map_inj_right] at limit
      exact False.elim (bad limit)
  | range s incl =>
    change slice _ _ _ _ = slice _ _ _ _ at limit ⊢
    apply Classical.byContradiction
    intro diff
    have h := (slice_diff n k pos s incl).mp diff
    apply ((slice_diff (k-1) k pos s incl).mpr _) limit
    unfold adjust at h ⊢
    by_cases neg : s < 0 <;> simp only [neg,if_true,if_false] at h ⊢ <;> omega

def Form.uniform (form : Form) (k : Nat) :=
  decide (0 < k) && decide (form.same k (k-1))

theorem uniform_iff (form : Form) (k : Nat) :
    form.uniform k ↔ 0 < k ∧ ∀ n, form.same k n := by
  simp only [Form.uniform,Bool.and_eq_true,decide_eq_true_eq]
  by_cases pos : 0 < k
  · rw [witness _ _ pos]
  · simp [pos]

end ArrayIndex
