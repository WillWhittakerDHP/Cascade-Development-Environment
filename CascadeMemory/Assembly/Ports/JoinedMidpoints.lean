import Mathlib.Tactic

/-!
# Joining the midpoints of two series pairs

`parallelSum a b = a b / (a + b)` is the resistance of `a` and `b` in parallel.  Two branches, `a` then `c` and `b` then
`d`, have together the resistance `parallelSum (a + c) (b + d)`; with their midpoints joined it is
`parallelSum a b + parallelSum c d`.  Joining the midpoints never raises it (`parallelSum_add_le`), and leaves it
unchanged iff `a d = b c` (`parallelSum_add_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {K : Type*} [Field K]

/-- The resistance of `a` and `b` in parallel. -/
def parallelSum (a b : K) : K := a * b / (a + b)

variable [LinearOrder K] [IsStrictOrderedRing K] {a b c d : K}

theorem parallelSum_add_sub (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    parallelSum (a + c) (b + d) - (parallelSum a b + parallelSum c d) =
      (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + c + (b + d))) := by
  unfold parallelSum
  field_simp
  ring

theorem parallelSum_add_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    parallelSum a b + parallelSum c d ≤ parallelSum (a + c) (b + d) := by
  rw [← sub_nonneg, parallelSum_add_sub ha hb hc hd]
  positivity

theorem parallelSum_add_eq_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    parallelSum a b + parallelSum c d = parallelSum (a + c) (b + d) ↔ a * d = b * c := by
  have : (a + b) * (c + d) * (a + c + (b + d)) ≠ 0 := by positivity
  rw [eq_comm, ← sub_eq_zero, parallelSum_add_sub ha hb hc hd, div_eq_zero_iff, or_iff_left this,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end Cascade.Assembly.Ports
