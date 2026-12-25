import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Series accumulation and parallel combination

Let `par` be a rule on the positive reals that commutes with scaling and over which addition distributes,
`a + par b c = par (a + b) (a + c)`.  Then `par a a = a` for every positive `a` (`combine_self_of_distrib`).

The rule `min` satisfies both hypotheses.  Addition does not distribute over `r * s / (r + s)`, which gives `1 / 2` at
`(1, 1)`, nor over addition itself, which gives `2`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.SeriesAccumulation

theorem combine_self_of_distrib (par : ℝ → ℝ → ℝ)
    (scale : ∀ t a b, 0 < t → 0 < a → 0 < b → par (t * a) (t * b) = t * par a b)
    (distrib : ∀ a b c, 0 < a → 0 < b → 0 < c → a + par b c = par (a + b) (a + c)) {a : ℝ} (ha : 0 < a) :
    par a a = a := by
  have h := distrib 1 1 1 one_pos one_pos one_pos
  have h2 := scale (1 + 1) 1 1 (by norm_num) one_pos one_pos
  have h3 := scale a 1 1 ha one_pos one_pos
  rw [mul_one] at h2 h3
  rw [h2] at h
  rw [h3, show par 1 1 = 1 by linarith, mul_one]

theorem untrop_mul_eq_inf {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ (MinTropical (WithTop ℝ)))
    (B : Matrix κ μ (MinTropical (WithTop ℝ))) (i : ι) (j : μ) :
    MinTropical.untrop ((A * B) i j) =
      Finset.univ.inf fun k => MinTropical.untrop (A i k) + MinTropical.untrop (B k j) := by
  rw [Matrix.mul_apply, MinTropical.Finset.untrop_sum']
  rfl

end Cascade.Organization.Occurrence.SeriesAccumulation
