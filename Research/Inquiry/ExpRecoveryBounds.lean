import Mathlib

/-!
# Recovering `x` from `exp x`: a restricted-domain bound and a relative-error bound

Card cz649xk3 (B3-A09), section "Reliability has an operating scope too".

* `lipschitz_on_half_line`: for `x, x' ≥ a`, `|x - x'| ≤ exp (-a) * |exp x - exp x'|`.
* `log_relative_error`: if `y = exp x`, `|w - y| ≤ η * y` and `0 ≤ η < 1`, then
  `|log w - x| ≤ -log (1 - η)`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.ExpRecovery

open Real

theorem exp_sub_ge {a x x' : ℝ} (hx' : a ≤ x') (hle : x' ≤ x) :
    exp a * (x - x') ≤ exp x - exp x' := by
  have h1 : x - x' + 1 ≤ exp (x - x') := add_one_le_exp _
  have h2 : exp x = exp x' * exp (x - x') := by rw [← exp_add]; ring_nf
  have h3 : exp a ≤ exp x' := exp_le_exp.2 hx'
  have h4 : 0 ≤ x - x' := sub_nonneg.2 hle
  rw [h2]
  calc exp a * (x - x') ≤ exp x' * (x - x') := mul_le_mul_of_nonneg_right h3 h4
    _ ≤ exp x' * (exp (x - x') - 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = exp x' * exp (x - x') - exp x' := by ring

/-- **On `[a, ∞)` the inverse of `exp` is `exp (-a)`-Lipschitz.** -/
theorem lipschitz_on_half_line {a x x' : ℝ} (hx : a ≤ x) (hx' : a ≤ x') :
    |x - x'| ≤ exp (-a) * |exp x - exp x'| := by
  have hpos : 0 < exp a := exp_pos a
  have key : exp a * |x - x'| ≤ |exp x - exp x'| := by
    rcases le_total x' x with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h))]
      exact exp_sub_ge hx' h
    · rw [abs_sub_comm, abs_sub_comm (exp x)]
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h))]
      exact exp_sub_ge hx h
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact key

/-- **Relative reading error gives an absolute bound on the recovered exponent.** -/
theorem log_relative_error {x w η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hw : |w - exp x| ≤ η * exp x) : |log w - x| ≤ -log (1 - η) := by
  have hy : 0 < exp x := exp_pos x
  have hlo : (1 - η) * exp x ≤ w := by
    have := (abs_le.1 hw).1; linarith
  have hhi : w ≤ (1 + η) * exp x := by
    have := (abs_le.1 hw).2; linarith
  have h1η : 0 < 1 - η := by linarith
  have hwpos : 0 < w := lt_of_lt_of_le (mul_pos h1η hy) hlo
  have hdiv : log w - x = log (w / exp x) := by
    rw [log_div hwpos.ne' hy.ne', log_exp]
  rw [hdiv]
  have hr_lo : 1 - η ≤ w / exp x := by rw [le_div_iff₀ hy]; exact hlo
  have hr_hi : w / exp x ≤ 1 + η := by rw [div_le_iff₀ hy]; exact hhi
  have hrpos : 0 < w / exp x := div_pos hwpos hy
  rw [abs_le]
  constructor
  · have := log_le_log h1η hr_lo
    linarith
  · have hA : log (w / exp x) ≤ log (1 + η) := log_le_log hrpos hr_hi
    have hB : log (1 + η) + log (1 - η) ≤ 0 := by
      rw [← log_mul (by linarith) h1η.ne']
      apply log_nonpos
      · nlinarith
      · nlinarith
    linarith

end RR18.ExpRecovery
