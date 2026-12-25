import Mathlib
import CascadeMemory.Feedback.Balance.Scalar

/-!
# Balances within a tolerance, linear targets and loops of zero margin

Under the hypotheses of `unified_tolerance` every drive within the tolerance has exactly one balance, and it lies in
the band (`existsUnique_balance_mem_Icc`).  A linear target `k y` satisfies the small-gain bound only with constants
`Λ ≥ |k|` (`linear_lipschitz_iff`): with pool `s` and `h = 1`, the loop `2 y` meets the small-gain
condition for no constant, and the loop `-y/2` meets it with `Λ = 1/2`.  A loop with pool `m s`, target `k - c y` and
`m = c h ≠ 0` has neither existence nor uniqueness: one drive is balanced by every value and every other drive by none
(`zero_margin_balance_iff`), since its drive map is constant (`zero_margin_U`).
-/

set_option autoImplicit false

namespace Cascade.Feedback.Balance

theorem existsUnique_balance_mem_Icc {pool tgt : ℝ → ℝ} {m c Λ h a b u δ s : ℝ} (hS : SlopeAgg pool m)
    (hd : DownSlope tgt c) (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 ≤ h) (hgain : c * h < m)
    (hΛ : 0 ≤ Λ) (hs : pool s = tgt (u - h * s)) (hlo : a + Λ * δ / (m - c * h) ≤ s)
    (hhi : s + Λ * δ / (m - c * h) ≤ b) {u' : ℝ} (hu : |u - u'| ≤ δ) :
    ∃ s' ∈ Set.Icc a b, ∀ x, pool x = tgt (u' - h * x) ↔ x = s' := by
  have hc : Continuous tgt := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) hL).continuous
  obtain ⟨s', hs', huniq⟩ := unified_exists_unique hS hc hd hh hgain u'
  exact ⟨s', unified_tolerance hS hd hL hh hgain hΛ hs hlo hhi hu hs', fun x => ⟨huniq x, fun e => e ▸ hs'⟩⟩

theorem linear_lipschitz_iff {k Λ : ℝ} : (∀ x y : ℝ, |k * x - k * y| ≤ Λ * |x - y|) ↔ |k| ≤ Λ := by
  refine ⟨fun H => by simpa using H 1 0, fun H x y => ?_⟩
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right H (abs_nonneg _)

theorem zero_margin_balance_iff {m c h k u s : ℝ} (hm : m = c * h) : m * s = k - c * (u - h * s) ↔ c * u = k := by
  subst hm; constructor <;> intro e <;> linarith

theorem zero_margin_U {m c h : ℝ} (hm0 : m ≠ 0) (hm : m = c * h) (k e : ℝ) :
    Scalar.Fibre.U (Equiv.mulLeft₀ m hm0) (fun y => k - c * y) h e = h * k / m := by
  simp only [Scalar.Fibre.U, Scalar.Fibre.k, Equiv.mulLeft₀_symm_apply]
  field_simp
  rw [hm]; ring

end Cascade.Feedback.Balance
