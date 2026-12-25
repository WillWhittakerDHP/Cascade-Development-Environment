import Mathlib

/-!
# Delay varying with a known control

A→B observation with control `u`: A sends at `a`, B reads `a + τ₀ + f u + δ`, where the
delay is `τ₀ + f u` with `f` known.  If the constant part `τ₀` is unknown, the gauge
`(δ, τ₀) ↦ (δ + c, τ₀ - c)` changes no observation of any experiment (`obsC_gauge`).  If the delay is `k u` with `k`
unknown, two distinct controls determine `k` and `δ` (`proportional_determines`).
-/

namespace Cascade.JointIdentification.Gauge.ControlledDelay

/-- Observations of an experiment `E` of (send time, control) pairs. -/
def obsC (f : ℝ → ℝ) (δ τ₀ : ℝ) (E : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  (fun e : ℝ × ℝ => (e.1, e.2, e.1 + τ₀ + f e.2 + δ)) '' E

theorem obsC_gauge (f : ℝ → ℝ) (δ τ₀ c : ℝ) (E : Set (ℝ × ℝ)) :
    obsC f (δ + c) (τ₀ - c) E = obsC f δ τ₀ E := by
  unfold obsC
  congr 1
  funext e
  congr 2
  ring

theorem proportional_determines {k k' δ δ' u₁ u₂ : ℝ} (hu : u₁ ≠ u₂)
    (h₁ : k * u₁ + δ = k' * u₁ + δ') (h₂ : k * u₂ + δ = k' * u₂ + δ') :
    k = k' ∧ δ = δ' := by
  have hk : (k - k') * (u₁ - u₂) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.1 hk with h | h
  · have : k = k' := sub_eq_zero.1 h
    subst this
    exact ⟨rfl, by linarith⟩
  · exact absurd (sub_eq_zero.1 h) hu

end Cascade.JointIdentification.Gauge.ControlledDelay
