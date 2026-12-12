import Mathlib

/-!
# Delay varying with a known control (critic check of yh42ktsw §4, third bullet)

A→B observation with control `u`: A sends at `a`, B reads `a + τ₀ + f u + δ`, where the
delay is `τ₀ + f u` with `f` known.  If the constant part `τ₀` is unknown, the gauge
`(δ, τ₀) ↦ (δ + c, τ₀ - c)` survives every experiment: variation with a known control does
not by itself separate delay from offset.  It does when the delay law fixes the absolute
delay (here: `τ₀ = 0`, e.g. a delay proportional to a distance with unknown speed).
-/

namespace JointIdentification.ControlledDelay

/-- Observations of an experiment `E` of (send time, control) pairs. -/
def obsC (f : ℝ → ℝ) (δ τ₀ : ℝ) (E : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  (fun e : ℝ × ℝ => (e.1, e.2, e.1 + τ₀ + f e.2 + δ)) '' E

/-- Known control dependence, unknown constant part: the gauge survives. -/
theorem obsC_gauge (f : ℝ → ℝ) (δ τ₀ c : ℝ) (E : Set (ℝ × ℝ)) :
    obsC f (δ + c) (τ₀ - c) E = obsC f δ τ₀ E := by
  unfold obsC
  congr 1
  funext e
  congr 2
  ring

/-- Proportional delay `k u` with unknown `k` (absolute delay fixed at `u = 0`): two distinct
controls determine both `k` and `δ`. -/
theorem proportional_determines {k k' δ δ' u₁ u₂ : ℝ} (hu : u₁ ≠ u₂)
    (h₁ : k * u₁ + δ = k' * u₁ + δ') (h₂ : k * u₂ + δ = k' * u₂ + δ') :
    k = k' ∧ δ = δ' := by
  have hk : (k - k') * (u₁ - u₂) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.1 hk with h | h
  · have : k = k' := sub_eq_zero.1 h
    subst this
    exact ⟨rfl, by linarith⟩
  · exact absurd (sub_eq_zero.1 h) hu

end JointIdentification.ControlledDelay
