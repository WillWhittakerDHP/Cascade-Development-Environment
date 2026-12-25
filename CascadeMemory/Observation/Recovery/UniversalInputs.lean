import CascadeMemory.Inquiry.Wanted
import Cascade.Observation
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local recovery of the state, and inputs that tell all states apart

If the readings are strictly differentiable at a state and the derivative there has kernel `0`, they resolve the state
on a neighbourhood (`exists_nhds_resolves_of_injective`).  Without the condition on the derivative this can fail:
`x ^ 2` resolves no neighbourhood of `0` (`sq_not_resolves_nhds_zero`).

When the readings depend on a chosen input, every two states may be told apart by some input while no single input
resolves the state, even for a polynomial step in discrete time (`not_exists_universal_input`: the step writes `a + u b`
into the register that is read, and erases `a` and `b`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

open Topology

theorem exists_nhds_resolves_of_injective {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {O : V → W} {O' : V →L[ℝ] W} {x : V}
    (h : HasStrictFDerivAt O O' x) (h' : Function.Injective O') : ∃ U ∈ 𝓝 x, Resolves U O id := by
  obtain ⟨K, hK, hO'⟩ := O'.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 h')
  obtain ⟨U, hU, hO⟩ := h.approximates_deriv_on_nhds (c := K⁻¹ / 2) (.inr (by positivity))
  refine ⟨U, hU, fun y hy z hz hyz => ?_⟩
  have h1 := hO y hy z hz
  have h2 := hO'.le_mul_dist y z
  rw [hyz, sub_self, zero_sub, norm_neg, map_sub, ← dist_eq_norm, ← dist_eq_norm] at h1
  have hK' : (0 : ℝ) < K := hK
  have : dist y z ≤ 2⁻¹ * dist y z := h2.trans ((mul_le_mul_of_nonneg_left h1 hK'.le).trans_eq (by
    push_cast; field_simp))
  exact dist_le_zero.1 (show dist y z ≤ 0 by linarith)

theorem sq_not_resolves_nhds_zero : ∀ U ∈ 𝓝 (0 : ℝ), ¬ Resolves U (fun x : ℝ => x ^ 2) id := by
  intro U hU h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : ε / 2 ∈ U := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h2 : -(ε / 2) ∈ U := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have := h _ h1 _ h2 (by ring)
  simp only [id] at this
  linarith

/-- The state of `x' = f x u` after the inputs `u 0, …, u (n - 1)`. -/
def inputRun {X U : Type} (f : X → U → X) (u : ℕ → U) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => f (inputRun f u x n) (u n)

theorem not_exists_universal_input :
    let f : ℝ × ℝ × ℝ → ℝ → ℝ × ℝ × ℝ := fun x u => (0, 0, x.1 + u * x.2.1)
    (∀ x y, x ≠ y → ∃ u n, (inputRun f u x n).2.2 ≠ (inputRun f u y n).2.2) ∧
      ∀ u, ¬ Resolves Set.univ (fun x n => (inputRun f u x n).2.2) id := by
  intro f
  constructor
  · rintro ⟨a, b, r⟩ ⟨a', b', r'⟩ hne
    by_contra! h
    have h0 := h (fun _ => 0) 0
    have h1 := h (fun _ => 0) 1
    have h2 := h (fun _ => 1) 1
    simp only [inputRun, f] at h0 h1 h2
    exact hne (by ext <;> simp <;> linarith)
  · intro u h
    have := h (-u 0, 1, 0) trivial 0 trivial (funext fun n => by
      rcases n with _ | _ | n
      · rfl
      · simp [inputRun, f]
      · simp only [inputRun, f])
    simpa using congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) this

/-- A universal input for analytic systems in continuous time.  `φ u x` is the solution from `x` under `u`, assumed to
exist for all times. -/
def exists_universal_input : Cascade.Wanted :=
  ⟨∀ (n m p : ℕ) (f : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ) (h : (Fin n → ℝ) → Fin p → ℝ)
    (φ : (ℝ → Fin m → ℝ) → (Fin n → ℝ) → ℝ → Fin n → ℝ), AnalyticOnNhd ℝ f Set.univ →
    AnalyticOnNhd ℝ h Set.univ →
    (∀ u x, Continuous u → φ u x 0 = x ∧ ∀ t, HasDerivAt (φ u x) (f (φ u x t, u t)) t) →
    ∃ u, Continuous u ∧ ∀ x y, (∀ t ≥ 0, h (φ u x t) = h (φ u y t)) →
      ∀ v, Continuous v → ∀ t ≥ 0, h (φ v x t) = h (φ v y t)⟩

end Cascade.Observation.Recovery
