import Mathlib.Probability.ConditionalProbability

/-!
# Posteriors of growing events as the evidence changes

For nested events under one body of evidence the posteriors grow.  Under different evidence they can fall from one to
zero (`cond_not_monotone`).  When each later body of evidence refines the last, they grow if the added evidence is at
least as likely given the event as without it (`monotone_cond`); for a fixed event with positive probability jointly
with the earlier evidence, that condition is also necessary (`cond_le_cond_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem cond_not_monotone {B B' : Set Ω} (hB' : MeasurableSet B') (h : μ B ≠ 0) (h' : μ B'ᶜ ≠ 0) :
    ∃ E E', μ E ≠ 0 ∧ μ E' ≠ 0 ∧ μ[B | E] = 1 ∧ μ[B' | E'] = 0 :=
  ⟨B, B'ᶜ, h, h', cond_apply_self h (measure_ne_top _ _), by simp [cond_apply hB'.compl]⟩

theorem cond_le_cond_iff {B E E' : Set Ω} (hB : MeasurableSet B) (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hsub : E' ⊆ E) (h0 : μ E' ≠ 0) (hBE : μ (E ∩ B) ≠ 0) :
    μ[B | E] ≤ μ[B | E'] ↔ μ[E' | E] ≤ μ[E' | E ∩ B] := by
  have hE0 : μ E ≠ 0 := fun h => h0 (measure_mono_null hsub h)
  have hi : E ∩ B ∩ E' = E' ∩ B := by ext x; simp only [Set.mem_inter_iff]; grind
  rw [cond_apply hE, cond_apply hE', cond_apply hE, cond_apply (hE.inter hB), hi,
    Set.inter_eq_self_of_subset_right hsub,
    mul_comm, mul_comm (μ E')⁻¹, mul_comm (μ E)⁻¹, mul_comm (μ (E ∩ B))⁻¹]
  simp only [← div_eq_mul_inv]
  rw [ENNReal.div_le_iff hE0 (measure_ne_top _ _), ENNReal.div_le_iff hE0 (measure_ne_top _ _),
    ← ENNReal.mul_div_right_comm, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl h0) (.inl (measure_ne_top _ _)),
    ENNReal.le_div_iff_mul_le (.inl hBE) (.inl (measure_ne_top _ _)), mul_comm (μ (E ∩ B))]

theorem monotone_cond {B E : ℕ → Set Ω} (hB : ∀ k, MeasurableSet (B k)) (hE : ∀ k, MeasurableSet (E k))
    (hBm : Monotone B) (hEa : Antitone E) (h0 : ∀ k, μ (E k) ≠ 0)
    (h : ∀ k, μ (E k ∩ B k) ≠ 0 → μ[E (k + 1) | E k] ≤ μ[E (k + 1) | E k ∩ B k]) :
    Monotone fun k => μ[B k | E k] := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases hk : μ (E k ∩ B k) = 0
  · simp [cond_apply (hE k), hk]
  · exact ((cond_le_cond_iff (hB k) (hE k) (hE _) (hEa k.le_succ) (h0 _) hk).2 (h k hk)).trans
      (measure_mono (hBm k.le_succ))

end Cascade.Observation.Filtering
