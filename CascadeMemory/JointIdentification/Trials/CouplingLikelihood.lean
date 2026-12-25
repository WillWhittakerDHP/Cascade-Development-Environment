import Mathlib

/-!
# The likelihood ratio of a joint law against the product of its marginals

Two parts leave a pair of records in a round, with joint law `p`; `separate p` is the product of the marginal laws, the
law of the pair if the two records come from separate courses.  No record possible under `p` is impossible under
`separate p` (`separate_pos`).

* One round.  The distance of the two laws is `D = ∑ z, max (p z - separate p z) 0`, the largest excess of the
  probability of an event under `p` over its probability under `separate p` (`isGreatest_sum_sub_separate`).  Under `p`
  the likelihood ratio stays at most `t ≥ 1` with probability at most `t * (1 - D)` (`prob_ratio_le`), and exceeds
  `t > 0` with probability `q` only if `(1 - 1 / t) * q ≤ D` (`prob_lt_ratio_le`).
* Many rounds, pairwise independent and each with the law `p`.  The likelihood ratio tends to infinity, with
  probability one under `p`, iff `p` is not the product of its marginals (`tendsto_likelihoodRatio_iff`), and stays 1
  if it is (`ae_likelihoodRatio_eq_one`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Trials

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The product of the two marginal laws of `p`: the law of the two records if they come from separate courses,
independently.  The likelihood ratio of one course against separate courses at a record `z` is `p z / separate p z`. -/
def separate (p : α × β → ℝ) (z : α × β) : ℝ := (∑ b, p (z.1, b)) * ∑ a, p (a, z.2)

theorem separate_pos {p : α × β → ℝ} (h0 : ∀ z, 0 ≤ p z) {z : α × β} (hz : 0 < p z) : 0 < separate p z :=
  mul_pos (hz.trans_le (single_le_sum (f := fun b => p (z.1, b)) (fun _ _ => h0 _) (mem_univ z.2)))
    (hz.trans_le (single_le_sum (f := fun a => p (a, z.2)) (fun _ _ => h0 _) (mem_univ z.1)))

/-! ## One round -/

section OneRound

variable {p : α × β → ℝ} {t : ℝ}

theorem isGreatest_sum_sub_separate (p : α × β → ℝ) :
    IsGreatest (Set.range fun A : Finset (α × β) => ∑ z ∈ A, (p z - separate p z))
      (∑ z, max (p z - separate p z) 0) := by
  classical
  refine ⟨⟨univ.filter fun z => separate p z < p z, ?_⟩, ?_⟩
  · simp only [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · exact (max_eq_left (sub_nonneg.2 h.le)).symm
    · exact (max_eq_right (sub_nonpos.2 (not_lt.1 h))).symm
  · rintro _ ⟨A, rfl⟩
    exact (sum_le_sum fun z _ => le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun z _ _ => le_max_right _ _)

theorem prob_ratio_le (h0 : ∀ z, 0 ≤ p z) (h1 : ∑ z, p z = 1) (ht : 1 ≤ t) :
    ∑ z with p z / separate p z ≤ t, p z ≤ t * (1 - ∑ z, max (p z - separate p z) 0) := by
  have hs : ∀ z, 0 ≤ separate p z := fun z => mul_nonneg (sum_nonneg fun _ _ => h0 _) (sum_nonneg fun _ _ => h0 _)
  rw [← h1, ← sum_sub_distrib, mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  have e : p z - max (p z - separate p z) 0 = min (separate p z) (p z) := by
    rw [← min_sub_sub_left, sub_sub_cancel, sub_zero]
  rw [e]
  split_ifs with h
  · rcases (h0 z).eq_or_lt with hz | hz
    · rw [← hz]; exact mul_nonneg (by linarith) (le_min (hs z) le_rfl)
    · rw [div_le_iff₀ (separate_pos h0 hz)] at h
      rw [mul_min_of_nonneg _ _ (by linarith)]
      exact le_min h (le_mul_of_one_le_left hz.le ht)
  · exact mul_nonneg (by linarith) (le_min (hs z) (h0 z))

theorem prob_lt_ratio_le (h0 : ∀ z, 0 ≤ p z) (ht : 0 < t) :
    (1 - 1 / t) * ∑ z with t < p z / separate p z, p z ≤ ∑ z, max (p z - separate p z) 0 := by
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split_ifs with h
  · refine le_max_of_le_left ?_
    have hz : 0 < p z := (h0 z).lt_of_ne fun e => by rw [← e, zero_div] at h; linarith
    rw [lt_div_iff₀ (separate_pos h0 hz)] at h
    have : separate p z ≤ p z / t := by rw [le_div_iff₀ ht]; linarith
    calc (1 - 1 / t) * p z = p z - p z / t := by ring
      _ ≤ _ := by linarith
  · exact le_max_right _ _

end OneRound

/-! ## Many rounds -/

section ManyRounds

open MeasureTheory ProbabilityTheory Filter

theorem sum_mul_log_pos {p : α × β → ℝ} (h0 : ∀ z, 0 ≤ p z) (h1 : ∑ z, p z = 1) (hne : p ≠ separate p) :
    0 < ∑ z, p z * Real.log (p z / separate p z) := by
  have hs : ∑ z, separate p z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [separate, ← mul_sum, ← sum_mul]
    rw [sum_comm (f := fun b a => p (a, b)), ← Fintype.sum_prod_type, h1, one_mul]
  have hle : ∀ z, p z - separate p z ≤ p z * Real.log (p z / separate p z) ∧
      (p z ≠ separate p z → p z - separate p z < p z * Real.log (p z / separate p z)) := fun z => by
    rcases (h0 z).eq_or_lt with hz | hz
    · have : 0 ≤ separate p z := mul_nonneg (sum_nonneg fun _ _ => h0 _) (sum_nonneg fun _ _ => h0 _)
      rw [← hz]
      exact ⟨by simpa, fun hne => by simpa using this.lt_of_ne hne⟩
    · have hq := separate_pos h0 hz
      have e : p z - separate p z = p z * (1 - separate p z / p z) := by field_simp
      have l : Real.log (p z / separate p z) = - Real.log (separate p z / p z) := by
        rw [← Real.log_inv, inv_div]
      rw [e, l]
      refine ⟨mul_le_mul_of_nonneg_left ?_ hz.le, fun hne => mul_lt_mul_of_pos_left ?_ hz⟩
      · have := Real.log_le_sub_one_of_pos (div_pos hq hz); linarith
      · have := Real.log_lt_sub_one_of_pos (div_pos hq hz) fun h => hne ((div_eq_one_iff_eq hz.ne').1 h).symm
        linarith
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  calc 0 = ∑ z, (p z - separate p z) := by rw [sum_sub_distrib, h1, hs, sub_self]
    _ < _ := sum_lt_sum (fun z _ => (hle z).1) ⟨z, mem_univ z, (hle z).2 hz⟩

variable [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace (α × β)] {Ω : Type*}
  [MeasurableSpace Ω]

theorem ae_forall_pos {μ : Measure Ω} {p : α × β → ℝ} {X : ℕ → Ω → α × β}
    (hp : ∀ t z, μ.real (X t ⁻¹' {z}) = p z) [IsProbabilityMeasure μ] : ∀ᵐ ω ∂μ, ∀ t, 0 < p (X t ω) := by
  refine ae_all_iff.2 fun t => ?_
  have : ∀ᵐ ω ∂μ, ∀ z, p z = 0 → X t ω ≠ z := ae_all_iff.2 fun z => by
    by_cases hz : p z = 0
    · have : μ (X t ⁻¹' {z}) = 0 := (measureReal_eq_zero_iff).1 ((hp t z).trans hz)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω h _ using h
    · simp [hz]
  filter_upwards [this] with ω h using
    (hp 0 (X t ω) ▸ measureReal_nonneg : 0 ≤ p (X t ω)).lt_of_ne fun e => h _ e.symm rfl

theorem ae_likelihoodRatio_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ] {p : α × β → ℝ} {X : ℕ → Ω → α × β}
    (hp : ∀ t z, μ.real (X t ⁻¹' {z}) = p z) (e : p = separate p) :
    ∀ᵐ ω ∂μ, ∀ n, ∏ t ∈ range n, p (X t ω) / separate p (X t ω) = 1 := by
  filter_upwards [ae_forall_pos hp] with ω hω n
  exact prod_eq_one fun t _ => by rw [← e, div_self (hω t).ne']

theorem tendsto_likelihoodRatio_iff (μ : Measure Ω) [IsProbabilityMeasure μ] {p : α × β → ℝ}
    {X : ℕ → Ω → α × β} (hX : ∀ t, Measurable (X t)) (hind : Pairwise fun s t => IndepFun (X s) (X t) μ)
    (hp : ∀ t z, μ.real (X t ⁻¹' {z}) = p z) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => ∏ t ∈ range n, p (X t ω) / separate p (X t ω)) atTop atTop) ↔
      p ≠ separate p := by
  have h0 : ∀ z, 0 ≤ p z := fun z => hp 0 z ▸ measureReal_nonneg
  -- almost surely no record of probability zero appears
  have hpos : ∀ᵐ ω ∂μ, ∀ t, 0 < p (X t ω) := ae_forall_pos hp
  constructor
  · intro h e
    obtain ⟨ω, h, hω⟩ := (h.and (ae_likelihoodRatio_eq_one hp e)).exists
    rw [funext hω] at h
    exact not_tendsto_const_atTop _ _ h
  · intro hne
    let f : α × β → ℝ := fun z => Real.log (p z / separate p z)
    have hf : Measurable f := .of_discrete
    have hlaw : ∀ t, μ.map (X t) = μ.map (X 0) := fun t => Measure.ext_of_singleton fun z => by
      rw [Measure.map_apply (hX t) (.singleton z), Measure.map_apply (hX 0) (.singleton z)]
      exact (measureReal_eq_measureReal_iff).1 ((hp t z).trans (hp 0 z).symm)
    have := (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 ‹IsProbabilityMeasure μ›
    have hint : Integrable (fun ω => f (X 0 ω)) μ :=
      (Integrable.of_finite (μ := μ.map (X 0)) (f := f)).comp_measurable (hX 0)
    have hreal : ∀ z, (μ.map (X 0)).real {z} = p z := fun z => by
      rw [map_measureReal_apply (hX 0) (.singleton z), hp]
    have hmean : ∫ ω, f (X 0 ω) ∂μ = ∑ z, p z * f z := by
      rw [← integral_map (hX 0).aemeasurable hf.aestronglyMeasurable, integral_fintype .of_finite]
      simp [hreal]
    have h1 : ∑ z, p z = 1 := by
      simp_rw [← hreal]; rw [sum_measureReal_singleton]; simp
    have hlim := strong_law_ae_real (μ := μ) (fun t ω => f (X t ω)) hint
      (fun s t hst => (hind hst).comp hf hf)
      fun t => (IdentDistrib.mk (hX t).aemeasurable (hX 0).aemeasurable (hlaw t)).comp hf
    filter_upwards [hlim, hpos] with ω hω hω0
    rw [hmean] at hω
    have hsum : Tendsto (fun n : ℕ => ∑ t ∈ range n, f (X t ω)) atTop atTop := by
      refine (hω.pos_mul_atTop (sum_mul_log_pos h0 h1 hne) tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      field_simp
    refine (Real.tendsto_exp_atTop.comp hsum).congr fun n => ?_
    rw [Function.comp, Real.exp_sum]
    exact prod_congr rfl fun t _ => Real.exp_log (div_pos (hω0 t) (separate_pos h0 (hω0 t)))

end ManyRounds

end Cascade.JointIdentification.Trials
