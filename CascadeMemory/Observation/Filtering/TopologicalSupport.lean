import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import CascadeMemory.Observation.Filtering.SetMembership

/-!
# Filtering with densities: the topological support

On a second-countable metrizable space, with a weakly continuous transition kernel and likelihoods continuous in the
state, the topological support of the unnormalized filter is the closure of the set-membership filter for the
relations "in the support of the step from `m`" and "positive likelihood" (`support_measureFilter`).  So the complement
of a closed set has measure zero iff the set contains the set-membership filter (`measureFilter_compl_eq_zero_iff`).
The closure is needed: for Lebesgue measure on `[0, 1]` read with likelihood `x`, the set-membership filter excludes `0`
and the support does not, while every point has measure zero (`closure_needed`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

open MeasureTheory ProbabilityTheory Cascade.Family
open scoped NNReal ENNReal Topology

variable {M O : Type} [TopologicalSpace M] [MeasurableSpace M]

/-- The unnormalized filter on measures. -/
noncomputable def measureFilter (T : M → ProbabilityMeasure M) (L : M → O → ℝ≥0) (μ : Measure M) (y : ℕ → O) :
    ℕ → Measure M
  | 0 => μ.withDensity fun m => L m (y 0)
  | k + 1 => ((measureFilter T L μ y k).bind fun m => (T m : Measure M)).withDensity fun m => L m (y (k + 1))

variable [SecondCountableTopology M]

theorem isOpen_pos_iff {μ : Measure M} {U : Set M} (hU : IsOpen U) : μ U ≠ 0 ↔ (μ.support ∩ U).Nonempty := by
  constructor
  · intro h
    rw [Set.inter_comm]
    exact Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 h)
  · rintro ⟨m, hm, hmU⟩
    exact ((Measure.mem_support_iff_forall m).1 hm U (hU.mem_nhds hmU)).ne'

theorem support_eq_closure_iff {μ : Measure M} {S : Set M} :
    μ.support = closure S ↔ ∀ U, IsOpen U → (μ U ≠ 0 ↔ (S ∩ U).Nonempty) := by
  constructor
  · intro h U hU
    rw [isOpen_pos_iff hU, h, closure_inter_open_nonempty_iff hU]
  · intro h
    ext m
    rw [Measure.mem_support_iff_forall, mem_closure_iff]
    constructor
    · intro hm U hU hmU
      rw [Set.inter_comm]
      exact (h U hU).1 (hm U (hU.mem_nhds hmU)).ne'
    · intro hm V hV
      obtain ⟨U, hUV, hU, hmU⟩ := mem_nhds_iff.1 hV
      refine (pos_iff_ne_zero.2 ((h U hU).2 ?_)).trans_le (measure_mono hUV)
      rw [Set.inter_comm]
      exact hm U hU hmU

variable [BorelSpace M]

omit [SecondCountableTopology M] in
theorem withDensity_pos_iff {μ : Measure M} {f : M → ℝ≥0} (hf : Continuous f) (U : Set M) :
    (μ.withDensity fun m => f m) U ≠ 0 ↔ μ ({m | f m ≠ 0} ∩ U) ≠ 0 := by
  have hset : {m | (f m : ℝ≥0∞) ≠ 0} = {m | f m ≠ 0} := by ext; simp
  rw [Ne, withDensity_apply_eq_zero hf.measurable.coe_nnreal_ennreal, hset]

variable [HasOuterApproxClosed M] {T : M → ProbabilityMeasure M}

omit [SecondCountableTopology M] in
theorem isOpen_step_pos (hT : Continuous T) {U : Set M} (hU : IsOpen U) : IsOpen {m | (T m : Measure M) U ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro m hm
  have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hT.tendsto m) hU
  filter_upwards [Filter.eventually_lt_of_lt_liminf ((pos_iff_ne_zero.2 hm).trans_le this)] with x hx
  exact (bot_le.trans_lt hx).ne'

omit [SecondCountableTopology M] in
theorem bind_pos_iff (hT : Continuous T) (μ : Measure M) {U : Set M} (hU : IsOpen U) :
    (μ.bind fun m => (T m : Measure M)) U ≠ 0 ↔ μ {m | (T m : Measure M) U ≠ 0} ≠ 0 := by
  have hm : Measurable fun m => (T m : Measure M) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq (α := M)) isPiSystem_isOpen fun V hV => ?_
    refine measurable_of_Ioi fun c => IsOpen.measurableSet ?_
    rw [isOpen_iff_mem_nhds]
    intro m hmc
    exact Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le hmc (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hT.tendsto m) hV))
  have hmU : Measurable fun m => (T m : Measure M) U := (Measure.measurable_coe hU.measurableSet).comp hm
  rw [Measure.bind_apply hU.measurableSet hm.aemeasurable, Ne, lintegral_eq_zero_iff hmU, Filter.EventuallyEq, ae_iff]
  rfl

theorem support_measureFilter (hT : Continuous T) {L : M → O → ℝ≥0} (hL : ∀ o, Continuous fun m => L m o)
    (μ : Measure M) (y : ℕ → O) (k : ℕ) :
    (measureFilter T L μ y k).support =
      closure (filt (fun m m' => m' ∈ (T m : Measure M).support) (fun m o => L m o ≠ 0) μ.support y k) := by
  rw [support_eq_closure_iff]
  have hpos (o : O) : IsOpen {m | L m o ≠ 0} := isOpen_ne.preimage (hL o)
  induction k with
  | zero =>
    intro U hU
    rw [measureFilter, withDensity_pos_iff (hL _), isOpen_pos_iff ((hpos _).inter hU), ← Set.inter_assoc]
    rfl
  | succ k ih =>
    intro U hU
    have hV := (hpos (y (k + 1))).inter hU
    rw [measureFilter, withDensity_pos_iff (hL _), bind_pos_iff hT _ hV, ih _ (isOpen_step_pos hT hV)]
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨m', h', ho, hU'⟩ := (isOpen_pos_iff hV).1 h
      exact ⟨m', ⟨⟨m, hm, h'⟩, ho⟩, hU'⟩
    · rintro ⟨m', ⟨⟨m, hm, h'⟩, ho⟩, hU'⟩
      exact ⟨m, hm, (isOpen_pos_iff hV).2 ⟨m', h', ho, hU'⟩⟩

theorem measureFilter_compl_eq_zero_iff (hT : Continuous T) {L : M → O → ℝ≥0} (hL : ∀ o, Continuous fun m => L m o)
    (μ : Measure M) (y : ℕ → O) (k : ℕ) {C : Set M} (hC : IsClosed C) :
    measureFilter T L μ y k Cᶜ = 0 ↔
      filt (fun m m' => m' ∈ (T m : Measure M).support) (fun m o => L m o ≠ 0) μ.support y k ⊆ C := by
  have := support_eq_closure_iff.1 (support_measureFilter hT hL μ y k) Cᶜ hC.isOpen_compl
  rw [← not_iff_not, ← Ne, this, Set.inter_compl_nonempty_iff]

theorem closure_needed :
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
    let ν := μ.withDensity fun x => (x.toNNReal : ℝ≥0∞)
    restrict μ.support (fun x => x.toNNReal ≠ 0) = Set.Ioc 0 1 ∧ ν.support = Set.Icc 0 1 ∧ ∀ x, ν {x} = 0 := by
  intro μ ν
  have hμ : μ.support = Set.Icc 0 1 := by
    refine (Measure.support_restrict_subset.trans (by simp)).antisymm ?_
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    refine Measure.isClosed_support.closure_subset_iff.2 ?_
    simpa [Measure.support_eq_univ] using Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Set.Icc 0 1)
  have h1 : restrict μ.support (fun x => x.toNNReal ≠ 0) = Set.Ioc 0 1 := by
    rw [hμ]; ext x; simp only [restrict, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, ne_eq, Real.toNNReal_eq_zero]
    grind
  refine ⟨h1, ?_, fun x => ?_⟩
  · rw [← closure_Ioc (zero_ne_one' ℝ), ← h1, support_eq_closure_iff]
    intro U hU
    have h0 : IsOpen {x : ℝ | x.toNNReal ≠ 0} := isOpen_ne.preimage continuous_real_toNNReal
    rw [withDensity_pos_iff continuous_real_toNNReal, isOpen_pos_iff (h0.inter hU), ← Set.inter_assoc]
    rfl
  · exact withDensity_absolutelyContinuous _ _ (by simp [μ])

end Cascade.Observation.Filtering
