import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# Which records settle a probability

Take nonnegative laws on configurations as situations, the records on the sets `R j` as tests (each record tagged with
its set, so that all have one outcome type), and the probability of `Q` as the demand.  A choice `J` of records is
sufficient exactly when every `T` with a nonzero inclusion-exclusion coefficient of `Q` lies inside some `R j` with
`j ∈ J` (`sufficient_records_iff`).  So the sufficient choices are the transversals of the sets `{j | T ⊆ R j}`; this is
`Records.Determination.recordsDetermine_iff` for the subfamily `J`.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Records.Determination Records.Determination.Reliability

theorem sufficient_records_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) (J : Finset κ) :
    Sufficient (partIssue fun w : (ι → Bool) → ℚ => P w Q)
      (fun j w => (⟨R j, record w (R j)⟩ : Σ S : Finset ι, (S → Bool) → ℚ)) (↑J) {w | ∀ ω, 0 ≤ w ω} ↔
    ∀ T, coeff Q T ≠ 0 → ∃ j ∈ J, T ⊆ R j := by
  rw [sufficient_partIssue_iff]
  have := recordsDetermine_iff (fun j : J => R j) Q
  simp only [RecordsDetermineOn, SameRecords, Subtype.exists, Set.mem_univ, not_true, false_imp_iff, implies_true,
    true_imp_iff, exists_prop, Subtype.forall] at this
  rw [← this]
  refine ⟨fun h μ ν hμ hν hr => ?_, fun h μ hμ ν hν hne => ?_⟩
  · by_contra hc
    obtain ⟨i, hi, hx⟩ := h μ hμ ν hν hc
    exact hx (by rw [hr i hi])
  · by_contra hc
    push Not at hc
    exact hne (h μ ν hμ hν fun i hi => eq_of_heq (Sigma.mk.inj (hc i hi)).2)

end Cascade.Choice.Transversal
