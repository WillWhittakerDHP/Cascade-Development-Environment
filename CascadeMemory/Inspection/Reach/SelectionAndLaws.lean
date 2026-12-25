import CascadeMemory.Inspection.Reach.Basic
import CascadeMemory.Histories.Edits.GradedEvidence

/-!
# What a model of selection or a probability law adds to clear readings

Under a discrete joint law of the pattern and the examined set, whether a claim about the pattern is excluded by clear
readings depends on which patterns and examined sets are possible, not on their probabilities
(`probability_zero_iff_excluded`).  Uniform random selection of the examined positions, with no law over patterns, gives
the chance that a pattern shows clear, which depends only on how many positions are affected (`card_clear_samples`).
Given a law, how the examined positions were selected matters exactly when the chance of selecting them differs between
the situations of nonzero weight still compatible (`selection_ignorable_iff`).  This is the case of
`Histories.Edits.graded_edit_unchanged_iff` in which the old likelihood is constantly `1`.
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach

theorem probability_zero_iff_excluded {α : Type*} (μ : PMF (Set α × Set α)) {Adm : Set (Set α)}
    {S : Set α → Set (Set α)} (hμ : μ.support = {x | x.1 ∈ Adm ∧ x.2 ∈ S x.1}) (Q : Set α → Prop) :
    μ.toOuterMeasure {x | Disjoint x.1 x.2 ∧ Q x.1} = 0 ↔ ∀ P ∈ depCompat Adm S, ¬ Q P := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, hμ, Set.disjoint_left]
  constructor
  · rintro h P ⟨hP, s, hs, hd⟩ hQ
    exact h (a := (P, s)) ⟨hP, hs⟩ ⟨hd, hQ⟩
  · rintro h ⟨P, s⟩ ⟨hP, hs⟩ ⟨hd, hQ⟩
    exact h P ⟨hP, s, hs, hd⟩ hQ

theorem card_clear_samples {α : Type*} [DecidableEq α] {U P : Finset α} (hP : P ⊆ U) (m : ℕ) :
    ((U.powersetCard m).filter (Disjoint P)).card = (U.card - P.card).choose m := by
  rw [← Finset.card_sdiff_of_subset hP, ← Finset.card_powersetCard]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff, disjoint_comm (a := P)]
  tauto

theorem selection_ignorable_iff {Ω : Type*} {C : Finset Ω} {q σ : Ω → ℝ} (hq : ∀ x ∈ C, q x ≠ 0)
    (hσ : ∑ x ∈ C, q x * σ x ≠ 0) :
    (∀ x ∈ C, q x * σ x / ∑ y ∈ C, q y * σ y = q x / ∑ y ∈ C, q y) ↔ ∃ c, ∀ x ∈ C, σ x = c := by
  simpa +contextual [hq] using Histories.Edits.graded_edit_unchanged_iff C q 1 σ hσ

end Cascade.Inspection.Reach
