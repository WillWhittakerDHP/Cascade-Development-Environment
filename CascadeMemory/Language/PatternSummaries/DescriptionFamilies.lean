import CascadeMemory.Language.PatternSummaries.Congruences

/-!
# Families of descriptions with the same range of counts

Two families of descriptions, each a description up to bijection, can give every pattern the same range of counts and
differ in which patterns one description can hold together (`count_ranges_not_histograms`: one constituent, `{0}` or
`{1}`, against no constituent or one of each).
-/
set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.Congruence

theorem count_ranges_not_histograms :
    let Γ : Finset (Multiset (Finset (Fin 2))) := {{{0}}, {{1}}}
    let Δ : Finset (Multiset (Finset (Fin 2))) := {0, {{0}, {1}}}
    (∀ T, Γ.image (·.count T) = Δ.image (·.count T)) ∧
      (¬ ∃ M ∈ Γ, {0} ∈ M ∧ {1} ∈ M) ∧ ∃ M ∈ Δ, {0} ∈ M ∧ {1} ∈ M := by
  decide

end Cascade.Language.PatternSummaries.Congruence
