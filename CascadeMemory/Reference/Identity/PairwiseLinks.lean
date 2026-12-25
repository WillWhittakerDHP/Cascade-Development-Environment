import Mathlib.Data.Option.Basic

/-!
# Identity flags linked pair by pair to a partial reference

Handles `h` have a referent `ρ h` or none, and `s h h'` is a flag saying that two handles are one.  The links ask, for
each pair separately, that sameness of an existing referent raise the flag, that a flag on a referring handle give
sameness of referent, and that flagged handles refer or fail to refer together.  They hold exactly when the flag is
sameness of referent among the handles that refer, any relation at all among those that do not, and never raised
between the two (`links_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.PairwiseLinks

theorem links_iff {H B : Type*} (ρ : H → Option B) (s : H → H → Prop) :
    (∀ h h', (ρ h = ρ h' → ρ h ≠ none → s h h') ∧ (s h h' → ρ h ≠ none → ρ h = ρ h') ∧
      (s h h' → (ρ h ≠ none ↔ ρ h' ≠ none))) ↔
    ∃ r : H → H → Prop, ∀ h h', s h h' ↔ ρ h = ρ h' ∧ (ρ h = none → r h h') := by
  refine ⟨fun H => ⟨s, fun h h' => ?_⟩, fun ⟨r, hr⟩ h h' => ?_⟩
  · have := H h h'
    grind
  · have := hr h h'
    grind

end Cascade.Reference.Identity.PairwiseLinks
