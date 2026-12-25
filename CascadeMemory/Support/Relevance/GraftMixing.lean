import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Graft-closure is closure under mixing

Grafting single coordinates and mixing two members along a finite set of coordinates give the same closed families,
for any values (`graftClosed_iff_piecewise`).  Mixing along arbitrary sets of coordinates is
`PartialClassification.Marginals.MixClosed`, the same when there are finitely many coordinates
(`mixClosed_iff_graftClosed`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

theorem graftClosed_iff_piecewise {ι β : Type*} [DecidableEq ι] {D : Set (ι → β)} :
    GraftClosed D ↔ ∀ x ∈ D, ∀ y ∈ D, ∀ s : Finset ι, s.piecewise y x ∈ D := by
  refine ⟨fun h x hx y hy s => ?_, fun h x hx y hy i => by
    simpa only [Finset.piecewise_singleton] using h x hx y hy {i}⟩
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s _ ih => rw [Finset.piecewise_insert]; exact h _ ih y hy a

end Cascade.Support.Relevance
