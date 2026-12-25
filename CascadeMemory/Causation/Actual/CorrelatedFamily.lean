import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Updated causes are not fixed by the effect on a correlated family

The unrestricted clauses of updated causation evaluate every sub-edit.  On the family `{00, 11}` the only departure from
`00` has sub-edits outside the family, and two effects that agree on the family have different updated causes.  So the
effect on the admitted configurations does not fix the unrestricted verdict
(`updatedCause_not_fixed_by_correlated_family`).  Reading the clauses over the family alone,
as updated causation for `fun y => y ∈ M → f y`, does depend only on the effect there.
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual.MinimalEdits

open Support.Relevance.Examples.CorrelatedFamily (DD)

theorem updatedCause_not_fixed_by_correlated_family :
    let a : Fin 2 → Bool := fun _ => false
    let b : Fin 2 → Bool := fun _ => true
    let f (i : Fin 2) (x : Fin 2 → Bool) : Prop := x i = false
    (a ∈ DD ∧ b ∈ DD ∧ ∀ i, patch (α := fun _ => Bool) a b {i} ∉ DD) ∧ (∀ x ∈ DD, f 0 x ↔ f 1 x) ∧
      ∀ i j, UpdatedCause (α := fun _ => Bool) (f i) a j ↔ j = i := by
  refine ⟨⟨rfl, rfl, fun i => ?_⟩, fun x hx => ?_, fun i j => ⟨?_, ?_⟩⟩
  · fin_cases i <;> simp [DD]
  · simp only [show x 0 = x 1 from hx]
  · rintro ⟨-, b, x', hb, hn, hall⟩
    by_contra h
    exact hn (by simpa [Function.update_of_ne (Ne.symm h), patch_diff] using hall _ subset_rfl)
  · rintro rfl
    exact ModifiedCause.updatedCause ⟨rfl, true, by simp⟩

end Cascade.Causation.Actual.MinimalEdits
