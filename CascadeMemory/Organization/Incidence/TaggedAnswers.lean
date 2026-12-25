import CascadeMemory.Approximation.Bounds.JointFields
import Organization.Incidence

/-!
# Prescribed answer fields as an incidence image

Let a situation in `U` be incident to each of its answers, tagged by the question.  A tuple of fields `F` is then one
set of tagged answers, and the situations of `U` compatible with it are those of `U` in its universal preimage.
Situations outside `U` are incident to nothing, so they lie in the preimage vacuously and contribute nothing to its
image.  The condition that every prescribed answer has a compatible witness says that `F` is fixed by preimage followed
by image. This is the criterion of `ExistentialSignatures.attainable_iff_fixed`; the lower bound `L` adds only that its
own answers lie in `F`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence

open Cascade.Answer _root_.Organization.Incidence

theorem fields_attainable_iff_fixed {M K : Type} {A : K → Type} {L U : Set M} (hLU : L ⊆ U) (q : (i : K) → M → A i)
    (F : (i : K) → Set (A i)) :
    let I : M → (Σ i, A i) → Prop := fun m x => m ∈ U ∧ q x.1 m = x.2
    let B : Set (Σ i, A i) := {x | x.2 ∈ F x.1}
    (∃ G, Approximation.Bounds L G U ∧ ∀ i, Field G (q i) = F i) ↔
      (∀ i, Field L (q i) ⊆ F i) ∧ exImg I (allPre I B) = B := by
  intro I B
  rw [Approximation.Bounds.JointFields.simultaneous_iff hLU]
  refine and_congr_right fun _ => ⟨fun h => ((img_gc I _ _).2 subset_rfl).antisymm ?_, fun h i a ha => ?_⟩
  · rintro ⟨i, a⟩ ha
    obtain ⟨m, hm, rfl⟩ := h i ha
    exact ⟨m, fun x hx => hx.2.subst (motive := (· ∈ F x.1)) (hm.2 x.1), hm.1, rfl⟩
  · obtain ⟨m, hm, hU, e⟩ := h.ge (show (⟨i, a⟩ : Σ i, A i) ∈ B from ha)
    exact ⟨m, ⟨hU, fun j => hm ⟨j, _⟩ ⟨hU, rfl⟩⟩, e⟩

end Cascade.Organization.Incidence
