import Cascade.Answer.Field
import Organization.Incidence

/-!
# An overlap supplied without a witness

Overlap of two wholes can be supplied as a constraint on the family of incidences.  It is then determined, while no
participant is settled as shared, provided there are at least two participants.  A single participant is
determined to be the shared one.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence
open Cascade.Answer _root_.Organization.Incidence

theorem overlap_without_witness {M W : Type} [Nontrivial M] (v w : W) :
    Field.Determined {I : M → W → Prop | ShareM I v w} (ShareM · v w) True ∧
      ∀ m, Field.Underdetermined {I : M → W → Prop | ShareM I v w} fun I => I m v ∧ I m w := by
  obtain ⟨a⟩ : Nonempty M := inferInstance
  refine ⟨⟨⟨fun _ _ => True, a, trivial, trivial⟩, fun _ h => eq_true h⟩, fun m => ?_⟩
  obtain ⟨m', hm⟩ := exists_ne m
  exact ⟨fun x _ => x = m, ⟨m, rfl, rfl⟩, fun x _ => x = m', ⟨m', rfl, rfl⟩, by simp [hm.symm]⟩

theorem overlap_witness_of_subsingleton {M W : Type} [Subsingleton M] (v w : W) (m : M) :
    Field.Determined {I : M → W → Prop | ShareM I v w} (fun I => I m v ∧ I m w) True :=
  ⟨⟨fun _ _ => True, m, trivial, trivial⟩, fun _ ⟨m', h⟩ => eq_true (Subsingleton.elim m' m ▸ h)⟩

end Cascade.Organization.Incidence
