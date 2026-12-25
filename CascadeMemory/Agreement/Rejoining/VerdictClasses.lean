import Cascade.Observation
import CascadeMemory.Agreement.Rejoining.AnswerPreservation

/-!
# Which classes of cases reconstruction must recover

A view is preserved for every family inside the carrier exactly when each set of cases cut out by the view is
recovered from its descriptions (`preserves_all_iff_saturated`).  For a yes/no view these are the two verdict classes
(`preserves_all_iff_bool`), and one of them alone is not enough (`Examples.Rectangle.one_class_recovered`).  With a
single description, preservation for every family is resolution of the view by that description
(`preserves_all_iff_resolves`).  The same windows can settle one view and not another
(`Examples.Diagonal.view_relative`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.AnswerPreservation
open Reconstruction (E R E_mono R_mono)

variable {X ι Ω : Type} {L : ι → Type}

theorem preserves_all_iff_saturated (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) :
    (∀ A ⊆ S, v '' R S r (E r A) ⊆ v '' A) ↔ ∀ W, R S r (E r (S ∩ v ⁻¹' W)) ⊆ v ⁻¹' W := by
  refine ⟨fun h W x hx => ?_, fun h A hA => Set.image_subset_iff.2 fun x hx =>
    h (v '' A) (R_mono (E_mono (B := S ∩ v ⁻¹' (v '' A)) fun a ha => ⟨hA ha, a, ha, rfl⟩) hx)⟩
  obtain ⟨a, ha, hax⟩ := h _ Set.inter_subset_left ⟨x, hx, rfl⟩
  exact Set.mem_preimage.2 (hax ▸ ha.2)

theorem preserves_all_iff_bool (S : Set X) (r : ∀ i, X → L i) (v : X → Bool) :
    (∀ A ⊆ S, v '' R S r (E r A) ⊆ v '' A) ↔ ∀ b, R S r (E r (S ∩ v ⁻¹' {b})) ⊆ v ⁻¹' {b} := by
  refine ⟨fun h b => (preserves_all_iff_saturated S r v).1 h {b}, fun h A hA => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hn
  have : x ∈ v ⁻¹' {!v x} := h _ (R_mono (E_mono (B := S ∩ v ⁻¹' {!v x})
    fun a ha => ⟨hA ha, Bool.eq_not.2 fun e => hn ⟨a, ha, e⟩⟩) hx)
  simp at this

theorem preserves_all_iff_resolves {Z : Type} (S : Set X) (f : X → Z) (v : X → Ω) :
    (∀ A ⊆ S, v '' (S ∩ f ⁻¹' (f '' A)) ⊆ v '' A) ↔ Observation.Resolves S f v := by
  have h := preserves_all_iff S (fun _ : Unit => f) v
  simp only [LocallySettled, exists_const] at h
  exact (by simpa [R, E, Set.inter_def] using h : _ ↔ _).trans
    ⟨fun h a ha x hx => h x hx a ha, fun h x hx a ha => h a ha x hx⟩

end Cascade.Agreement.Rejoining.AnswerPreservation

namespace Cascade.Agreement.Rejoining.Examples
open Reconstruction (E R)
open AnswerPreservation (LocallySettled)

theorem Rectangle.one_class_recovered :
    let v : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
    R Set.univ r (E r (v ⁻¹' {true})) = v ⁻¹' {true} ∧ ¬ R Set.univ r (E r (v ⁻¹' {false})) ⊆ v ⁻¹' {false} := by
  simp only [Set.ext_iff, Set.subset_def, R, E, r, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage,
    Set.mem_singleton_iff, Set.mem_univ, true_and]
  decide

theorem Diagonal.view_relative :
    LocallySettled (L := fun _ => Bool × Bool) Set.univ r (fun x => x 0) ∧
      ¬ LocallySettled (L := fun _ => Bool × Bool) Set.univ r v :=
  ⟨fun _ _ => ⟨false, fun _ _ h => congrArg Prod.fst h⟩, not_locallySettled⟩

end Cascade.Agreement.Rejoining.Examples
