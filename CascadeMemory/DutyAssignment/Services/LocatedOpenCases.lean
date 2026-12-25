import Cascade.Answer.Field
import CascadeMemory.DutyAssignment.Services.MinimalLocation

/-!
# A failure located to one part while the case stays open

Some refinement of the evidence locates the failure to part `j` alone and leaves the case undetermined iff two different
cases of the evidence are in breach of `j` (`exists_located_open_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

theorem exists_located_open_iff {ι J : Type} {X : ι → Type} (E : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) (j : J) :
    (∃ E' ⊆ E, Minimal (LocatedTo E' D) {j} ∧ Answer.Field.Underdetermined E' id) ↔
      ∃ v ∈ E, ∃ w ∈ E, v ≠ w ∧ v ∉ D j ∧ w ∉ D j := by
  constructor
  · rintro ⟨E', hE, ⟨hj, -⟩, v, hv, w, hw, hne⟩
    simp only [LocatedTo, Set.mem_singleton_iff, exists_eq_left] at hj
    exact ⟨v, hE hv, w, hE hw, hne, hj v hv, hj w hw⟩
  · rintro ⟨v, hv, w, hw, hne, hvj, hwj⟩
    refine ⟨{v ∈ E | v ∉ D j}, fun _ h => h.1, ⟨fun _ h => ⟨j, rfl, h.2⟩, fun K hK hKj => ?_⟩,
      v, ⟨hv, hvj⟩, w, ⟨hw, hwj⟩, hne⟩
    obtain ⟨k, hk, -⟩ := hK v ⟨hv, hvj⟩
    exact Set.singleton_subset_iff.2 (hKj hk ▸ hk)

end Cascade.DutyAssignment.Services.Division
