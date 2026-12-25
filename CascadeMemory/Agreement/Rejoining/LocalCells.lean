import CascadeMemory.Agreement.Rejoining.Reconstruction
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Local images as a record of tests

Take as tests the local cells of a carrier, the cases of it with a given local reading.  Which cells a subfamily of the
carrier meets says the same as its local images (`same_cells_iff`), and the greatest subfamily of the carrier with the
same record is the reconstruction from those images (`hull_cells_inter`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Reconstruction
open FutureTests.Calculus (Same hull)

variable {X ι : Type} {L : ι → Type}

/-- The local cells of `S`: for each description, the cases of `S` with a given reading. -/
def cells (S : Set X) (r : ∀ i, X → L i) : Set (Set X) := {T | ∃ i a, T = {x ∈ S | r i x = a}}

variable {S : Set X} {r : ∀ i, X → L i}

theorem same_cells_iff {D D' : Set X} (hD : D ⊆ S) (hD' : D' ⊆ S) : Same (cells S r) D D' ↔ E r D = E r D' := by
  have key : ∀ {A}, A ⊆ S → ∀ i a, FutureTests.Calculus.Hit A {x ∈ S | r i x = a} ↔ a ∈ E r A i := fun hA _ _ =>
    ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.2⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, hA hx, h⟩⟩
  simp only [funext_iff, Set.ext_iff, ← key hD, ← key hD']
  exact ⟨fun h i a => h _ ⟨i, a, rfl⟩, fun h T ⟨i, a, hT⟩ => hT ▸ h i a⟩

theorem hull_cells_inter {D : Set X} (hD : D ⊆ S) : hull (cells S r) D ∩ S = R S r (E r D) := by
  ext x
  refine ⟨fun ⟨h, hx⟩ => ⟨hx, fun i => ?_⟩, fun h => ⟨?_, h.1⟩⟩
  · obtain ⟨d, hd, hdx⟩ := h _ ⟨i, r i x, rfl⟩ ⟨hx, rfl⟩
    exact ⟨d, hd, hdx.2⟩
  · rintro _ ⟨i, _, rfl⟩ ⟨-, rfl⟩
    obtain ⟨d, hd, hdx⟩ := h.2 i
    exact ⟨d, hd, hD hd, hdx⟩

end Cascade.Agreement.Rejoining.Reconstruction
