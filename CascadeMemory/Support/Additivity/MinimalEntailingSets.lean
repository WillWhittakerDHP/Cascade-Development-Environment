import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Fault bounds and reserves by minimal entailing sets

Among finitely many present grounds, the sets of units to be met for establishment can be tested on the
inclusion-minimal entailing sets alone, and a ground is a reserve iff it lies in one of them.
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

variable {G M U : Type*} {c : G → Set M} {C : Set M} {T : Finset G}

theorem exists_minimal_entails {S : Finset G} (hS : S ⊆ T) (h : Entails c C S) :
    ∃ S' ⊆ S, Minimal (fun S => S ⊆ T ∧ Entails c C S) S' :=
  exists_minimal_le_of_wellFoundedLT _ S ⟨hS, h⟩

theorem established_iff_minimal_transversal [DecidableEq U] (u : G → U) (k : ℕ) :
    Established c u C k T ↔
      ∀ F : Finset U, (∀ S, Minimal (fun S => S ⊆ T ∧ Entails c C S) S → ∃ g ∈ S, u g ∈ F) → k < F.card := by
  rw [established_iff_transversal]
  refine forall_congr' fun F => imp_congr_left ⟨fun h S hS => h S hS.1.1 hS.1.2, fun h S hS hE => ?_⟩
  obtain ⟨S', hle, hS'⟩ := exists_minimal_entails hS hE
  obtain ⟨g, hg, hu⟩ := h S' hS'
  exact ⟨g, hle hg, hu⟩

theorem reserve_iff_mem_minimal [DecidableEq G] {b : G} :
    Reserve c C b T ↔ ∃ S, Minimal (fun S => S ⊆ T ∧ Entails c C S) S ∧ b ∈ S := by
  rw [reserve_iff]
  constructor
  · rintro ⟨S, hS, -, hE, hn⟩
    obtain ⟨S', hle, hS'⟩ := exists_minimal_entails hS hE
    exact ⟨S', hS', by_contra fun hb => hn (entails_mono c C (Finset.subset_erase.2 ⟨hle, hb⟩) hS'.1.2)⟩
  · rintro ⟨S, hS, hb⟩
    exact ⟨S, hS.1.1, hb, hS.1.2, fun h => Finset.notMem_erase b S
      (hS.2 ⟨(Finset.erase_subset _ _).trans hS.1.1, h⟩ (Finset.erase_subset _ _) hb)⟩

end Cascade.Support.Additivity
