import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.Causation.DifferenceHypergraph.CertificatesAsSupports
import CascadeMemory.Causation.HalpernPearl.FlatModel

/-!
# Certificates and attribution for an idle disjunct

For `C = x₁ ∨ (x₀ ∧ x₂)` on the full cube, `x₀` belongs to no minimal defeating set and no minimal certificate at `110`,
although it is an original cause there (`orig`); at `101` and `111` it belongs to a minimal
certificate.  Observing `x₀ = x₁ = 1` certifies `C` at both `110` and `111`, while `x₀ = 1`
is an updated cause only at `111` (`certified_alike_attributed_apart`).
-/

set_option autoImplicit false

namespace Cascade.Causation.HalpernPearl.Examples.IdleRoots

open DifferenceHypergraph Actual.MinimalEdits
open DutyAssignment.Contribution (JointButFor MinimalCause)

theorem rejected : (toSet C)ᶜ = {![false, false, false], ![true, false, false], ![false, false, true]} := by
  ext y
  simp only [toSet, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert y; decide

theorem differenceSets_act : Δ act '' (toSet C)ᶜ = {{0, 1}, {1}, {0, 1, 2}} := by
  have h1 : Δ act ![false, false, false] = {0, 1} := by ext i; fin_cases i <;> simp [Δ, act]
  have h2 : Δ act ![true, false, false] = {1} := by ext i; fin_cases i <;> simp [Δ, act]
  have h3 : Δ act ![false, false, true] = {0, 1, 2} := by ext i; fin_cases i <;> simp [Δ, act]
  rw [rejected, Set.image_insert_eq, Set.image_pair, h1, h2, h3]

theorem certifies_iff_rejected (T : Set (Fin 3)) (x : Fin 3 → Bool) : Certifies Set.univ (toSet C) T x ↔
    ∀ y ∈ ({![false, false, false], ![true, false, false], ![false, false, true]} : Set (Fin 3 → Bool)),
      (Δ x y ∩ T).Nonempty := by
  rw [certifies_iff, ← rejected]; simp

theorem certifies_110 (T : Set (Fin 3)) : Certifies Set.univ (toSet C) T act ↔ {1} ⊆ T := by
  simp [certifies_iff_rejected, Δ, act, Set.Nonempty, Fin.exists_fin_succ]
  tauto

theorem certifies_101 (T : Set (Fin 3)) :
    Certifies Set.univ (toSet C) T ![true, false, true] ↔ {0, 2} ⊆ T := by
  simp [certifies_iff_rejected, Δ, Set.Nonempty, Fin.exists_fin_succ, Set.insert_subset_iff]
  tauto

theorem certifies_111 (T : Set (Fin 3)) :
    Certifies Set.univ (toSet C) T ![true, true, true] ↔ {1} ⊆ T ∨ {0, 2} ⊆ T := by
  simp [certifies_iff_rejected, Δ, Set.Nonempty, Fin.exists_fin_succ, Set.insert_subset_iff]
  tauto

theorem minimalCause_act (S : Set (Fin 3)) : MinimalCause Set.univ (toSet C) S act ↔ S = {1} := by
  have h : ∀ S, JointButFor Set.univ (toSet C) S act ↔ {1} ⊆ S := fun S => by
    rw [jointButFor_iff_not_certifies_compl ⟨trivial, rfl⟩, certifies_110]; simp
  simp only [MinimalCause, h]
  exact (Set.minimal_iff_forall_ssubset (P := ({1} ⊆ ·))).symm.trans minimal_ge_iff

theorem minimal_certificates (T : Set (Fin 3)) :
    (Minimal (Certifies Set.univ (toSet C) · act) T ↔ T = {1}) ∧
    (Minimal (Certifies Set.univ (toSet C) · ![true, false, true]) T ↔ T = {0, 2}) ∧
    (Minimal (Certifies Set.univ (toSet C) · ![true, true, true]) T ↔ T = {1} ∨ T = {0, 2}) := by
  simp only [certifies_110, certifies_101, certifies_111]
  refine ⟨minimal_ge_iff, minimal_ge_iff, fun h => ?_, ?_⟩
  · exact h.1.imp (fun e => (h.2 (.inl subset_rfl) e).antisymm e) fun e => (h.2 (.inr subset_rfl) e).antisymm e
  · rintro (rfl | rfl) <;> refine ⟨by simp, fun S hS hle => ?_⟩ <;> rcases hS with hS | hS
    · exact hS
    · exact absurd (hle (hS (.inl rfl))) (by simp)
    · exact absurd (hle (hS rfl)) (by simp)
    · exact hS

theorem certified_alike_attributed_apart :
    (∀ x ∈ ({act, ![true, true, true]} : Set (Fin 3 → Bool)), x 0 = true ∧ x 1 = true ∧
      Certifies Set.univ (toSet C) {0, 1} x) ∧
    ¬ UpdatedCause (α := fun _ => Bool) (C · = true) act 0 ∧
    UpdatedCause (α := fun _ => Bool) (C · = true) ![true, true, true] 0 ∧
    MinimalDefeatingEdit (α := fun _ => Bool) (C · = true) ![true, true, true] ![false, false, true] := by
  refine ⟨?_, not_upd, by unfold UpdatedCause; decide, ?_⟩
  · rintro x (rfl | rfl)
    · exact ⟨rfl, rfl, (certifies_110 _).2 (by simp)⟩
    · exact ⟨rfl, rfl, (certifies_111 _).2 (by simp)⟩
  · unfold MinimalDefeatingEdit; decide

end Cascade.Causation.HalpernPearl.Examples.IdleRoots
