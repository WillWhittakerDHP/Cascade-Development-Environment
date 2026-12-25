import CascadeMemory.Inquiry.ChangeVersusRevision.GroundEffects

/-!
# Recovery of the past from the present

* Under a fixed law the present determines the past exactly when the law is backward-deterministic
  (`present_injective_iff`).
* Both history attributions of `Examples.BookTable.present_forgets_past` are lawful under `onlyBook`, since the identity
  law is contained in it (`Examples.BookTable.present_forgets_past_fixed_law`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

theorem present_injective_iff {W : Type} (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' → H = H') ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  rw [← present_sufficient_iff]
  simp only [ground_effects_determine]

end Cascade.Inquiry.ChangeVersusRevision

namespace Cascade.Inquiry.ChangeVersusRevision.Examples.BookTable

theorem H₁_lawful : H₁ ⊆ lawful onlyBook := fun _ h => h.1.1

theorem H₂_lawful : H₂ ⊆ lawful onlyBook := by
  rintro ⟨w, w'⟩ ⟨h, -⟩
  simp only [lawful, Set.mem_ofPred_eq] at h ⊢
  subst h; rfl

theorem present_forgets_past_fixed_law :
    H₁ ⊆ lawful onlyBook ∧ H₂ ⊆ lawful onlyBook ∧ present H₁ = present H₂ ∧
      present (H₁ ∩ before bookOn) ≠ present (H₂ ∩ before bookOn) := by
  refine ⟨H₁_lawful, H₂_lawful, same_present, ?_⟩
  rw [present_forgets_past.1, present_forgets_past.2]
  intro h
  have : ((true, true) : C) ∈ ({(true, false)} : Set C) := by rw [h]; simp
  simp at this

end Cascade.Inquiry.ChangeVersusRevision.Examples.BookTable
