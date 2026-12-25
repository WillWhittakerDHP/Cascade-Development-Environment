import CascadeMemory.DutyAssignment.Services.DivisionWindowChoice

/-!
# Dividing a recoded service

A recoding of histories under which agreement on each window corresponds neither gains nor loses a sound, clearing,
window-local division (`division_recode_iff`).  Making sending and receipt one event, and keeping them two under a law
that they agree, are related by such a recoding (`oneEvent_iff_law`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull WindowChoice

theorem division_recode_iff {ι₁ ι₂ J : Type} {X₁ : ι₁ → Type} {X₂ : ι₂ → Type} {u₁ : J → Set ι₁} {u₂ : J → Set ι₂}
    (e : (∀ i, X₁ i) → ∀ i, X₂ i) (he : ∀ j x y, AgreeOn (u₁ j) x y ↔ AgreeOn (u₂ j) (e x) (e y))
    (Γ G : Set (∀ i, X₁ i)) (W : Set (∀ i, X₂ i)) :
    (∃ D, WindowLocal u₁ D ∧ Clears G D ∧ Sound Γ (e ⁻¹' W) D) ↔
      ∃ D, WindowLocal u₂ D ∧ Clears (e '' G) D ∧ Sound (e '' Γ) W D := by
  have hH : ∀ x, e x ∈ H u₂ (e '' G) ↔ x ∈ H u₁ G := fun x => by simp [H, he]
  rw [division, division]
  exact ⟨by rintro h _ ⟨⟨x, hx, rfl⟩, hxH⟩; exact h ⟨hx, (hH x).1 hxH⟩,
    fun h x hx => h ⟨⟨x, hx.1, rfl⟩, (hH x).2 hx.2⟩⟩

theorem oneEvent_iff_law (G : Set HistA) (W' : Set Hist) :
    (∃ D, WindowLocal winA D ∧ Clears G D ∧ Sound Set.univ (embA ⁻¹' W') D) ↔
      ∃ D, WindowLocal win2 D ∧ Clears (embA '' G) D ∧ Sound ΓLaw W' D := by
  have hr : embA '' Set.univ = ΓLaw := by
    ext y; exact ⟨by rintro ⟨x, -, rfl⟩; exact embA_mem_law x, fun h => (embA_surj y h).imp fun _ h => ⟨trivial, h⟩⟩
  rw [division_recode_iff embA (u₂ := win2) ?_, hr]
  rintro (_ | _) x y <;> simp [AgreeOn, winA, win2, embA]

end Cascade.DutyAssignment.Services.Division
