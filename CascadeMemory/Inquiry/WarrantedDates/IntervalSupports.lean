import CascadeMemory.Inquiry.WarrantedDates.Forgetting

/-!
# Supports and withdrawals for an interval verdict

The minimal withdrawals that defeat a verdict on every date of `I` are the minimal ones among the per-date minimal
withdrawals.  The minimal supports of the interval verdict do not determine the per-date families: an alternative
support at one date can be absent from all of them (`interval_supports_forget_alternatives`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates.Forgetting

variable {T ρ : Type*} [DecidableEq ρ]

theorem minimal_withdrawal_interval_iff (warr : T → Finset ρ → Prop) (I : Set T) (K Y : Finset ρ) :
    Minimal (fun Y => ¬ ∀ t ∈ I, warr t (K \ Y)) Y ↔
      Minimal (fun Y => ∃ t ∈ I, Minimal (fun Z => ¬ warr t (K \ Z)) Y) Y := by
  simp only [not_forall, exists_prop]
  constructor
  · rintro ⟨⟨t, ht, hY⟩, hmin⟩
    exact ⟨⟨t, ht, hY, fun Z hZ hZY => hmin ⟨t, ht, hZ⟩ hZY⟩,
      fun Z ⟨u, hu, hZ⟩ hZY => hmin ⟨u, hu, hZ.prop⟩ hZY⟩
  · rintro ⟨⟨t, ht, hY⟩, hmin⟩
    refine ⟨⟨t, ht, hY.prop⟩, fun Z ⟨u, hu, hZ⟩ hZY => ?_⟩
    obtain ⟨X, hXZ, hX⟩ := exists_minimal_le_of_wellFoundedLT (fun Z => ¬ warr u (K \ Z)) Z hZ
    exact (hmin ⟨u, hu, hX⟩ (hXZ.trans hZY)).trans hXZ

theorem interval_supports_forget_alternatives :
    let warr : Bool → Finset Bool → Prop := fun t S => true ∈ S ∨ (t = true ∧ false ∈ S)
    (∀ S, Minimal (fun S => ∀ t ∈ (Finset.univ : Finset Bool), warr t S) S ↔ S = {true}) ∧
      Minimal (warr true) {false} ∧
      {true, false} ∈ unionsOfMinimal warr Finset.univ ∧
      ¬ Minimal (fun S => ∀ t ∈ (Finset.univ : Finset Bool), warr t S) {true, false} := by
  intro warr
  have h1 : ∀ S, Minimal (fun S => ∀ t ∈ (Finset.univ : Finset Bool), warr t S) S ↔ S = {true} := by
    unfold Minimal; decide
  have h2 : Minimal (warr true) {false} := by unfold Minimal; decide
  have h3 : Minimal (warr false) {true} := by unfold Minimal; decide
  refine ⟨h1, h2, ⟨fun t => {!t}, fun t _ => ?_, by decide⟩, by rw [h1]; decide⟩
  cases t
  · exact h3
  · exact h2

end Cascade.Inquiry.WarrantedDates.Forgetting
