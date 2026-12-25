import CascadeMemory.DutyAssignment.Services.Division

/-!
# Dividing a service interval by interval

Coordinates may carry a time, and a part's window may be cut into one window per interval.  Every service that divides
with the windows `u` divides with the windows `v` exactly when every admitted history in the hull of the intended ones
for `v` is in their hull for `u` (`divides_with_iff`).  The service that two instants agree divides with one window on
both instants and not with a window for each (`cut_at_instants_no_division`).  With the windows left fixed, a
conjunction of services divides exactly when each conjunct does (`division_iInter_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type}

theorem divides_with_iff {K : Type} (u : J → Set ι) (v : K → Set ι) (Γ G : Set (∀ i, X i)) :
    (∀ W, (∃ D, WindowLocal u D ∧ Clears G D ∧ Sound Γ W D) → ∃ D, WindowLocal v D ∧ Clears G D ∧ Sound Γ W D) ↔
      Γ ∩ H v G ⊆ H u G := by
  simp only [division]
  exact ⟨fun h => h _ Set.inter_subset_right, fun h W hW x hx => hW ⟨hx.1, h hx⟩⟩

theorem division_iInter_iff {T : Type} (u : J → Set ι) (Γ G : Set (∀ i, X i)) (W : T → Set (∀ i, X i)) :
    (∃ D, WindowLocal u D ∧ Clears G D ∧ Sound Γ (⋂ t, W t) D) ↔
      ∀ t, ∃ D, WindowLocal u D ∧ Clears G D ∧ Sound Γ (W t) D := by
  simp only [division, Set.subset_iInter_iff]

theorem cut_at_instants_no_division :
    let W : Set (Bool → Bool) := {x | x false = x true}
    (∃ D, WindowLocal (fun _ : Unit => Set.univ) D ∧ Clears W D ∧ Sound Set.univ W D) ∧
      ¬ ∃ D, WindowLocal (fun t : Bool => {t}) D ∧ Clears W D ∧ Sound Set.univ W D := by
  intro W
  rw [division, division]
  constructor
  · rintro x ⟨-, hx⟩
    obtain ⟨g, hg, h⟩ := hx ()
    exact (h _ trivial).trans (Eq.trans hg (h _ trivial).symm)
  · exact fun h => Bool.false_ne_true (@h id ⟨trivial, fun t => ⟨fun _ => t, rfl, by simp [AgreeOn]⟩⟩)

end Cascade.DutyAssignment.Services.Division
