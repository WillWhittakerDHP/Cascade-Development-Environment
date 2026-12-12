import Research.DutyDivision

/-!
# Critic check (B056, critic-1): the single-window bridge against the actual B055 file

`Duty.DivisionBridge.single_window_division_iff` (exp:94903be4, `Research/DutyAssignment/DivisionBridge.lean`)
was proved against a verbatim *excerpt* of `B055.DutyDivision`.  Here its statement is restated verbatim
(with `Duty.Separates`-free left side) and proved against the real `Research/DutyDivision.lean`
(sha256 e8d12b0c…, the file of card je8trn4m), importing it unchanged.  The proof does not use
the B056 library.
-/

set_option autoImplicit false

namespace CriticB056.DivisionBridgeCheck

open RR18.LocalHull

variable {ι : Type} {X : ι → Type}

/-- The single-window bridge, with the real `B055.DutyDivision` declarations. -/
theorem single_window_division_iff (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, proj s h ∈ A → h ∈ W) ∧ proj s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), B055.DutyDivision.WindowLocal (fun _ => s) D ∧
        B055.DutyDivision.Clears (Γ ∩ W) D ∧ B055.DutyDivision.Sound Γ W D := by
  rw [B055.DutyDivision.division]
  constructor
  · rintro ⟨A, hS, hC⟩ x ⟨hxΓ, hx⟩
    obtain ⟨d, hd, hxd⟩ := hx ()
    have hpd : proj s x = proj s d := (proj_eq_iff s x d).2 hxd
    exact hS x hxΓ (hpd ▸ hC ⟨d, hd, rfl⟩)
  · intro hh
    refine ⟨proj s '' (Γ ∩ W), fun h hΓ ⟨d, hd, he⟩ => hh ⟨hΓ, fun _ => ⟨d, hd, ?_⟩⟩, le_rfl⟩
    exact (proj_eq_iff s h d).1 he.symm

end CriticB056.DivisionBridgeCheck
