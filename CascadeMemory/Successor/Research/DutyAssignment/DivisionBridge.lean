import Research.DutyAssignment.WeakestRule
import Research.DutyDivision
import Research.Organized.LocalHull
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Bridge to B055's division theorem (B056, item 7)

`B055.DutyDivision` (`WindowLocal`, `Sound`, `Clears`, `canon`, `division` and the lemmas between
them) is `Research/DutyDivision.lean` (card je8trn4m), imported.

The bridge (`Duty.DivisionBridge`): with one window `s` (`J = Unit`), admitted family `Γ = L`,
service `W = G`, intended histories `Γ ∩ W`, and the new bearer judged on the window restriction
`p = proj s`, `Duty.exists_sound_clearing_iff_separates` and `B055.DutyDivision.division` state the
same thing (`single_window_division_iff`).  Item 1 is more general in allowing any `p`, not only a
coordinate restriction; `division` is more general in allowing many windows and any intended `G`.
-/

set_option autoImplicit false

namespace Duty.DivisionBridge

open RR18.LocalHull

variable {ι : Type} {X : ι → Type}

/-- Separation by a window restriction is B055's one-window hull condition. -/
theorem separates_proj_iff_hull (s : Set ι) (Γ W : Set (∀ i, X i)) :
    LawTransport.Descends Γ (Research.WindowGluing.res s) W ↔
      Γ ∩ H (fun _ : Unit => s) (Γ ∩ W) ⊆ W := by
  rw [exact_rule_exists_iff]
  constructor
  · rintro hsep x ⟨hxΓ, hx⟩
    obtain ⟨d, ⟨hdΓ, hdW⟩, hxd⟩ := hx ()
    exact hsep d hdΓ x hxΓ ((proj_eq_iff s x d).2 hxd).symm hdW
  · intro hh h hΓ h' hΓ' he hW
    exact hh ⟨hΓ', fun _ => ⟨h, ⟨hΓ, hW⟩, (proj_eq_iff s h' h).1 he.symm⟩⟩

/-- **Item 1 is the single-window instance of `division`.**  A sound, clearing rule on the window
restriction exists (item 1 form) iff a sound window-local one-bearer division clearing `Γ ∩ W`
exists (B055 form). -/
theorem single_window_division_iff (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, Research.WindowGluing.res s h ∈ A → h ∈ W) ∧ Research.WindowGluing.res s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), B055.DutyDivision.WindowLocal (fun _ => s) D ∧
        B055.DutyDivision.Clears (Γ ∩ W) D ∧ B055.DutyDivision.Sound Γ W D := by
  rw [exists_sound_clearing_iff_separates, B055.DutyDivision.division, separates_proj_iff_hull]

/-- Critic-1's check (B056): the statement of `single_window_division_iff`, proved straight from
`B055.DutyDivision.division` without the B056 library.  (The check was written when this bridge was
proved against an excerpt of `B055.DutyDivision`; here both import the real file.) -/
example (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, Research.WindowGluing.res s h ∈ A → h ∈ W) ∧ Research.WindowGluing.res s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), B055.DutyDivision.WindowLocal (fun _ => s) D ∧
        B055.DutyDivision.Clears (Γ ∩ W) D ∧ B055.DutyDivision.Sound Γ W D := by
  rw [B055.DutyDivision.division]
  constructor
  · rintro ⟨A, hS, hC⟩ x ⟨hxΓ, hx⟩
    obtain ⟨d, hd, hxd⟩ := hx ()
    have hpd : Research.WindowGluing.res s x = Research.WindowGluing.res s d := (proj_eq_iff s x d).2 hxd
    exact hS x hxΓ (hpd ▸ hC ⟨d, hd, rfl⟩)
  · intro hh
    refine ⟨Research.WindowGluing.res s '' (Γ ∩ W), fun h hΓ ⟨d, hd, he⟩ => hh ⟨hΓ, fun _ => ⟨d, hd, ?_⟩⟩, le_rfl⟩
    exact (proj_eq_iff s h d).1 he.symm

end Duty.DivisionBridge
