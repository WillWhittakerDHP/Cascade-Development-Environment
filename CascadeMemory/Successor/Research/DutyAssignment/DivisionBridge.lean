import Research.DutyAssignment.WeakestRule
import Research.Organized.LocalHull
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Bridge to B055's division theorem (B056, item 7)

The first section is a verbatim excerpt of `Research/DutyDivision.lean` at
exp:71f0da6cd740ae982dcb276b18546df66e15107f (card je8trn4m), namespace `B055.DutyDivision`:
the declarations `WindowLocal`, `Sound`, `Clears`, `canon`, `windowLocal_canon`, `iInter_canon`,
`clears_canon`, `localConj_iInter`, `hull_subset_of_clears`, `division`, copied unchanged (only
the section header is ours).  It is an excerpt, not the whole file.

The bridge (`Duty.DivisionBridge`): with one window `s` (`J = Unit`), admitted family `Γ = L`,
service `W = G`, intended histories `Γ ∩ W`, and the new bearer judged on the window restriction
`p = proj s`, `Duty.exists_sound_clearing_iff_separates` and `B055.DutyDivision.division` state the
same thing (`single_window_division_iff`).  Item 1 is more general in allowing any `p`, not only a
coordinate restriction; `division` is more general in allowing many windows and any intended `G`.
-/

set_option autoImplicit false

namespace B055.DutyDivision

open RR18.LocalHull

section General

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

/-- Each duty `D j` depends only on the coordinates in its window `u j`. -/
def WindowLocal (D : J → Set (∀ i, X i)) : Prop := ∀ j, ReadsOnly (u j) (fun x => x ∈ D j)

/-- Sound on `Γ`: every admitted history in which all components comply has the service. -/
def Sound (Γ W : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) : Prop := Γ ∩ ⋂ j, D j ⊆ W

/-- Clears `G`: every history of `G` meets every duty. -/
def Clears (G : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) : Prop := G ⊆ ⋂ j, D j

/-- The canonical assignment: component `j` must look, on its window, like some history of `G`. -/
def canon (G : Set (∀ i, X i)) (j : J) : Set (∀ i, X i) := {x | ∃ g ∈ G, AgreeOn (u j) x g}

theorem windowLocal_canon (G : Set (∀ i, X i)) : WindowLocal u (canon u G) := by
  intro j x y hxy
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).symm.trans (h i hi)⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).trans (h i hi)⟩

/-- The canonical assignment's conjunction is the hull. -/
theorem iInter_canon (G : Set (∀ i, X i)) : (⋂ j, canon u G j) = H u G := by
  ext x; simp [canon, H]

theorem clears_canon (G : Set (∀ i, X i)) : Clears G (canon u G) := by
  rw [Clears, iInter_canon]; exact subset_hull u G

/-- The conjunction of a window-local assignment is a window-local conjunction. -/
theorem localConj_iInter {D : J → Set (∀ i, X i)} (hD : WindowLocal u D) :
    LocalConj u (⋂ j, D j) :=
  ⟨fun j x => x ∈ D j, hD, fun _ => Set.mem_iInter⟩

/-- **Every clearing window-local assignment demands no more than the hull**: its conjunction
contains `H G`.  So the canonical assignment is the strictest clearing one. -/
theorem hull_subset_of_clears {G : Set (∀ i, X i)} {D : J → Set (∀ i, X i)}
    (hD : WindowLocal u D) (hG : Clears G D) : H u G ⊆ ⋂ j, D j :=
  hull_least u G _ (localConj_iInter u hD) hG

/-- **Division theorem.**  A window-local assignment that clears `G` and is sound on `Γ`
exists iff `Γ ∩ H G ⊆ W`.  (No hypothesis `G ⊆ Γ ∩ W` is needed for the equivalence.) -/
theorem division (Γ W G : Set (∀ i, X i)) :
    (∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Clears G D ∧ Sound Γ W D) ↔
      Γ ∩ H u G ⊆ W := by
  constructor
  · rintro ⟨D, hD, hG, hS⟩
    exact fun x ⟨hxΓ, hxH⟩ => hS ⟨hxΓ, hull_subset_of_clears u hD hG hxH⟩
  · intro h
    refine ⟨canon u G, windowLocal_canon u G, clears_canon u G, ?_⟩
    rw [Sound, iInter_canon]; exact h

end General

end B055.DutyDivision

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

end Duty.DivisionBridge
