import CascadeMemory.Listed.Expansion.RegisterExpansion

/-!
# Growing the family and growing the listing

"No listed bearer has the property" is asked of a family `Γ` of situations and a listing `L` of bearers.  Either can
grow.  A settled "none" survives both growths iff no new cell, a pair of a situation and a bearer that were not both
present before, is positive (`settledNone_grow_iff`); old cells need no new check.  Keeping one of the two fixed gives
the certificate for the other growth alone.  The growths are independent, and surviving each alone does not give
surviving both, since a new bearer may have the property in a new situation only (`growths_independent`).  Over a
nonempty listing both are enlargements of one family, that of the cells (`settledNone_iff_cells`).
-/

set_option autoImplicit false

namespace Cascade.Listed.Expansion
open Cascade.Answer

variable {S B : Type} {P : S → B → Prop} {Γ Γ' : Set S} {L L' : Set B}

/-- Over the family `Γ` it is settled that no bearer listed in `L` has `P`. -/
def SettledNone (P : S → B → Prop) (Γ : Set S) (L : Set B) : Prop :=
  Field.Determined Γ (fun s => ∀ b ∈ L, ¬ P s b) True

theorem settledNone_iff : SettledNone P Γ L ↔ Γ.Nonempty ∧ ∀ s ∈ Γ, ∀ b ∈ L, ¬ P s b := by
  simp only [SettledNone, Field.Determined, eq_iff_iff, iff_true]

theorem settledNone_grow_iff (hΓ : Γ ⊆ Γ') (h : SettledNone P Γ L) :
    SettledNone P Γ' L' ↔ ∀ s ∈ Γ', ∀ b ∈ L', ¬ (s ∈ Γ ∧ b ∈ L) → ¬ P s b := by
  rw [settledNone_iff] at h ⊢
  exact ⟨fun h' s hs b hb _ => h'.2 s hs b hb, fun h' => ⟨h.1.mono hΓ, fun s hs b hb hP =>
    h' s hs b hb (fun hc => h.2 s hc.1 b hc.2 hP) hP⟩⟩

theorem growths_independent :
    (∃ P : Bool → Bool → Prop, SettledNone P {false} {false} ∧
      ¬ SettledNone P Set.univ {false} ∧ SettledNone P {false} Set.univ) ∧
    (∃ P : Bool → Bool → Prop, SettledNone P {false} {false} ∧
      SettledNone P Set.univ {false} ∧ ¬ SettledNone P {false} Set.univ) ∧
    ∃ P : Bool → Bool → Prop, SettledNone P {false} {false} ∧
      SettledNone P Set.univ {false} ∧ SettledNone P {false} Set.univ ∧ ¬ SettledNone P Set.univ Set.univ := by
  simp only [settledNone_iff]
  exact ⟨⟨fun s b => s = true ∧ b = false, by simp⟩, ⟨fun s b => s = false ∧ b = true, by simp⟩,
    ⟨fun s b => s = true ∧ b = true, by simp⟩⟩

theorem settledNone_iff_cells (hL : L.Nonempty) :
    SettledNone P Γ L ↔ Field.Determined (Γ ×ˢ L) (fun c => ¬ P c.1 c.2) True := by
  simp only [settledNone_iff, Field.Determined, Set.prod_nonempty_iff, hL, and_true, eq_iff_iff, iff_true,
    Set.mem_prod, and_imp, Prod.forall]
  exact and_congr_right fun _ => ⟨fun h s b hs hb => h s hs b hb, fun h s hs b hb => h s b hs hb⟩

end Cascade.Listed.Expansion
