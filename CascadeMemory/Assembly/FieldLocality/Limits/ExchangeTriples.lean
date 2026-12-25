import Cascade.Assembly

/-!
# Middle exchange with neither saturation does not come from a family

The two relations that a family gives to `Cascade.Assembly.amalg_iff_exchange` have the family itself as their common
domain on situations.  The relations of `Cascade.Relational.Separations.me_neither` have different ones, so they come
from no family (`me_neither_not_presurgery`).  For families see `Cascade.Assembly.Unsaturated.amalg_without_saturation`.
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.Limits

open Cascade.Relational.Separations

theorem me_neither_not_presurgery {I : Type} (Γ : Set (Fin 3)) (S : PreSurgery Γ Unit Unit I) :
    ¬ (insRel S = Rb ∧ outRel S = Sb) := by
  rintro ⟨h, h'⟩
  have h₀ : insRel S () 0 := h ▸ .inl rfl
  have : Sb 0 () := h' ▸ ⟨h₀.1, rfl⟩
  simp [Sb] at this

end Cascade.Assembly.FieldLocality.Limits
