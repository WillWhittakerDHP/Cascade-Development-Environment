import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# The local hull over single coordinates

With one window per coordinate the local hull is the product of the coordinate projections, so by
`hull_least` the least product of coordinate sets containing the family.  A family is such a product iff it
equals this hull (`Organization.Views.BooleanReadings.box_iff_closed`, with
`Form.Glue.Attachment.canon_range_familyOf`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull

variable {ι : Type} {X : ι → Type}

theorem hull_singletons (D : Set (∀ i, X i)) :
    H (fun i => {i}) D = Set.univ.pi fun i => (· i) '' D := by
  ext x; simp [H, AgreeOn, eq_comm]

end Cascade.Form.Splits.LocalHull
