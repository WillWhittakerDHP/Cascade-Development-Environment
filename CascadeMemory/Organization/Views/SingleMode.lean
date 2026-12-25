import CascadeMemory.Form.Glue.Attachment.CoveringWindows
import CascadeMemory.Organization.Views.BooleanReadings

/-!
# One mode suffices iff the criterion is its own hull over single parts

The canonical candidate that `BooleanReadings` builds from the separate parts is the local hull with one
window per part (`canon_range_familyOf`), which is the least box containing the criterion
(`Form.Splits.LocalHull.hull_singletons`, `hull_least`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.BooleanReadings

open Form.Splits.LocalHull Form.Glue.Attachment

variable {P : Type} {V : P → Type} (Cr : Set (∀ p, V p))

theorem represents_unit_iff_hull :
    (∃ R : Reading Unit V, Represents R Cr) ↔ H (fun p => {p}) Cr = Cr := by
  rw [represents_unit_iff, box_iff_closed, singles, canon_range_familyOf, eq_comm]

end Cascade.Organization.Views.BooleanReadings
