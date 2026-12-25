import CascadeMemory.Organization.CellGen.CellNumbering

/-!
# Numbering cells by first occurrence

`Spec.sigs` keeps the last occurrence of each realized signature.  `firstSigs` keeps the first, and also depends on the
order of the listing (`firstSigs_reordered`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellGen.CellNumbering
open _root_.Organization.CellGen

/-- The realized signatures in the order of their first occurrence. -/
def firstSigs (S : Spec) : List (List Bool) := (S.bs.map S.sigOf).eraseDups

theorem firstSigs_reordered : ∃ S S' : Spec, Spec.ListingExtension S S' ∧ S'.bs = S.bs.reverse ∧
    firstSigs S = [[true], [false]] ∧ firstSigs S' = [[false], [true]] :=
  ⟨⟨1, [0], [10, 11], fun k b => k == 0 && b == 10⟩, ⟨1, [0], [11, 10], fun k b => k == 0 && b == 10⟩,
    ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, rfl, by decide, by decide⟩

end Cascade.Organization.CellGen.CellNumbering
