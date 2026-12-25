import CascadeMemory.Organization.Symmetry.LabelFreeReadings
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# An asymmetric reading need not come from a connection

The row pattern, that `b` is related to `a` and to `c` while `a` is not related to `c`, holds of "exactly one of the
two has `P`" whenever `b` alone has `P`.  So it can hold where no two elements are linked (`row_of_self_link`, with `P`
carrying a self-link), and where no two wholes share a member (`row_of_member_count`, with `P` having exactly two
members).
-/

set_option autoImplicit false

namespace Cascade.Organization.Symmetry

theorem row_of_self_link : let E : Fin 3 → Fin 3 → Prop := fun x y => x = 1 ∧ y = 1
    (∀ x y, x ≠ y → ¬ E x y) ∧ Row (fun x y => Xor (E x x) (E y y)) 0 1 2 := by
  unfold Row Xor; decide

theorem row_of_member_count : let members : Fin 3 → Finset (Fin 4) := ![{0}, {1, 2}, {3}]
    (∀ v w, v ≠ w → Disjoint (members v) (members w)) ∧
      Row (fun v w => Xor ((members v).card = 2) ((members w).card = 2)) 0 1 2 := by
  unfold Row Xor; decide

end Cascade.Organization.Symmetry
