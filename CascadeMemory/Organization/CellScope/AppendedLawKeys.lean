import Cascade.Reference.Consequences
import CascadeMemory.Organization.CellScope.CallLocality

/-!
# The keys a formula reads after laws are appended

If a formula calls only laws already present, appending laws leaves the keys it reads unchanged.  `callsBelow` bounds
the indices of the calls written in the formula; it does not list the laws that `ckeys` follows.  A law with a smaller
index that no call reaches is within the bound and is not followed, and a call out of range fails the bound and
contributes no key.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference

theorem ckeys_append (L M : List Law) (φ : Fml) (h : callsBelow L.length φ = true) :
    ckeys (L ++ M) φ = ckeys L φ := by
  induction φ with
  | law i args =>
    have hi : i < L.length := by simpa [callsBelow] using h
    rw [ckeys_law_some (List.getElem?_eq_getElem hi),
      ckeys_law_some ((List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi)),
      List.take_append_of_le_length hi.le]
  | _ => simp_all [callsBelow, ckeys]

end Cascade.Organization.CellScope.Listing
