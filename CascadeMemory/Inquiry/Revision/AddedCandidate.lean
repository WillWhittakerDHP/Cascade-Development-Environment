import Inquiry.Revision
import Organization.Atoms

/-!
# Adding a candidate commutes with forgetting the organization

Adding a candidate referent to an input and then taking its organization-free part is adding the candidate to that
part (`toA_addCandidate`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

theorem toA_addCandidate (I : Input) (d : Nat) (o : Option Nat) :
    (_root_.Inquiry.addCandidate I d o).toA = I.toA.addCandidate d o := rfl

end Cascade.Inquiry.Revision
