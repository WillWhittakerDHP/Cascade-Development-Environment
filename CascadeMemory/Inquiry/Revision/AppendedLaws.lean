import Inquiry.Revision
import Organization.Atoms

/-!
# Appending laws to an input with an organization

`Inquiry.lawsBelow` and `Cascade.Reference.callsBelow` are one function (`lawsBelow_eq_callsBelow`).  Appending laws
leaves the admitted interpretations the same when the constraints call only laws already present
(`admissible_appendLaws_of_lawsBelow`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

theorem lawsBelow_eq_callsBelow : _root_.Inquiry.lawsBelow = Reference.callsBelow := by
  funext n φ
  induction φ <;> simp only [_root_.Inquiry.lawsBelow, Reference.callsBelow, *]

theorem admissible_appendLaws_of_lawsBelow (I : Input) (M : List Law)
    (hc : ∀ c ∈ I.constraints, _root_.Inquiry.lawsBelow I.laws.length c = true) (W : World) :
    Admissible (_root_.Inquiry.appendLaws I M) W ↔ Admissible I W := by
  rw [lawsBelow_eq_callsBelow] at hc
  rw [Organization.Atoms.admissible_iff, Organization.Atoms.admissible_iff]
  exact Reference.admissibleA_appendLaws_iff I.org.atoms I.toA M hc W

end Cascade.Inquiry.Revision
