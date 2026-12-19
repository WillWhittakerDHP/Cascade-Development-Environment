import Inquiry.Revision
import Organization.Atoms
/-! Trials for Inquiry.Revision (inward): route the core law-supply theorem through its
atom-signature counterpart in `Cascade.Reference.Consequences`, via the bridge
`Organization.Atoms.admissible_iff`. Statement restated exactly. -/
open Cascade Inquiry

namespace ReuseBlind

/-- `Inquiry.lawsBelow` and `Cascade.Reference.callsBelow` are the same function
(two textually identical definitions). -/
theorem lawsBelow_eq_callsBelow (n : Nat) : ∀ φ, lawsBelow n φ = Reference.callsBelow n φ
  | .not p => by rw [lawsBelow, Reference.callsBelow, lawsBelow_eq_callsBelow n p]
  | .and p q | .or p q | .allQ p q | .someQ p q => by
      rw [lawsBelow, Reference.callsBelow, lawsBelow_eq_callsBelow n p, lawsBelow_eq_callsBelow n q]
  | .law i _ => by rw [lawsBelow, Reference.callsBelow]
  | .tt | .ff | .denotes _ | .exists_ _ | .refIs _ _ | .coref _ _ | .attrIs _ _ _
  | .constituent _ _ | .member _ _ | .inComponent _ _ _ | .reaches _ _ _ => rfl

theorem admissible_appendLaws_iff' (I : Input) (M : List Law) (hwf : I.checkWF = true)
    (W : World) : Admissible (appendLaws I M) W ↔ Admissible I W := by
  have hcons : ∀ c ∈ I.toA.constraints, Reference.callsBelow I.toA.laws.length c = true := by
    intro c hc
    unfold Input.checkWF at hwf
    simp only [Bool.and_eq_true, List.all_eq_true] at hwf
    rw [← lawsBelow_eq_callsBelow]
    exact lawsBelow_of_fmlOK I le_rfl 0 c (hwf.1.2 c hc)
  rw [Organization.Atoms.admissible_iff, Organization.Atoms.admissible_iff]
  exact Reference.admissibleA_appendLaws_iff I.org.atoms I.toA M hcons W

#print axioms admissible_appendLaws_iff'
#print axioms Inquiry.admissible_appendLaws_iff

end ReuseBlind
