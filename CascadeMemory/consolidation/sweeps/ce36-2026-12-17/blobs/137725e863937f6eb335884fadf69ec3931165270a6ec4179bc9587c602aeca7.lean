import Inquiry.Revision
import Organization.Atoms
/-! `answerOf_appendLaws` through `Reference.answerOfA_appendLaws` and the bridge
`Organization.Atoms.answerOf_eq`. Statement restated exactly. (The bridge lemma
`lawsBelow_eq_callsBelow` is repeated from K2_Revision.lean so the file stands alone.) -/
open Cascade Inquiry

namespace ReuseBlindB

theorem lawsBelow_eq_callsBelow (n : Nat) : ∀ φ, lawsBelow n φ = Reference.callsBelow n φ
  | .not p => by rw [lawsBelow, Reference.callsBelow, lawsBelow_eq_callsBelow n p]
  | .and p q | .or p q | .allQ p q | .someQ p q => by
      rw [lawsBelow, Reference.callsBelow, lawsBelow_eq_callsBelow n p, lawsBelow_eq_callsBelow n q]
  | .law i _ => by rw [lawsBelow, Reference.callsBelow]
  | .tt | .ff | .denotes _ | .exists_ _ | .refIs _ _ | .coref _ _ | .attrIs _ _ _
  | .constituent _ _ | .member _ _ | .inComponent _ _ _ | .reaches _ _ _ => rfl

theorem answerOf_appendLaws' (I : Input) (M : List Law) (q : Question) (W : World)
    (hp : lawsBelow I.laws.length q.presup = true) (hb : lawsBelow I.laws.length q.body = true) :
    answerOf (appendLaws I M) q W = answerOf I q W := by
  rw [Organization.Atoms.answerOf_eq, Organization.Atoms.answerOf_eq]
  rw [lawsBelow_eq_callsBelow] at hp hb
  exact Reference.answerOfA_appendLaws I.org.atoms I.toA M q W hp hb

#print axioms answerOf_appendLaws'
#print axioms Inquiry.answerOf_appendLaws

end ReuseBlindB
