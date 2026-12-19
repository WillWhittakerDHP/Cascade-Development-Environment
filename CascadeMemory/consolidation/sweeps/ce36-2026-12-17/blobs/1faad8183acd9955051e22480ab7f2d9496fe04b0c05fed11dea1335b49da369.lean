import Inquiry.Evidence
import Cascade.Correspondence.Incomplete
/-! `semanticAnswer_congr` through `Correspondence.Incomplete.semanticAnswer_eq_ofField`: the
semantic answer is a function of the answer field, so equal families and equal answer maps give
equal answers. Statement restated exactly. -/
open Cascade Inquiry Cascade.Correspondence.Incomplete

namespace ReuseBlind

theorem semanticAnswer_congr' {I I' : Input} {q : Question} (hA : ∀ W, Admissible I' W ↔ Admissible I W)
    (hq : ∀ W, answerOf I' q W = answerOf I q W) : semanticAnswer I' q = semanticAnswer I q := by
  rw [semanticAnswer_eq_ofField, semanticAnswer_eq_ofField]
  have hr : rep I' = rep I := Set.ext hA
  rw [hr, show answerOf I' q = answerOf I q from funext hq]

#print axioms semanticAnswer_congr'
#print axioms Inquiry.semanticAnswer_congr

end ReuseBlind
