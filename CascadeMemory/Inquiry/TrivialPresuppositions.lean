import Inquiry.Inspect

/-!
# Reference questions that do not presuppose denotation

`Inquiry.whichQ`, `Inquiry.exactQ` and `Inquiry.probeQ` have the presupposition `tt`, so none of them ever answers
inapplicable.  Where a description has no referent, a probe of an attribute of it answers no and a probe of the negation
answers yes; both are inapplicable once the question presupposes that the description denotes
(`answerOf_attrIs_of_ref_none`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry

theorem answerOf_attrIs_of_ref_none (I : Input) {W : World} {x : ℕ} (h : W.ref x = none) (a : ℕ) (v : Bool) :
    answerOf I (_root_.Inquiry.probeQ (.attrIs a (.d x) v)) W = .no ∧
      answerOf I (_root_.Inquiry.probeQ (.not (.attrIs a (.d x) v))) W = .yes ∧
      answerOf I ⟨.denotes (.d x), .attrIs a (.d x) v⟩ W = .inapplicable ∧
      answerOf I ⟨.denotes (.d x), .not (.attrIs a (.d x) v)⟩ W = .inapplicable := by
  simp [answerOf, _root_.Inquiry.probeQ, fsem, Tm.eval, h]

end Cascade.Inquiry
