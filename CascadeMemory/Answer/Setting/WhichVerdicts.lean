import CascadeMemory.Answer.Setting.WhichScope
import Organization.Atoms

/-!
# A which answer is a list of verdicts at one supplier

When the constraints of the input call only laws that it has, the correct answer to a `which` question lists, for each
declared description, the verdict of a yes-or-no question at the organization's supplier (`whichCorrect_iff_supplier`).
The qualification and the body, added as a law, ask about one description (`WhichScope.semanticAnswer_whichQ`).
-/

set_option autoImplicit false

namespace Cascade.Answer

open _root_.Inquiry

theorem whichCorrect_iff_supplier {a : WhichAsk}
    (hc : ∀ c ∈ a.I.constraints, lawsBelow a.I.laws.length c = true) (st : WhichStatus) :
    WhichCorrect a st ↔ st = (List.range a.I.nDesc).map fun x =>
      (x, Reference.semanticAnswerA a.I.org.atoms (withWhich a.I a.qual a.body).toA (whichQ a.I x)) :=
  Eq.congr_right (List.map_congr_left fun x hx => congrArg (Prod.mk x)
    ((WhichScope.semanticAnswer_whichQ hc a.qual a.body (List.mem_range.1 hx)).symm.trans
      (Organization.Atoms.semanticAnswer_eq _ _)))

end Cascade.Answer
