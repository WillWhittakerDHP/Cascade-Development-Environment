import Cascade.Pipeline

/-! CE-22 experimenter-1: the shared tail of the reference and closure soundness proofs. -/

namespace CE22X1
open Cascade

/-- The step both `Reference.runPolar_ordering` and `Inquiry.closureCore_sound` re-prove inline:
a possible-answer table exact for `PossibleAns` gives the semantic answer. -/
theorem ofPoss_eq_semanticAnswer {I : Input} {q : Question} {p : Poss}
    (h : ∀ a, p.has a = true ↔ PossibleAns I q a) : Verdict.ofPoss p = semanticAnswer I q := by
  rw [semanticAnswer]
  congr 1
  have key : ∀ a, p.has a = (possSem I q).has a := by
    intro a; rw [Bool.eq_iff_iff, h a, possSem_has]
  have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
  simp only [Poss.has] at k1 k2 k3
  cases p; cases h'' : possSem I q
  simp_all

/-- `runPolar_ordering` re-derived through the factored lemma: only acyclicity of the
organisation is assumed of the input (no `checkWF` beyond it, no `checkQ`). -/
theorem runPolar_ordering' (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (vs : List GV) (hvs : ∀ u ∈ I.allVars2 q, u ∈ vs) {pos lastPos : GV → Nat}
    (hp : (I.problemWith2 q vs).PosOK pos lastPos) {budget F S ops mx}
    (h : (I.problemWith2 q vs).run pos lastPos budget = .done F S ops mx) :
    Verdict.ofPoss (Reference.possOf F S) = semanticAnswer I q :=
  ofPoss_eq_semanticAnswer fun a => by
    rw [Reference.possOf_has hp h rfl (hvs _ (by simp [Input.allVars2])) a]
    exact I.ground2_iff_semantic q vs hvs hc a

end CE22X1
