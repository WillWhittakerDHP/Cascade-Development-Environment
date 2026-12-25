import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied
import CascadeMemory.Reference.Tokens.Identification

/-!
# Semantic verdicts and refusals on out-of-scope questions

`semanticAnswerA` is total, so it also gives verdicts on questions that are out of scope.  An undeclared description has
the candidate list `[none]` (`InputA.candOf`), and an absent law reads `False` (`fsemA`, `.law`).  So a question that
presupposes that an undeclared description denotes is determined *inapplicable*, exactly as for a declared description
whose only candidate is *nothing* (`semantic_undeclared`, `semantic_declared_nothing`); and the question whether an
unsupplied law holds is determined *no* (`semantic_absent_law`).

The procedure (`Supplied.run`) refuses both (`run_undeclared`, `run_absent_law`) and answers the question about the
declared description (`run_declared_nothing`).  So the semantics gives the undeclared description and its declared
counterpart one verdict, and the procedure separates them (`refusal_separates_what_semantics_merges`).
-/

namespace Cascade.Reference.Refusal
open Cascade Cascade.Reference
open Cascade.Examples.Supplied (Ione)
open Cascade.Reference.Tokens (Wat adm_Wat)

/-- `Ione` (one declared description 0, with candidate bearer 0) and a declared description 1 whose only candidate is
*nothing*. -/
def I1 : InputA := ⟨2, [[some 0], [none]], [], [], [], []⟩

/-- "Does description 1 have attribute 0?", presupposing that it denotes. -/
def qDrain : Question := ⟨.denotes (.d 1), .attrIs 0 (.d 1) true⟩

/-- "Does law 0 hold?" (no presupposition). -/
def qLaw : Question := ⟨.tt, .law 0 []⟩

/-! The interpretation used throughout is `Tokens.Wat 0`: description 0 denotes bearer 0 and nothing else denotes.  It
is admissible for `Ione`, which is `Tokens.Iat 0`, by `Tokens.adm_Wat A 0`. -/

theorem adm_I1 (A : Atoms) : AdmissibleA A I1 (Wat 0) := by
  refine ⟨fun d => ?_, fun d b hd _ => rfl, by simp [I1], by simp [I1]⟩
  rcases d with _ | _ | d
  · simp [Wat, I1, InputA.candOf]
  · simp [Wat, I1, InputA.candOf]
  · simp [Wat, I1, InputA.candOf]

theorem ref1_none {A : Atoms} {I : InputA} (hc : I.candOf 1 = [none]) {W : World}
    (h : AdmissibleA A I W) : W.ref 1 = none := by
  have := h.dom 1; rw [hc] at this; simpa using this

theorem answer_qDrain {A : Atoms} {I : InputA} (hc : I.candOf 1 = [none]) {W : World}
    (h : AdmissibleA A I W) : answerOfA A I qDrain W = .inapplicable := by
  have h1 := ref1_none hc h
  simp [answerOfA, qDrain, fsemA, Tm.eval, h1]

theorem poss_qDrain {A : Atoms} {I : InputA} (hc : I.candOf 1 = [none]) (hW : AdmissibleA A I (Wat 0))
    (a : Ans) : PossibleAnsA A I qDrain a ↔ a = .inapplicable := by
  constructor
  · rintro ⟨W, hW', rfl⟩; exact answer_qDrain hc hW'
  · rintro rfl; exact ⟨Wat 0, hW, answer_qDrain hc hW⟩

theorem semantic_undeclared (A : Atoms) :
    semanticAnswerA A Ione qDrain = .determined .inapplicable := by
  have hc : Ione.candOf 1 = [none] := by simp [Ione, InputA.candOf]
  rw [Examples.Supplied.verdict_of ⟨false, false, true⟩ (fun a => by
    rw [poss_qDrain hc (adm_Wat A 0)]; cases a <;> decide)]
  rfl

theorem semantic_declared_nothing (A : Atoms) :
    semanticAnswerA A I1 qDrain = .determined .inapplicable := by
  have hc : I1.candOf 1 = [none] := by simp [I1, InputA.candOf]
  rw [Examples.Supplied.verdict_of ⟨false, false, true⟩ (fun a => by
    rw [poss_qDrain hc (adm_I1 A)]; cases a <;> decide)]
  rfl

theorem answer_qLaw (A : Atoms) (W : World) : answerOfA A Ione qLaw W = .no := by
  simp [answerOfA, qLaw, fsemA, Ione]

theorem poss_qLaw (A : Atoms) (a : Ans) : PossibleAnsA A Ione qLaw a ↔ a = .no := by
  constructor
  · rintro ⟨W, _, rfl⟩; exact answer_qLaw A W
  · rintro rfl; exact ⟨Wat 0, adm_Wat A 0, answer_qLaw A (Wat 0)⟩

theorem semantic_absent_law (A : Atoms) :
    semanticAnswerA A Ione qLaw = .determined .no := by
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    rw [poss_qLaw A]; cases a <;> decide)]
  rfl

/-- A concrete decider (no wholes, every structural test false). -/
def D0 : Decider := ⟨0, fun _ _ => false⟩

theorem run_undeclared :
    ∃ s, Supplied.run Ione D0 (.polar qDrain) none = .unsupported (.outOfScope s) :=
  Supplied.run_outOfScope_reason _ _ _ _ (by decide) (by decide)

theorem run_absent_law :
    ∃ s, Supplied.run Ione D0 (.polar qLaw) none = .unsupported (.outOfScope s) :=
  Supplied.run_outOfScope_reason _ _ _ _ (by decide) (by decide)

theorem run_declared_nothing :
    Supplied.run I1 D0 (.polar qDrain) none = .verdict (.determined .inapplicable) := by
  rw [Supplied.run_eq_semanticAnswerA I1 D0 (Decider.decides_toAtoms D0) qDrain (by decide)
    (by decide), semantic_declared_nothing]

theorem refusal_separates_what_semantics_merges :
    (∀ A, semanticAnswerA A Ione qDrain = semanticAnswerA A I1 qDrain) ∧
    (∃ s, Supplied.run Ione D0 (.polar qDrain) none = .unsupported (.outOfScope s)) ∧
    Supplied.run I1 D0 (.polar qDrain) none = .verdict (.determined .inapplicable) :=
  ⟨fun A => by rw [semantic_undeclared, semantic_declared_nothing], run_undeclared,
    run_declared_nothing⟩

end Cascade.Reference.Refusal
