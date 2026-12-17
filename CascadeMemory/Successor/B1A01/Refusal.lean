import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied

/-!
# B1-A01 · Refusal guards against the semantics' own conventions

Book I §1.2: "Does the drain line leak?", asked of an input that declares no description "the
drain line", is *refused* as out of scope, not answered.  §3.4: a call of an unsupplied law is
read as false by the semantics, so such a question must be refused, "never answered as if the law
were false".

The classical semantics (`semanticAnswerA`) is total.  It gives these out-of-scope questions
definite verdicts, fixed by representation conventions: an undeclared description has candidate
list `[none]` (`InputA.candOf`), and an absent law reads `False` (`fsemA`, `.law`).  So:

* the undeclared "drain line" question is *determined inapplicable*, exactly the verdict of a
  declared description whose only candidate is *nothing*;
* the absent-law question is *determined no*.

The procedure (`Supplied.run`) refuses both (`checkQ`), and answers the declared twin.  Refusal
is therefore the only thing that separates "declared, and known to denote nothing" from "never
declared".  The end-to-end theorem `Supplied.run_eq_semanticAnswerA` holds because it is
conditioned on `checkQ`.
-/

namespace B1A01.Refusal
open Cascade Cascade.Reference
open Cascade.Examples.Supplied (Ione)

/-- `Ione` (adopted, `Cascade.Examples.Supplied`: one declared description (0), candidates
`[bearer 0]`), plus a *declared* description 1 whose only candidate is *nothing*. -/
def I1 : InputA := ⟨2, [[some 0], [none]], [], [], [], []⟩

/-- "Does description 1 have attribute 0?", presupposing that it denotes. -/
def qDrain : Question := ⟨.denotes (.d 1), .attrIs 0 (.d 1) true⟩

/-- "Does law 0 hold?" (no presupposition). -/
def qLaw : Question := ⟨.tt, .law 0 []⟩

/-- A world in which description 0 denotes bearer 0 and nothing else denotes. -/
def W0 : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩

theorem adm_Ione (A : Atoms) : AdmissibleA A Ione W0 := by
  refine ⟨fun d => ?_, fun d b hd _ => rfl, by simp [Ione], by simp [Ione]⟩
  rcases d with _ | d
  · simp [W0, Ione, InputA.candOf]
  · simp [W0, Ione, InputA.candOf]

theorem adm_I1 (A : Atoms) : AdmissibleA A I1 W0 := by
  refine ⟨fun d => ?_, fun d b hd _ => rfl, by simp [I1], by simp [I1]⟩
  rcases d with _ | _ | d
  · simp [W0, I1, InputA.candOf]
  · simp [W0, I1, InputA.candOf]
  · simp [W0, I1, InputA.candOf]

/-- In both inputs, description 1 denotes nothing in every admissible interpretation. -/
theorem ref1_none {A : Atoms} {I : InputA} (hc : I.candOf 1 = [none]) {W : World}
    (h : AdmissibleA A I W) : W.ref 1 = none := by
  have := h.dom 1; rw [hc] at this; simpa using this

theorem answer_qDrain {A : Atoms} {I : InputA} (hc : I.candOf 1 = [none]) {W : World}
    (h : AdmissibleA A I W) : answerOfA A I qDrain W = .inapplicable := by
  have h1 := ref1_none hc h
  simp [answerOfA, qDrain, fsemA, Tm.eval, h1]

theorem poss_qDrain {A : Atoms} {I : InputA} (hc : I.candOf 1 = [none]) (hW : AdmissibleA A I W0)
    (a : Ans) : PossibleAnsA A I qDrain a ↔ a = .inapplicable := by
  constructor
  · rintro ⟨W, hW', rfl⟩; exact answer_qDrain hc hW'
  · rintro rfl; exact ⟨W0, hW, answer_qDrain hc hW⟩

/-- **Semantics, undeclared description**: determined *inapplicable*. -/
theorem semantic_undeclared (A : Atoms) :
    semanticAnswerA A Ione qDrain = .determined .inapplicable := by
  have hc : Ione.candOf 1 = [none] := by simp [Ione, InputA.candOf]
  rw [Examples.Supplied.verdict_of ⟨false, false, true⟩ (fun a => by
    rw [poss_qDrain hc (adm_Ione A)]; cases a <;> decide)]
  rfl

/-- **Semantics, declared description that can only denote nothing**: the same verdict. -/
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
  · rintro rfl; exact ⟨W0, adm_Ione A, answer_qLaw A W0⟩

/-- **Semantics, absent law**: determined *no* — exactly "answered as if the law were false". -/
theorem semantic_absent_law (A : Atoms) :
    semanticAnswerA A Ione qLaw = .determined .no := by
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    rw [poss_qLaw A]; cases a <;> decide)]
  rfl

/-- A concrete decider (no wholes, every structural test false). -/
def D0 : Decider := ⟨0, fun _ _ => false⟩

/-- **Procedure, undeclared description**: refused as out of scope. -/
theorem run_undeclared :
    ∃ s, Supplied.run Ione D0 (.polar qDrain) none = .unsupported (.outOfScope s) :=
  Supplied.run_outOfScope_reason _ _ _ _ (by decide) (by decide)

/-- **Procedure, absent law**: refused as out of scope. -/
theorem run_absent_law :
    ∃ s, Supplied.run Ione D0 (.polar qLaw) none = .unsupported (.outOfScope s) :=
  Supplied.run_outOfScope_reason _ _ _ _ (by decide) (by decide)

/-- **Procedure, declared twin**: answered, with the semantic verdict. -/
theorem run_declared_nothing :
    Supplied.run I1 D0 (.polar qDrain) none = .verdict (.determined .inapplicable) := by
  rw [Supplied.run_eq_semanticAnswerA I1 D0 (Decider.decides_toAtoms D0) qDrain (by decide)
    (by decide), semantic_declared_nothing]

/-- **The summary.**  The semantics gives the undeclared question and its declared twin the same
verdict; only the procedure tells them apart, by refusing one and answering the other. -/
theorem refusal_separates_what_semantics_merges :
    (∀ A, semanticAnswerA A Ione qDrain = semanticAnswerA A I1 qDrain) ∧
    (∃ s, Supplied.run Ione D0 (.polar qDrain) none = .unsupported (.outOfScope s)) ∧
    Supplied.run I1 D0 (.polar qDrain) none = .verdict (.determined .inapplicable) :=
  ⟨fun A => by rw [semantic_undeclared, semantic_declared_nothing], run_undeclared,
    run_declared_nothing⟩

end B1A01.Refusal
