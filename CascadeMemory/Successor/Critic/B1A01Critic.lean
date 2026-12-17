import Cascade.Reference.Evaluator
import Cascade.Examples.Supplied
import Cascade.Relations
import B1A01.Refusal
import B1A01.Tokens

open B1A01.Refusal (I1)
open B1A01.Tokens (Iat)


/-!
# critic-1 · B1-A01 adverse witnesses

* `C1b`: when `ifDenotes` and `strict` differ, questions about *another* description, and about a
  bearer named by token, gain the answer `no` under `ifDenotes`.
* `C3`: an undeclared description and a declared twin whose only candidate is *nothing* are told
  apart by the semantics itself (and answered by the procedure), through quantification over
  declared descriptions; and the semantics reads an unbound variable as description 0, which the
  procedure refuses.
* `C4`: the token-renaming countermodel's inputs and question are well formed and in scope.
-/

namespace Critic.B1A01
open Cascade Cascade.Reference

/-! ## C1b -/

/-- d0 : candidates [bearer 0, nothing]; d1 : candidates [bearer 0]; one report by source 0 on d0. -/
def K (p : Policy) : InputA := ⟨2, [[some 0, none], [some 0]], [⟨0, 0, 0, true⟩], [(0, p)], [], []⟩
/-- d0 alone. -/
def K1 (p : Policy) : InputA := ⟨1, [[some 0, none]], [⟨0, 0, 0, true⟩], [(0, p)], [], []⟩

/-- About description 1, which no report mentions. -/
def qAttr1 : Question := ⟨.tt, .attrIs 0 (.d 1) true⟩
/-- About bearer token 0. -/
def qEx0 : Question := ⟨.tt, .exists_ 0⟩

def Wn : World := ⟨fun d => if d = 1 then some 0 else none, fun _ => true, fun _ _ => false⟩
def Wm : World := ⟨fun _ => none, fun _ => false, fun _ _ => false⟩

theorem C1b_other_description (A : Atoms) :
    PossibleAnsA A (K .ifDenotes) qAttr1 .no ∧ ¬ PossibleAnsA A (K .strict) qAttr1 .no := by
  constructor
  · refine ⟨Wn, ⟨fun d => ?_, fun d b _ _ => rfl, by simp [K], fun r hr => ?_⟩, ?_⟩
    · rcases d with _ | _ | d <;> simp [Wn, K, InputA.candOf]
    · simp [K] at hr; subst hr; simp [K, InputA.policyOf, reportHolds, Wn]
    · simp [answerOfA, qAttr1, fsemA, Tm.eval, Wn]
  · rintro ⟨W, hW, hA⟩
    have hr := hW.rep ⟨0, 0, 0, true⟩ (by simp [K])
    simp [K, InputA.policyOf, reportHolds] at hr
    obtain ⟨b, hb, hv⟩ := hr
    have hd0 := hW.dom 0
    simp [K, InputA.candOf, hb] at hd0
    subst hd0
    have hd := hW.dom 1
    simp [K, InputA.candOf] at hd
    simp [answerOfA, qAttr1, fsemA, Tm.eval, hd, hv] at hA

theorem C1b_bearer_token (A : Atoms) :
    PossibleAnsA A (K1 .ifDenotes) qEx0 .no ∧ ¬ PossibleAnsA A (K1 .strict) qEx0 .no := by
  constructor
  · refine ⟨Wm, ⟨fun d => ?_, fun d b _ h => by simp [Wm] at h, by simp [K1], fun r hr => ?_⟩, ?_⟩
    · rcases d with _ | d <;> simp [Wm, K1, InputA.candOf]
    · simp [K1] at hr; subst hr; simp [K1, InputA.policyOf, reportHolds, Wm]
    · simp [answerOfA, qEx0, fsemA, Wm]
  · rintro ⟨W, hW, hA⟩
    have hr := hW.rep ⟨0, 0, 0, true⟩ (by simp [K1])
    simp [K1, InputA.policyOf, reportHolds] at hr
    obtain ⟨b, hb, _⟩ := hr
    have hd0 := hW.dom 0
    simp [K1, InputA.candOf, hb] at hd0
    subst hd0
    have he := hW.exist 0 0 (by simp [K1]) hb
    simp [answerOfA, qEx0, fsemA, he] at hA

/-! ## C3 -/

def I0 : InputA := ⟨1, [[some 0]], [], [], [], []⟩
def D0 : Decider := ⟨0, fun _ _ => false⟩
def W0 : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => false⟩

/-- "Does some declared description fail to denote?" — mentions no description literal. -/
def qAll : Question := ⟨.tt, .someQ .tt (.not (.denotes (.v 0)))⟩

theorem adm0 (A : Atoms) : AdmissibleA A I0 W0 := by
  refine ⟨fun d => ?_, fun d b _ _ => rfl, by simp [I0], by simp [I0]⟩
  rcases d with _ | d <;> simp [W0, I0, InputA.candOf]

theorem adm1 (A : Atoms) : AdmissibleA A I1 W0 := by
  refine ⟨fun d => ?_, fun d b _ _ => rfl, by simp [I1], by simp [I1]⟩
  rcases d with _ | _ | d <;> simp [W0, I1, InputA.candOf]

theorem ans0 {A : Atoms} {W : World} (h : AdmissibleA A I0 W) : answerOfA A I0 qAll W = .no := by
  have h0 : W.ref 0 = some 0 := by have := h.dom 0; simpa [I0, InputA.candOf] using this
  have : ¬ ∃ x < 1, W.ref x = none := by
    rintro ⟨x, hx, hn⟩
    have : x = 0 := by omega
    subst this; simp [h0] at hn
  simp [answerOfA, qAll, fsemA, Tm.eval, I0] at this ⊢
  exact this

theorem ans1 {A : Atoms} {W : World} (h : AdmissibleA A I1 W) : answerOfA A I1 qAll W = .yes := by
  have h1 : W.ref 1 = none := by have := h.dom 1; simpa [I1, InputA.candOf] using this
  have : ∃ x < 2, W.ref x = none := ⟨1, by decide, h1⟩
  simp [answerOfA, qAll, fsemA, Tm.eval, I1] at this ⊢
  exact this

theorem sem0 (A : Atoms) : semanticAnswerA A I0 qAll = .determined .no := by
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    constructor
    · intro ha; cases a <;> simp [Poss.has] at ha; exact ⟨W0, adm0 A, ans0 (adm0 A)⟩
    · rintro ⟨W, hW, rfl⟩; rw [ans0 hW]; rfl)]
  rfl

theorem sem1 (A : Atoms) : semanticAnswerA A I1 qAll = .determined .yes := by
  rw [Examples.Supplied.verdict_of ⟨true, false, false⟩ (fun a => by
    constructor
    · intro ha; cases a <;> simp [Poss.has] at ha; exact ⟨W0, adm1 A, ans1 (adm1 A)⟩
    · rintro ⟨W, hW, rfl⟩; rw [ans1 hW]; rfl)]
  rfl

/-- **The semantics, and the procedure without refusing, distinguish "never declared" from
"declared, candidates [nothing]"**: the twin changes `nDesc`, hence every quantifier's range. -/
theorem undeclared_vs_declared_nothing_distinguished :
    (∀ A, semanticAnswerA A I0 qAll = .determined .no) ∧
    (∀ A, semanticAnswerA A I1 qAll = .determined .yes) ∧
    Supplied.run I0 D0 (.polar qAll) none = .verdict (.determined .no) ∧
    Supplied.run I1 D0 (.polar qAll) none = .verdict (.determined .yes) := by
  refine ⟨sem0, sem1, ?_, ?_⟩
  · rw [Supplied.run_eq_semanticAnswerA I0 D0 (Decider.decides_toAtoms D0) qAll (by decide)
      (by decide), sem0]
  · rw [Supplied.run_eq_semanticAnswerA I1 D0 (Decider.decides_toAtoms D0) qAll (by decide)
      (by decide), sem1]

/-- A free variable; the literal it defaults to is the adopted `Cascade.qDen`
(`⟨.tt, .denotes (.d 0)⟩`). -/
def qV : Question := ⟨.tt, .denotes (.v 0)⟩

/-- **Third convention**: for every input and supplier, the semantics reads an unbound variable
as description 0 — the same verdict as the literal question. -/
theorem semantic_unbound_var (A : Atoms) (I : InputA) :
    semanticAnswerA A I qV = semanticAnswerA A I qDen := by
  have e : answerOfA A I qV = answerOfA A I qDen := funext fun W => by
    simp [answerOfA, qV, qDen, fsemA, Tm.eval]
  unfold semanticAnswerA possSemA PossibleAnsA
  rw [e]

theorem run_unbound_var_refused :
    ∃ s, Supplied.run I0 D0 (.polar qV) none = .unsupported (.outOfScope s) :=
  Supplied.run_outOfScope_reason _ _ _ _ (by decide) (by decide)

theorem run_literal_answered :
    ∃ v, Supplied.run I0 D0 (.polar qDen) none = .verdict v :=
  Supplied.run_complete _ _ _ (by decide) (by decide)

/-! ## C4 -/

def qC : Question := ⟨.tt, .constituent 0 (.d 0)⟩

/-- Both renamed inputs are well formed and the question is in scope (one declared whole). -/
theorem renaming_inputs_in_scope :
    Supplied.checkWF (Iat 0) 1 = true ∧ Supplied.checkWF (Iat 1) 1 = true ∧
    Supplied.checkQ (Iat 0) 1 qC = true ∧ Supplied.checkQ (Iat 1) 1 qC = true := by
  decide

end Critic.B1A01
