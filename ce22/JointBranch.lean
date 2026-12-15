import Cascade.Ask

/-!
# CE-22: small results that make the joint branch of `Cascade.ask` explicit

Each is a proposal, proved against release 1.0.1; none is in the release.
-/

namespace CE22
open Cascade Cascade.Answer

/-- (P1) The joint branch ignores the policy: every policy gives the same reply. -/
theorem askWith_joint_policy (p : AskPolicy) (a : JointAsk) :
    askWith p (.joint a) = ask (.joint a) := rfl

/-- (P2) The joint branch, written as the bare dispatcher. -/
theorem ask_joint_dispatch (a : JointAsk) :
    ask (.joint a) = .joint (dispatch validateJoint jointRoutes a) := rfl

/-- (P3) Pointwise form of `ask_joint_answers_iff`: `ask` answers with *this* `v` iff the needed
supplies are in place and `v` is adequate.  Uses soundness, the existential characterization and
functionality of `JointAdequate`. -/
theorem ask_joint_answers_with_iff (a : JointAsk) (v : Verdict) :
    (∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ JointAdequate a v := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨((ask_joint_answers_iff a).mp ⟨v, r, h⟩).1, ask_sound_joint h⟩
  · rintro ⟨hs, hv⟩
    obtain ⟨w, r, h⟩ := (ask_joint_answers_iff a).mpr ⟨hs, v, hv⟩
    have hw : JointAdequate a w := ask_sound_joint h
    rw [jointAdequate_functional a v w hv hw]
    exact ⟨r, h⟩

/-- (P4) The same for every policy (the existential theorem in the release is stated for the
default policy only). -/
theorem askWith_joint_answers_iff (p : AskPolicy) (a : JointAsk) :
    (∃ v r, askWith p (.joint a) = .joint (.answered v r)) ↔
      a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v :=
  ask_joint_answers_iff a

/-- (P5) The slot-free route `joint/progress` never changes which verdicts are answered: dispatching
through the completion-relative route alone answers exactly the same verdicts. -/
theorem jointRoutes_progress_redundant (a : JointAsk) (v : Verdict) :
    (∃ r, dispatch validateJoint jointRoutes a = .answered v r) ↔
      (∃ r, dispatch validateJoint [jointCompletionRelativeRoute] a = .answered v r) := by
  rw [(jointRoutes_reply a).1 v]
  constructor
  · intro h
    have hsup := a.J.slotAdequacy_supplied h (Or.inr (Or.inr ⟨v, rfl⟩))
    have hval : validateJoint a = none := by simp [validateJoint, hsup.wf, hsup.qok]
    unfold dispatch
    rw [hval]
    simp only [tryRoutes, jointCompletionRelativeRoute, ite_true]
    rw [show jointSlotsExec a = .answer v from (jointSlotsExec_answer_iff a v).mpr h]
    exact ⟨_, rfl⟩
  · rintro ⟨r, h⟩
    obtain ⟨rt, hm, -, -, he⟩ := dispatch_inherits h
    simp only [List.mem_singleton] at hm
    subst hm
    exact (jointSlotsExec_answer_iff a v).mp he

end CE22
