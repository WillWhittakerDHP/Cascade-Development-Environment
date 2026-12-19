import Cascade.Ask

namespace CE22
open Cascade Cascade.Answer

theorem askWith_joint_policy (p : AskPolicy) (a : JointAsk) :
    askWith p (.joint a) = ask (.joint a) := rfl

theorem ask_joint_dispatch (a : JointAsk) :
    ask (.joint a) = .joint (dispatch validateJoint jointRoutes a) := rfl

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

theorem askWith_joint_answers_iff (p : AskPolicy) (a : JointAsk) :
    (∃ v r, askWith p (.joint a) = .joint (.answered v r)) ↔
      a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v :=
  ask_joint_answers_iff a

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
