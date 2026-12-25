import Cascade.Answer.Joint
import Form.JointPotentialDemo

/-!
# Adequate joint answers

A verdict is an adequate joint answer exactly when the supplied meanings lie within their contracts wherever they
matter and it is the verdict of every completion-relative reading; that it is the joint verdict then follows
(`jointAdequate_iff`).  The first of these conditions cannot be dropped: when a contract that matters
cannot be met, no reading is relative and every verdict passes the second (`crAdequate_vacuous`).

Two equivalent, equally well-formed constraint lists have the same adequate answer but can be answered by different
routes (`equivalent_lists_other_route`).
-/

set_option autoImplicit false

namespace Cascade.Answer.JointAdequacy
open _root_.Form.Joint _root_.Form.JointSlotsDemo _root_.Form.JointPotentialDemo

theorem jointAdequate_iff (a : JointAsk) (v : Verdict) :
    JointAdequate a v ↔ a.J.SuppliedRelative a.q ∧ a.J.CRAdequate a.q v :=
  ⟨And.right, fun h => ⟨(a.J.jVerdict_of_adequate h.1 h.2).symm, h⟩⟩

theorem crAdequate_vacuous : ∃ a : JointAsk, validateJoint a = none ∧ ¬ a.J.SuppliedRelative a.q ∧
    ∀ v, a.J.CRAdequate a.q v := by
  let J : JInput := { Jself .tt with contracts := [⟨"S", .tt, .ff⟩] }
  have hp : ("S", [0]) ∈ J.unfaithfulInsts qAttr := by decide
  obtain ⟨s, hs, he, -⟩ := (J.mem_unfaithfulInsts (by decide) qAttr _).1 hp
  have hno : ∀ M, ¬ (J.crSpace qAttr).Relative M := fun M hM =>
    have h := hM s hs _ he .tt .ff rfl
    h.2 (h.1 trivial)
  exact ⟨⟨J, qAttr⟩, by decide, hno _, fun v M hM => (hno M hM).elim⟩

theorem equivalent_lists_other_route :
    (Jpack [A]).ConsEquiv [A, .or S (.not S)] ∧
    (Jpack [A, .or S (.not S)]).wf = (Jpack [A]).wf ∧
    dispatch validateJoint jointRoutes ⟨Jpack [A], qAttr⟩ = .answered (.determined .yes) .progress ∧
    dispatch validateJoint jointRoutes ⟨Jpack [A, .or S (.not S)], qAttr⟩ =
      .answered (.determined .yes) .completionRelative :=
  ⟨fun s _ σ => by simp [Jpack, S, JInput.jholdsS, em], by decide, by decide, by decide⟩

end Cascade.Answer.JointAdequacy
