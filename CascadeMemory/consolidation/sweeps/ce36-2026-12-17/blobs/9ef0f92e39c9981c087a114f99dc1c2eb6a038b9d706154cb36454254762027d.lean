import Cascade.Answer.Joint

/-! CE-22 experimenter-1: the joint warrant without `Cascade.Ask` (31 own modules). -/

namespace CE22X1
open Cascade Cascade.Answer

/-- Soundness of the joint setting's own entry, importing only `Cascade.Answer.Joint`. -/
theorem jointIn_sound {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : askIn Setting.joint a = .answered v r) : JointAdequate a v :=
  Setting.askWith_sound h

/-- Exactness of the joint setting's own entry, importing only `Cascade.Answer.Joint`. -/
theorem jointIn_answers_iff (a : JointAsk) :
    (∃ v r, askIn Setting.joint a = .answered v r) ↔
      a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v :=
  jointRoutes_answers_iff a

/-- What an answer certifies beyond the verdict: the supplied meaning is within its contracts
where it matters (checked by the route, not assumed), and the verdict is completion-relative
adequate. -/
theorem jointIn_suppliedRelative {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : askIn Setting.joint a = .answered v r) :
    a.J.SuppliedRelative a.q ∧ a.J.CRAdequate a.q v :=
  (jointIn_sound h).2

end CE22X1
