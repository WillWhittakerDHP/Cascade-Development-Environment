import Cascade.Public

/-! A client of the public entry: asking a question, and the contracts of the replies. -/

open Cascade Cascade.Answer

/-- One description of one candidate bearer, its attribute 0 asserted by a constraint. -/
def demoInput : Input :=
  { nDesc := 1, cands := [[some 0]], org := ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0]⟩,
    reports := [], policy := [], constraints := [.attrIs 0 (.d 0) true], laws := [] }

def demoQuestion : Question := ⟨.denotes (.d 0), .attrIs 0 (.d 0) true⟩

#eval match ask (.polar ⟨demoInput, demoQuestion⟩) with
  | .polar (.answered v r) => s!"{reprStr v} by {r.label}"
  | _ => "refused"

#check @Cascade.ask_sound_polar
#check @Cascade.ask_sound_joint
#check @Cascade.ask_joint_answers_iff
#check @Cascade.ask_joint_repackage
#check @Form.Joint.JInput.slotAdequacy_repackage
-- worked cases are not imported:
#check_failure Form.JointPotentialDemo.supply_needed_not_written

-- the generic entry asks any setting value; its soundness holds for every setting
#eval match askIn Setting.polar ⟨demoInput, demoQuestion⟩ with
  | .answered v r => s!"{reprStr v} by {r.label}"
  | .refused _ => "refused"

#check @Cascade.askIn_sound
#check @Cascade.Answer.Setting.Account.supported_reply
