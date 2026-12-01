import Form.LeafClaimJoint
import Form.JointLimits

/-!
# Form.LeafClaimJointCases — a joint question asked as a leaf question

The claims about unnamed leaves take descriptions as holder names inside a joint question, and every
joint question keeps its verdict when so asked (`Form.LeafClaim.JLeafClaim.jpVerdict_ofJF`).  The
leaking-pipe question of the joint example is the instance kept here.
-/

namespace Form.LeafClaimJointCases
open Form Form.LeafClaim

namespace LeakingPipe
open Form.JointDemo Form.Joint

/-- **The leaking-pipe question is unchanged**: "does the leaking pipe reach the furnace?", asked as a
joint leaf question, is still determined no over the same joint family. -/
theorem conservative :
    JLeafClaim.jpVerdict (Jd .strict) ⟨ofJF qReach.pre, ofJF qReach.body⟩ = .determined .no := by
  rw [JLeafClaim.jpVerdict_ofJF]; exact reach_determined_no

end LeakingPipe

end Form.LeafClaimJointCases
