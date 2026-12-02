import Form.JointLimits
import Form.TypedChecks

/-!
# Form.JointMembership — membership criteria that hold without membership

A joint input over a typed presentation: the necessary criteria of a type can hold of a bearer that the
interpreted membership does not admit (`Form.JointDemo.criteria_hold_without_membership`).  Necessary criteria are
not sufficient.
-/

set_option maxRecDepth 100000

namespace Form.JointDemo
open Form Form.Pres Form.Joint Form.Joint.JInput


def JT (pol : Cascade.Policy) (holds : Bool) (P : Pres := TypedChecks.P) : JInput :=
  { pres := P, nDesc := 1, cands := [[some 1]], interp := TypedChecks.I, typing := [(1, "T", [])],
    reports := [⟨0, .cls 0 "T" holds⟩], policy := [(0, pol)] }

def Po : Pres := TypedChecks.P.observePresent (1, 2)

/-- **The criteria hold without membership**: some admissible situation satisfies the type's necessary
criteria for the referent while the referent is not a member. -/
theorem criteria_hold_without_membership :
    ∃ s, (JT .record false Po).JAdm s ∧
      (JT .record false Po).jholds s ((JT .record false Po).criteriaWithoutMembership 0 "T") :=
  (JT .record false Po).exists_true_sound (by decide)

end Form.JointDemo
