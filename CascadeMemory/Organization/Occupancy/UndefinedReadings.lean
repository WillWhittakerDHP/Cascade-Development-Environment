import Cascade.Verdict
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.SplitIfs

/-!
# When a replacement leaves a report without a subject

A condition reported of a role at `s` can be asked at `t` of the occupant at `s`, of the occupant at `t`, or of the
occupant at `s` provided it is still in the role at `t`.  The first two are inapplicable exactly when the role is vacant
at `s`, respectively at `t`.  The third is inapplicable exactly when no occupant of the role at `s` occupies it at `t`:
always after another occupant has taken the role, whatever the conditions are, while the first two then answer yes or
no.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy

variable {T K : Type*}

open Classical in
/-- Whether `c` holds of the subject: without a subject the answer is inapplicable, not no. -/
noncomputable def predication (c : K → Prop) : Option K → Ans
  | none => .inapplicable
  | some k => if c k then .yes else .no

open Classical in
/-- The occupant at `s`, provided it occupies the role at `t`.  `occ` is `none` while the role is vacant. -/
noncomputable def retained (occ : T → Option K) (s t : T) : Option K := if occ s = occ t then occ s else none

theorem predication_inapplicable_iff (c : K → Prop) (o : Option K) :
    predication c o = .inapplicable ↔ o = none := by
  cases o <;> simp [predication]; split_ifs <;> simp

theorem predication_retained_inapplicable_iff (c : K → Prop) (occ : T → Option K) (s t : T) :
    predication c (retained occ s t) = .inapplicable ↔ ∀ k, occ s = some k → occ t ≠ some k := by
  rw [predication_inapplicable_iff, retained]
  cases occ s <;> simp [eq_comm]

end Cascade.Organization.Occupancy
