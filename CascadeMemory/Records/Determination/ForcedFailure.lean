import Mathlib
import CascadeMemory.Records.Determination.Reliability

open Cascade.Records.Determination.Reliability (mass)

/-!
# Forced failure without independence

On three binary parts A, B, C with Q = A ∨ (B ∧ C), the law "A uniform and independent of (B,C); B = C uniform" gives
P(Q with C forced to fail) = P(Q | C fails) = 1/2, although the parts are not independent (P(B ∧ C) = 1/2 ≠ 1/4 =
P(B) P(C)) (`forced_eq_conditional_without_independence`).
-/

namespace Cascade.Records.Determination.ForcedFailure

open Finset

/-- A uniform and independent of (B, C); B = C uniform. -/
def law (_a b c : Bool) : ℚ := if b = c then 1/4 else 0

def Q (a b c : Bool) : Bool := a || (b && c)

theorem forced_eq_conditional_without_independence :
    -- P(Q with C forced to fail)
    mass (fun a b _ => Q a b false) law = 1/2 ∧
    -- P(Q ∧ ¬C) / P(¬C)
    mass (fun a b c => Q a b c && !c) law / mass (fun _ _ c => !c) law = 1/2 ∧
    -- not independent
    mass (fun _ b c => b && c) law ≠ mass (fun _ b _ => b) law * mass (fun _ _ c => c) law := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mass, law, Q, Fintype.sum_bool] <;> norm_num

end Cascade.Records.Determination.ForcedFailure
