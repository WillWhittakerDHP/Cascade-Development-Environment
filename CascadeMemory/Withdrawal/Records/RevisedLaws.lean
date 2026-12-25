import CascadeMemory.Inquiry.DisturbingTests.DatedGrounds
import CascadeMemory.Withdrawal.Records.Revision

/-!
# Revising the law of one past test

A test with its reading is an operation on relations between originals and present states.  Revising the law of the test
at step `k`, there alone, gives the relation before that step followed by one partial map: read by the new law, apply
the new effect, then the later tests with their readings (`run_set_step`).  So the relation before the step, its reading
and the composite of the later partial maps determine the result of every revision there.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Revision

open Inquiry.DisturbingTests
open scoped SetRel

variable {F E X Y : Type*} (r : E → X → Y) (T : E → X → X)

theorem run_steps (es : List (E × Y)) (H : SetRel F X) :
    run (es.map fun p => GroundStep.step (r p.1) (T p.1) p.2) H = DisturbingSteps.run r T es H := by
  induction es generalizing H with
  | nil => rfl
  | cons p es ih => exact ih _

theorem run_set_step (es : List (E × Y)) {k : ℕ} (hk : k < es.length) (r' : X → Y) (T' : X → X) (y : Y)
    (H : SetRel F X) :
    run ((es.map fun p => GroundStep.step (r p.1) (T p.1) p.2).set k (GroundStep.step r' T' y)) H =
      DisturbingSteps.run r T (es.take k) H ○ {p : X × X | r' p.1 = y ∧
        DisturbingSteps.reads r T ((es.drop (k + 1)).map Prod.fst) (T' p.1) = (es.drop (k + 1)).map Prod.snd ∧
        p.2 = AdaptivePlans.after T ((es.drop (k + 1)).map Prod.fst) (T' p.1)} := by
  rw [run_set _ (by simpa), ← List.map_take, ← List.map_drop, run_steps, run_steps, DisturbingSteps.run_eq_comp,
    GroundStep.step_eq_comp, SetRel.comp_assoc]
  congr 1
  ext ⟨x, x'⟩
  simp [SetRel.mem_comp, and_assoc]

end Cascade.Withdrawal.Revision
