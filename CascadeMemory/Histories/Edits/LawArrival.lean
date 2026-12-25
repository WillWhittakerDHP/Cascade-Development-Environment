import Mathlib.Data.Set.Basic

/-!
# An order effect that comes from interpretation alone

One reading and one report that corrects the law of readings arrive in either order.  A reading is admitted under the
law in force when it arrives.  Readings then exchange with each other, and a reading exchanges with the correction
exactly when the two laws read it alike on the cases still admitted (`arrive_exchange_iff`).  The family admitted so far
does not determine what the readings give under a corrected law
(`Cascade.Inquiry.DisturbingTests.Examples.recompute_needs`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.LawArrival

variable {M E Y : Type*}

/-- What arrives: the reading `y` of the test `e`, or a report that `r` is the law of the readings. -/
inductive Arrival (M E Y : Type*)
  | reading (e : E) (y : Y)
  | law (r : E → M → Y)

/-- The state is the family admitted so far with the law in force, which interprets a reading when it arrives. -/
def arrive (s : Set M × (E → M → Y)) : Arrival M E Y → Set M × (E → M → Y)
  | .reading e y => ({m ∈ s.1 | s.2 e m = y}, s.2)
  | .law r => (s.1, r)

theorem arrive_exchange_iff (s : Set M × (E → M → Y)) (e : E) (y : Y) :
    (∀ e' y', arrive (arrive s (.reading e y)) (.reading e' y') = arrive (arrive s (.reading e' y')) (.reading e y)) ∧
      ∀ r, arrive (arrive s (.reading e y)) (.law r) = arrive (arrive s (.law r)) (.reading e y) ↔
        ∀ m ∈ s.1, (s.2 e m = y ↔ r e m = y) := by
  simp only [arrive, Prod.mk.injEq, and_true, Set.ext_iff, Set.mem_ofPred_eq, and_congr_right_iff, implies_true]
  exact fun _ _ _ => and_right_comm

end Cascade.Histories.Edits.LawArrival
