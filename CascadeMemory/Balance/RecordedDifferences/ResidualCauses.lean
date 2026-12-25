import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# What a nonzero balance residual shows

The residual of an account is recorded inflow less recorded outflow less recorded change in storage.  When everything
the account commits to holds it is zero, so a nonzero residual shows that some commitment fails
(`exists_failure_of_residual_ne_zero`).  A zero residual does not show that all hold, since failures can cancel
(`residual_eq_zero_of_opposite_failures`).  A nonzero one does not show which fails: each could be the only one
(`residual_sole_cause`).  If only closure fails, the residual gives the total unlisted outflow and not the number of
unlisted branches (`residual_branch_count`).
-/

set_option autoImplicit false

namespace Cascade.Balance.RecordedDifferences

/-- What an account commits to: every transfer and store is listed, the quantity is conserved, the transfers are those
across the declared boundary, all records are of one interval, the two flows are metered correctly, and the change in
storage is right. -/
inductive Commitment
  | closure | conservation | boundary | interval | inflow | outflow | storage
  deriving DecidableEq

variable {G : Type*} [AddCommGroup G]

/-- Recorded inflow less recorded outflow less recorded change in storage, when the listed transfers are truly `I` in
and `O` out and commitment `k` fails by the amount `e k` (zero if it holds).  An amount `e .closure` leaves unlisted and
`e .conservation` vanishes, so the true change in storage is what remains; the inflow is over-recorded by the next two
through a wrong boundary or interval and by `e .inflow` at the meter; the outflow and the change in storage are
under-recorded by the last two. -/
def residual (I O : G) (e : Commitment → G) : G :=
  (I + e .boundary + e .interval + e .inflow) - (O - e .outflow)
    - (I - O - e .closure - e .conservation - e .storage)

theorem exists_failure_of_residual_ne_zero {I O : G} {e : Commitment → G} (h : residual I O e ≠ 0) : ∃ k, e k ≠ 0 := by
  by_contra! h0
  exact h (by simp [residual, h0])

theorem residual_sole_cause (I O d : G) (k : Commitment) : ∃ e, residual I O e = d ∧ ∀ j ≠ k, e j = 0 :=
  ⟨Pi.single k d, by cases k <;> simp [residual], fun _ hj => Pi.single_eq_of_ne hj _⟩

theorem residual_eq_zero_of_opposite_failures (I O d : G) :
    ∃ e, residual I O e = 0 ∧ e .inflow = d ∧ e .storage = -d :=
  ⟨Pi.single .inflow d + Pi.single .storage (-d), by simp [residual]; abel, by simp, by simp⟩

theorem residual_branch_count (I O : ℚ) {d : ℚ} (hd : 0 < d) {n : ℕ} (hn : n ≠ 0) :
    ∃ x : Fin n → ℚ, (∀ i, 0 < x i) ∧ residual I O (Pi.single .closure (∑ i, x i)) = d :=
  ⟨fun _ => d / n, fun _ => by positivity, by simp [residual]; field_simp⟩

end Cascade.Balance.RecordedDifferences
