import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Correcting the clocks of a log's sources

Each source of a log has its own clock.  Correcting the clocks by one offset per source keeps the delay between two
entries exactly when their sources receive equal offsets (`correctClocks_delay_iff`), and changes whether one entry
precedes another exactly when the second's time lies in the half-open interval the first sweeps relative to it
(`correctClocks_changes_lt_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {E S T : Type*} [AddCommGroup T]

/-- The entry times `t` of a log after the clock of each source `s` is corrected by `c s`. -/
def correctClocks (src : E → S) (c : S → T) (t : E → T) : E → T := fun e => t e + c (src e)

theorem correctClocks_delay_iff (src : E → S) (c : S → T) (t : E → T) (e e' : E) :
    correctClocks src c t e' - correctClocks src c t e = t e' - t e ↔ c (src e) = c (src e') := by
  rw [correctClocks, correctClocks, add_sub_add_comm, add_eq_left, sub_eq_zero, eq_comm]

theorem correctClocks_changes_lt_iff [LinearOrder T] [IsOrderedAddMonoid T] (src : E → S) (c : S → T) (t : E → T)
    (e e' : E) : ¬ (correctClocks src c t e < correctClocks src c t e' ↔ t e < t e') ↔
      t e' ∈ Set.uIoc (t e) (t e + (c (src e) - c (src e'))) := by
  have h : correctClocks src c t e < correctClocks src c t e' ↔ t e + (c (src e) - c (src e')) < t e' := by
    rw [correctClocks, correctClocks, ← sub_lt_iff_lt_add, add_sub_assoc]
  rw [h, Set.mem_uIoc]
  by_cases h1 : t e < t e' <;> by_cases h2 : t e + (c (src e) - c (src e')) < t e' <;>
    simp [h1, h2, not_lt.1]

end Cascade.Histories.Time
