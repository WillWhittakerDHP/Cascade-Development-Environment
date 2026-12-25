import Cascade.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat

/-!
# Sufficient readouts with no coarsest one among them

A situation is an infinite binary sequence and the target is its bit `0`.  Readout `n` returns bit `0` and the tail
from `n` on.  Every readout with `n ≥ 1` resolves the target, and the next one is strictly coarser
(`strictly_coarser`).  A threshold test `ε ≤ x` with `ε > 0` does not resolve whether `x > 0`
(`threshold_not_resolves`).
-/

set_option autoImplicit false

namespace Cascade.Records.MenuPreservation.DescendingReadouts

open Cascade.Observation

/-- Bit `0` and the tail from `n` on. -/
def readout (n : ℕ) (x : ℕ → Bool) : Bool × (ℕ → Bool) := (x 0, fun k => x (n + k))

theorem strictly_coarser {n : ℕ} (hn : 1 ≤ n) :
    Resolves Set.univ (readout n) (· 0) ∧ Resolves Set.univ (readout n) (readout (n + 1)) ∧
      ¬ Resolves Set.univ (readout (n + 1)) (readout n) := by
  refine ⟨fun x _ y _ h => (Prod.ext_iff.1 h).1, fun x _ y _ h => ?_, fun h => ?_⟩
  · obtain ⟨h0, h⟩ := Prod.ext_iff.1 h
    exact Prod.ext h0 (funext fun k => by simpa [readout, add_assoc] using congrFun h (1 + k))
  · have := h (fun _ => false) trivial (fun k => decide (k = n)) trivial
      (Prod.ext (by simp [readout]; omega) (funext fun k => by simp [readout]; omega))
    simpa [readout] using congrFun (Prod.ext_iff.1 this).2 0

theorem threshold_not_resolves {ε : ℚ} (hε : 0 < ε) :
    ¬ Resolves Set.univ (fun x : ℚ => ε ≤ x) (fun x => 0 < x) := fun h => by
  have := h 0 trivial (ε / 2) trivial (propext ⟨fun h => by linarith, fun h => by linarith⟩)
  simp at this; linarith

end Cascade.Records.MenuPreservation.DescendingReadouts
