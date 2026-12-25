import Mathlib

/-!
# Readings as value plus error in an abelian group

Readings indexed by `ι`: `reading v e i = v i + e i` (true value plus occasion error) in an additive
commutative group `G`. A history is a pair `(v, e)`; an admitted family is a set of histories.

* Shifting every value by `c` and every error by `-c` leaves the readings unchanged (`shift_preserves`).
* Differences of values on occasions with equal errors are determined by the readings (`difference_determined`).  With a
  reference `i₀` of known value whose error equals the subject's, the subject's value is the difference of the two
  readings plus that known value (`anchored`).

Instances, each on two occasions: reference and subject bits with reversals (`CarryOver`, `Bool` under `xor`); a
control of value `0` beside a sample `m`, with backgrounds `b₁`, `b₂`
(`Family.Expansion.Examples.DifferenceMeasurement`); two dated readings with a joint error law (`ReadingVerdicts.P2`,
in `ℝ`).
-/

namespace Cascade.Observation.Calibration.Shift

variable {ι G : Type*} [AddCommGroup G]

def reading (v e : ι → G) : ι → G := fun i => v i + e i

theorem shift_preserves (v e : ι → G) (c : G) :
    Shift.reading (fun i => v i + c) (fun i => e i - c) = Shift.reading v e := by
  funext i; simp [Shift.reading]

theorem difference_determined (v e v' e' : ι → G) (i j : ι) (he : e i = e j) (he' : e' i = e' j)
    (h : Shift.reading v e = Shift.reading v' e') : v i - v j = v' i - v' j := by
  have hi := congrFun h i; have hj := congrFun h j
  simp only [Shift.reading] at hi hj
  have : v i - v j = (v i + e i) - (v j + e j) := by rw [he]; abel
  have : v' i - v' j = (v' i + e' i) - (v' j + e' j) := by rw [he']; abel
  rw [‹v i - v j = _›, ‹v' i - v' j = _›, hi, hj]

theorem anchored (v e : ι → G) (i₀ j : ι) (z : G) (hz : v i₀ = z) (he : e i₀ = e j) :
    v j = Shift.reading v e j - Shift.reading v e i₀ + z := by
  simp only [Shift.reading]; rw [hz, he]; abel

end Cascade.Observation.Calibration.Shift
