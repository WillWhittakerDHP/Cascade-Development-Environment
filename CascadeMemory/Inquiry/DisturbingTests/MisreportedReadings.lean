import CascadeMemory.Inquiry.DisturbingTests.NoisyReadings

/-!
# Correcting a noisy reading in a transcript

Each test gives a reading and may change the state; what is recorded may differ from the reading, and each later test is
chosen on what was recorded.  If the chance of a misreport depends only on the test, the reading and what was recorded,
the weights given the true readings and the recorded ones are those of the true readings, up to a factor that is the
same for every original and state (`reportedWeight_eq`).  So correcting a recorded reading, even one that selected later
tests, replaces the likelihood at its own place, up to such a factor.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.NoisyReadings

open Cascade.Observation.Filtering (predict)
open scoped NNReal

variable {F X Y E : Type} [Fintype X]

/-- The joint weight of a transcript `h` of tests, true readings and recorded readings, latest first, with original `f`
and current state `x`.  A reading `b` of `e` is recorded as `a` with chance `ρ e b a`, and tests are chosen on the
recorded readings. -/
def reportedWeight (K : E → X → Y → X → ℝ≥0) (p : F → X → ℝ≥0) (ρ : E → Y → Y → ℝ≥0) (σ : List (E × Y) → E → ℝ≥0) :
    List (E × Y × Y) → F → X → ℝ≥0
  | [], f => p f
  | (e, b, a) :: h, f => predict (fun x x' => σ (h.map fun t => (t.1, t.2.2)) e * (K e x b x' * ρ e b a))
      (reportedWeight K p ρ σ h f)

theorem reportedWeight_eq (K : E → X → Y → X → ℝ≥0) (p : F → X → ℝ≥0) (ρ : E → Y → Y → ℝ≥0)
    (σ : List (E × Y) → E → ℝ≥0) (h : List (E × Y × Y)) (f : F) (x : X) :
    reportedWeight K p ρ σ h f x =
      (choiceWeight σ (h.map fun t => (t.1, t.2.2)) * (h.map fun t => ρ t.1 t.2.1 t.2.2).prod) *
        readingWeight K p (h.map fun t => (t.1, t.2.1)) f x := by
  induction h generalizing x with
  | nil => simp [reportedWeight, choiceWeight, readingWeight]
  | cons t h ih =>
    simp only [reportedWeight, choiceWeight, readingWeight, predict, ih, Finset.mul_sum, List.map_cons, List.prod_cons]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Cascade.Inquiry.DisturbingTests.NoisyReadings
