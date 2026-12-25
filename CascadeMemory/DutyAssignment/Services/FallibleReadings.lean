import CascadeMemory.DutyAssignment.Services.GroundedReadings
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Comparisons made through readings that sometimes err

`μ` measures the cases in which a reading is off by more than a bound.  Along a chain of two readings the bounds add,
and so do the measures of the exceptions, with no assumption of independence (`exceptions_chain_le`).

Take the values within `e` of the reading as the compatible ones.  The cases in which a permitted pair is reported as a
violation have at most the measure of those in which the reading is off by more than `e` (`false_violation_le`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.WarrantedComparison

open MeasureTheory

theorem exceptions_chain_le {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [PseudoMetricSpace X] (a b c : Ω → X)
    (d e : ℝ) :
    μ {w | d + e < dist (a w) (c w)} ≤ μ {w | d < dist (a w) (b w)} + μ {w | e < dist (b w) (c w)} := by
  refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
  by_contra h
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at h hw
  linarith [dist_triangle (a w) (b w) (c w)]

theorem false_violation_le {Ω S I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [PseudoMetricSpace I] (C : Set (S × I))
    (s : Ω → S) (actual reading : Ω → I) (e : ℝ) :
    μ {w | (s w, actual w) ∈ C ∧ Answer.Polar.Statuses.Excluded {p | p.1 = s w ∧ dist p.2 (reading w) ≤ e} (· ∈ C)} ≤
      μ {w | e < dist (actual w) (reading w)} :=
  measure_mono fun w ⟨hC, _, h⟩ => not_le.1 fun hle => h (s w, actual w) ⟨rfl, hle⟩ hC

end Cascade.DutyAssignment.Services.WarrantedComparison
