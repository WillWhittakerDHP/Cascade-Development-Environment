import BookIII.Records.OrderRecord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# BookIII.Records.Aggregate — what the label on an average asserts

A logged run is a list of pieces, each a duration and the value held over it.  "The average was `μ`" has at
least three readings, each admissible for some instrument:

* `timeMean` — the time-weighted mean over the window;
* `sampleMean` — the mean of the logged values, one per piece;
* `runMean` — the time-weighted mean over the pieces flagged as running (a "run average").

A report "average = `μ`" is a constraint on logs only once the reading is fixed.

* `means_agree_of_equal_durations` — the first two agree when every piece has the same positive duration.
* `means_separate` — otherwise they separate: one log, time-weighted mean `3`, sample mean `2`.
* `run_mean_separates` — a run average and a whole-window average of one log: `10` and `5`.
* `sample_mean_open_given_time_mean` — two admissible readings separate where they differ: over the logs whose
  time-weighted mean is `3`, the sample mean is underdetermined.  So an entry "average 3" read one way does not
  settle a question asked the other way.
* For a Boolean condition the time-weighted mean of its indicator over `[s, e]` is `d / (e - s)` with
  `Hist.TimeIn P s e d`: that is the clause `Cascade.Record.Clause.timeIn`, used as evidence in
  `Cascade.Record.Furnace.aggregate_settles`.
* The first return's `Cascade.Record.means_do_not_give_mean_of_product` remains the statement about nonlinear
  quantities.
-/

set_option autoImplicit false

namespace Cascade.Record.Aggregate

open Cascade.Answer

/-- A logged run: (duration, value) pieces. -/
abbrev Log := List (ℝ × ℝ)

/-- Total duration. -/
def total (l : Log) : ℝ := (l.map Prod.fst).sum

/-- The time-weighted mean. -/
noncomputable def timeMean (l : Log) : ℝ := (l.map fun p => p.1 * p.2).sum / total l

/-- The mean of the logged values. -/
noncomputable def sampleMean (l : Log) : ℝ := (l.map Prod.snd).sum / l.length

theorem weighted_sum_of_equal {d : ℝ} : ∀ (l : Log), (∀ p ∈ l, p.1 = d) →
    (l.map fun p => p.1 * p.2).sum = d * (l.map Prod.snd).sum ∧ total l = l.length * d
  | [], _ => by simp [total]
  | p :: l, h => by
    obtain ⟨h1, h2⟩ := weighted_sum_of_equal l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.1 = d := h p List.mem_cons_self
    unfold total at h2 ⊢
    constructor
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h1, hp]; ring
    · rw [List.map_cons, List.sum_cons, h2, hp, List.length_cons]; push_cast; ring

/-- **With equal durations the two readings agree.** -/
theorem means_agree_of_equal_durations {d : ℝ} (hd : 0 < d) (l : Log) (hl : l ≠ []) (h : ∀ p ∈ l, p.1 = d) :
    timeMean l = sampleMean l := by
  obtain ⟨h1, h2⟩ := weighted_sum_of_equal l h
  have hn : (0 : ℝ) < l.length := by
    have : 0 < l.length := List.length_pos_iff.2 hl
    exact_mod_cast this
  unfold timeMean sampleMean
  rw [h1, h2]
  field_simp

/-- A log of two pieces: value `0` for `1`, then value `4` for `3`. -/
def uneven : Log := [(1, 0), (3, 4)]

/-- **With unequal durations they separate.** -/
theorem means_separate : timeMean uneven = 3 ∧ sampleMean uneven = 2 := by
  constructor <;> norm_num [timeMean, sampleMean, uneven, total]

/-- A run log: pieces flagged running or idle. -/
abbrev RunLog := List (ℝ × ℝ × Bool)

/-- The time-weighted mean over the running pieces. -/
noncomputable def runMean (l : RunLog) : ℝ := timeMean ((l.filter fun p => p.2.2).map fun p => (p.1, p.2.1))

/-- The time-weighted mean over the whole window. -/
noncomputable def windowMean (l : RunLog) : ℝ := timeMean (l.map fun p => (p.1, p.2.1))

/-- **A run average is not a window average.** -/
theorem run_mean_separates : runMean [(1, 10, true), (1, 0, false)] = 10 ∧ windowMean [(1, 10, true), (1, 0, false)] = 5 := by
  constructor <;> norm_num [runMean, windowMean, timeMean, total]

/-- **Two admissible readings separate where they differ.**  Over the logs whose time-weighted mean is `3`, the
sample mean is not determined. -/
theorem sample_mean_open_given_time_mean : Field.Underdetermined {l : Log | timeMean l = 3} sampleMean := by
  refine ⟨uneven, means_separate.1, [(1, 3)], by norm_num [timeMean, total], ?_⟩
  rw [means_separate.2]
  norm_num [sampleMean]

end Cascade.Record.Aggregate
