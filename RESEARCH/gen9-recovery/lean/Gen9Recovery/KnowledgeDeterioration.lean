import Cascade.Answer.Field
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Gen9Recovery.KnowledgeDeterioration — a dated record, unseen events, and what remains known

Recovered hypothesis (Gen 9 common research queue, item 25, "Deterioration in knowledge of condition", book
placement open): *use Shannon entropy to describe deterioration in our information about a specified
condition … As a finite control, start with a known intact condition and stipulate an independent one-half
chance per event of an irreversible breach while intact.  After the first unobserved event the breach
probability is one-half and binary entropy is one bit.  After the second it is three-quarters and entropy is
about 0.81 bits.  The modeled chance of a breach rises while uncertainty falls.*

Version N has no probabilities (Book I §16.3: "No graded evidence, quantities, units, tolerances or
probabilities").  This module is therefore a **conservative extension outside N**, in two layers.

**The possibility layer (N's own notions).**  With histories of `n` unobserved events, each of which may or may
not breach, the question "breached now?" has the field `{false}` at `n = 0` and both answers for every `n ≥ 1`
(`Possibility.determined_zero`, `Possibility.underdetermined_iff`): the answer field records *that* the old
record has stopped settling the question, and is blind to everything after the first event.

**The probability layer (supplied model).**  For an irreversible breach with chance `r` per event while intact,
`breach r n = 1 - (1 - r)^n`.

* `breach_succ` — the one-step law; `breach_strictMono` — the chance of a breach rises with every event.
* `entropy_rises_below_half`, `entropy_falls_above_half` — uncertainty about the condition rises while the
  breach chance is at most one half and falls once it is at least one half: knowledge of the condition is worst
  where the two conditions are equally likely, not where the roof is most likely to have failed.
* `entropy_pos` — it never returns to zero: an unobserved history never settles the condition.
* `half_first`, `half_second`, `half_entropy_first`, `half_entropy_falls` — the recorded control at `r = 1/2`:
  one half then three quarters; one bit (`log 2` nats) then strictly less, and falling from then on while the
  chance of a breach rises.

So "physical deterioration" (`breach` rising) and "deterioration of knowledge" (entropy) are different
quantities with different monotonicity, which is the distinction the hypothesis asks to be controlled.
Whether the independence, the rate and the irreversibility hold of a roof is supply.
-/

namespace Gen9Recovery.KnowledgeDeterioration
open Cascade.Answer Real Set

/-! ## The possibility layer -/

namespace Possibility

/-- A history of `n` unobserved events: at each, a breach occurred or did not. -/
abbrev History (n : ℕ) := Fin n → Bool

/-- "Is the covering breached now?" — some event breached it (a breach is not undone). -/
def breached {n : ℕ} (h : History n) : Bool := decide (∃ i, h i = true)

/-- With no unobserved event the dated record still settles the question. -/
theorem determined_zero : Field.Determined (Set.univ : Set (History 0)) breached false :=
  ⟨⟨fun i => i.elim0, trivial⟩, fun h _ => by
    simp only [breached, decide_eq_false_iff_not]
    rintro ⟨i, -⟩; exact i.elim0⟩

/-- **After any unobserved event the record no longer settles it** — and the answer field is the same after
one event as after a thousand. -/
theorem underdetermined_iff (n : ℕ) :
    Field.Underdetermined (Set.univ : Set (History n)) breached ↔ 1 ≤ n := by
  constructor
  · rintro ⟨h₁, -, h₂, -, hne⟩
    by_contra hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne ((determined_zero.2 h₁ trivial).trans (determined_zero.2 h₂ trivial).symm)
  · intro hn
    refine ⟨fun _ => false, trivial, fun _ => true, trivial, ?_⟩
    have h1 : breached (fun _ : Fin n => false) = false := by simp [breached]
    have h2 : breached (fun _ : Fin n => true) = true := by
      simp only [breached, decide_eq_true_eq]
      exact ⟨⟨0, hn⟩, trivial⟩
    rw [h1, h2]; exact Bool.false_ne_true

end Possibility

/-! ## The probability layer -/

/-- The chance of a breach after `n` independent events, each breaching an intact covering with chance `r`. -/
noncomputable def breach (r : ℝ) (n : ℕ) : ℝ := 1 - (1 - r) ^ n

@[simp] theorem breach_zero (r : ℝ) : breach r 0 = 0 := by simp [breach]

/-- The one-step law: what was breached stays breached; what was intact breaches with chance `r`. -/
theorem breach_succ (r : ℝ) (n : ℕ) : breach r (n + 1) = breach r n + r * (1 - breach r n) := by
  simp only [breach, pow_succ]; ring

theorem breach_strictMono {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : StrictMono (breach r) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [breach_succ]
  have : 0 < (1 - r) ^ n := pow_pos (by linarith) n
  have h : 1 - breach r n = (1 - r) ^ n := by simp [breach]
  rw [h]; nlinarith

theorem breach_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) : 0 ≤ breach r n := by
  have : (1 - r) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  simp only [breach]; linarith

theorem breach_lt_one {r : ℝ} (h1 : r < 1) (n : ℕ) : breach r n < 1 := by
  have : 0 < (1 - r) ^ n := pow_pos (by linarith) n
  simp only [breach]; linarith

theorem breach_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < breach r n := by
  have := breach_strictMono h0 h1 (show 0 < n by omega)
  simpa using this

/-- **While a breach is at most as likely as not, each further unseen event raises the uncertainty.** -/
theorem entropy_rises_below_half {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n m : ℕ} (hnm : n < m)
    (hm : breach r m ≤ 2⁻¹) : binEntropy (breach r n) < binEntropy (breach r m) := by
  have hlt := breach_strictMono h0 h1 hnm
  exact binEntropy_strictMonoOn ⟨breach_nonneg h0.le h1.le n, by linarith⟩
    ⟨breach_nonneg h0.le h1.le m, hm⟩ hlt

/-- **Once a breach is at least as likely as not, each further unseen event lowers the uncertainty** — while
the chance of a breach keeps rising (`breach_strictMono`). -/
theorem entropy_falls_above_half {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n m : ℕ} (hnm : n < m)
    (hn : 2⁻¹ ≤ breach r n) : binEntropy (breach r m) < binEntropy (breach r n) := by
  have hlt := breach_strictMono h0 h1 hnm
  exact binEntropy_strictAntiOn ⟨hn, (breach_lt_one h1 n).le⟩
    ⟨by linarith, (breach_lt_one h1 m).le⟩ hlt

/-- **The condition is never settled by unseen events alone.** -/
theorem entropy_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < binEntropy (breach r n) :=
  binEntropy_pos (breach_pos h0 h1 hn) (breach_lt_one h1 n)

/-- Uncertainty is at most one bit, attained exactly when the two conditions are equally likely. -/
theorem entropy_eq_bit_iff (r : ℝ) (n : ℕ) : binEntropy (breach r n) = log 2 ↔ breach r n = 2⁻¹ :=
  binEntropy_eq_log_two

/-! ### The recorded control: `r = 1/2` -/

theorem half_first : breach 2⁻¹ 1 = 2⁻¹ := by norm_num [breach]
theorem half_second : breach 2⁻¹ 2 = 3 / 4 := by norm_num [breach]

/-- After the first unobserved event: one bit. -/
theorem half_entropy_first : binEntropy (breach 2⁻¹ 1) = log 2 := by rw [half_first]; exact binEntropy_two_inv

/-- **From the first event on, the chance of a breach rises and the uncertainty falls.** -/
theorem half_entropy_falls {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    breach 2⁻¹ n < breach 2⁻¹ m ∧ binEntropy (breach 2⁻¹ m) < binEntropy (breach 2⁻¹ n) := by
  have h0 : (0 : ℝ) < 2⁻¹ := by norm_num
  have h1 : (2⁻¹ : ℝ) < 1 := by norm_num
  refine ⟨breach_strictMono h0 h1 hnm, entropy_falls_above_half h0 h1 hnm ?_⟩
  have := (breach_strictMono h0 h1).monotone hn
  rw [half_first] at this; exact this

/-- After the second: three quarters likely breached, strictly less than one bit of uncertainty. -/
theorem half_entropy_second : binEntropy (breach 2⁻¹ 2) < log 2 := by
  have := (half_entropy_falls (le_refl 1) (by norm_num : 1 < 2)).2
  rwa [half_entropy_first] at this

end Gen9Recovery.KnowledgeDeterioration
