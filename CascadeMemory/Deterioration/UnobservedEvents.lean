import Cascade.Answer.Field
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Unobserved events that may breach irreversibly

A covering is intact at one date, and afterwards `n` unobserved events occur, each of which may breach it irreversibly.

**Possibility.**  With histories of `n` events, each of which may or may not breach, the question "breached now?" has
the field `{false}` at `n = 0` and both answers for every `n ≥ 1` (`Possibility.determined_zero`,
`Possibility.underdetermined_iff`).

**Probability.**  For independent events with chance `r` of a breach each while intact, `breach r n = 1 - (1 - r)^n`.

* `breach_succ`: the one-step law; `breach_strictMono`: for `0 < r < 1` the chance of a breach rises with every event.
* `entropy_rises_below_half`, `entropy_falls_above_half`: for `0 < r < 1`, the binary Shannon entropy of the condition
  rises while the breach chance is at most one half and falls once it is at least one half; it is one bit exactly where
  the chance is one half (`entropy_eq_bit_iff`).
* `entropy_pos`: for `0 < r < 1` it is positive after any number `n ≥ 1` of events.
* `half_first`, `half_second`, `half_entropy_first`, `half_entropy_second`, `half_entropy_falls`: at `r = 1/2` the
  breach chance is one half after the first event and three quarters after the second; the entropy is one bit (`log 2`
  nats) after the first, strictly less after the second, and falls from then on while the chance of a breach rises.
-/

namespace Cascade.Deterioration.UnobservedEvents
open Cascade.Answer Real Set

/-! ## Possibility -/

namespace Possibility

/-- A history of `n` unobserved events: at each, a breach occurred or did not. -/
abbrev History (n : ℕ) := Fin n → Bool

/-- "Is the covering breached?": some event breached it (a breach is not undone). -/
def breached {n : ℕ} (h : History n) : Bool := decide (∃ i, h i = true)

theorem determined_zero : Field.Determined (Set.univ : Set (History 0)) breached false :=
  ⟨⟨fun i => i.elim0, trivial⟩, fun h _ => by
    simp only [breached, decide_eq_false_iff_not]
    rintro ⟨i, -⟩; exact i.elim0⟩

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

/-! ## Probability -/

/-- The chance of a breach after `n` independent events, each breaching an intact covering with chance `r`. -/
noncomputable def breach (r : ℝ) (n : ℕ) : ℝ := 1 - (1 - r) ^ n

@[simp] theorem breach_zero (r : ℝ) : breach r 0 = 0 := by simp [breach]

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

theorem entropy_rises_below_half {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n m : ℕ} (hnm : n < m)
    (hm : breach r m ≤ 2⁻¹) : binEntropy (breach r n) < binEntropy (breach r m) := by
  have hlt := breach_strictMono h0 h1 hnm
  exact binEntropy_strictMonoOn ⟨breach_nonneg h0.le h1.le n, by linarith⟩
    ⟨breach_nonneg h0.le h1.le m, hm⟩ hlt

theorem entropy_falls_above_half {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n m : ℕ} (hnm : n < m)
    (hn : 2⁻¹ ≤ breach r n) : binEntropy (breach r m) < binEntropy (breach r n) := by
  have hlt := breach_strictMono h0 h1 hnm
  exact binEntropy_strictAntiOn ⟨hn, (breach_lt_one h1 n).le⟩
    ⟨by linarith, (breach_lt_one h1 m).le⟩ hlt

theorem entropy_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n : ℕ} (hn : 1 ≤ n) : 0 < binEntropy (breach r n) :=
  binEntropy_pos (breach_pos h0 h1 hn) (breach_lt_one h1 n)

theorem entropy_eq_bit_iff (r : ℝ) (n : ℕ) : binEntropy (breach r n) = log 2 ↔ breach r n = 2⁻¹ :=
  binEntropy_eq_log_two

/-! ### The case `r = 1/2` -/

theorem half_first : breach 2⁻¹ 1 = 2⁻¹ := by norm_num [breach]
theorem half_second : breach 2⁻¹ 2 = 3 / 4 := by norm_num [breach]

theorem half_entropy_first : binEntropy (breach 2⁻¹ 1) = log 2 := by rw [half_first]; exact binEntropy_two_inv

theorem half_entropy_falls {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    breach 2⁻¹ n < breach 2⁻¹ m ∧ binEntropy (breach 2⁻¹ m) < binEntropy (breach 2⁻¹ n) := by
  have h0 : (0 : ℝ) < 2⁻¹ := by norm_num
  have h1 : (2⁻¹ : ℝ) < 1 := by norm_num
  refine ⟨breach_strictMono h0 h1 hnm, entropy_falls_above_half h0 h1 hnm ?_⟩
  have := (breach_strictMono h0 h1).monotone hn
  rw [half_first] at this; exact this

theorem half_entropy_second : binEntropy (breach 2⁻¹ 2) < log 2 := by
  have := (half_entropy_falls (le_refl 1) (by norm_num : 1 < 2)).2
  rwa [half_entropy_first] at this

end Cascade.Deterioration.UnobservedEvents
