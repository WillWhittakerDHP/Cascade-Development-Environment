import Cascade.Answer.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Thresholds, source profiles and readouts of a measured quantity

**Thresholds on one quantity.**  Read a pair of Booleans as the facts `lo ≤ x` and `hi ≤ x`.  Without the implication
from the higher threshold to the lower, the query "at least `lo` or below `hi`" is open; with it, the query is always
true (`band_independent_spurious`).

**Profiles over sources.**  A bearer can carry one fixed fraction of every source, or each source whole or not at all.
When some source is positive, no profile is of both kinds (`profile_separates`).

**Fourth powers.**  For nonnegative levels the sign of `a⁴ − b⁴` is the sign of `a − b` (`sign_fourth_factors`), while
its value is not a function of the difference (`value_fourth_not_factor`).  With a negative level the signs can differ
(`sign_fourth_fails_negative`).

**Readouts.**  A writer node with source conductance `gs` to a reference `R` and sink `G1` is joined by conductance `g`
to a reader node with sink `G2`.  If `gs` and `g + G2` are positive and `R ≠ 0`, the balanced solution agrees with the
readout value at the writer iff `g * G2 = 0` (`readout_exact_iff`).
-/

namespace Cascade.Quantities
open Cascade.Answer

/-! ## Thresholds on one quantity -/

theorem band_independent_spurious :
    Field.Underdetermined (Set.univ : Set (Bool × Bool)) (fun v => v.1 || !v.2) ∧
      Field.Determined {v : Bool × Bool | v.2 = true → v.1 = true} (fun v => v.1 || !v.2) true := by
  refine ⟨⟨(false, true), trivial, (true, true), trivial, by decide⟩, ⟨(true, true), fun _ => rfl⟩, ?_⟩
  rintro ⟨a, b⟩ h
  cases a <;> cases b <;> simp_all

/-! ## Profiles over sources -/

section Sources
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The bearer carries one fixed fraction of every source. `T i` is what source `i` sends and `r i` what the bearer
carries with source `i` alone on. -/
def SharedPath {n : ℕ} (T r : Fin n → K) : Prop := ∃ ρ : K, 0 < ρ ∧ ρ < 1 ∧ ∀ i, r i = ρ * T i

/-- The bearer carries each source whole or not at all. It may carry several sources whole, or none; `TiedTo` is the
case of exactly one. -/
def OneSource {n : ℕ} (T r : Fin n → K) : Prop := ∀ i, r i = 0 ∨ r i = T i

theorem profile_separates {n : ℕ} (T r : Fin n → K) (i : Fin n) (hT : 0 < T i) :
    ¬ (SharedPath T r ∧ OneSource T r) := by
  rintro ⟨⟨ρ, h0, h1, hr⟩, hone⟩
  rcases hone i with h | h
  · rw [hr i] at h
    exact absurd h (ne_of_gt (mul_pos h0 hT))
  · rw [hr i] at h
    have : ρ * T i < 1 * T i := mul_lt_mul_of_pos_right h1 hT
    rw [one_mul] at this
    exact absurd h (ne_of_lt this)

end Sources

/-! ## Differences of fourth powers -/

section Fourth
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem sign_fourth_factors {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a ^ 4 - b ^ 4 ↔ 0 < a - b := by
  rw [sub_pos, sub_pos, pow_lt_pow_iff_left₀ hb ha (by decide)]

theorem value_fourth_not_factor :
    ((2 : K) - 1 = 3 - 2) ∧ ((2 : K) ^ 4 - 1 ^ 4 ≠ 3 ^ 4 - 2 ^ 4) := by
  constructor
  · norm_num
  · norm_num

theorem sign_fourth_fails_negative : (0 : K) < (-2) ^ 4 - 1 ^ 4 ∧ ¬ ((0 : K) < -2 - 1) := by
  constructor <;> norm_num

end Fourth

/-! ## A writer node loaded by a reader node -/

section Readout
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Balance at the writer node (level `T1`) and the reader node (level `T2`). -/
def Balanced (gs G1 g G2 R T1 T2 : K) : Prop :=
  gs * (R - T1) = G1 * T1 + g * (T1 - T2) ∧ g * (T1 - T2) = G2 * T2

/-- The readout reading: the writer is solved as if the reader were absent. -/
def ReadoutWriter (gs G1 R T1 : K) : Prop := gs * (R - T1) = G1 * T1

theorem readout_exact_iff {gs G1 g G2 R T1 T2 : K} (hgs : 0 < gs) (hsum : 0 < g + G2) (hR : R ≠ 0)
    (hbal : Balanced gs G1 g G2 R T1 T2) :
    ReadoutWriter gs G1 R T1 ↔ g * G2 = 0 := by
  obtain ⟨h1, h2⟩ := hbal
  unfold ReadoutWriter
  -- from the reader balance: (g + G2) * T2 = g * T1
  have hT2 : (g + G2) * T2 = g * T1 := by linarith
  constructor
  · intro hro
    -- then g * (T1 - T2) = 0, so G2 * T2 = 0
    have hflow : g * (T1 - T2) = 0 := by linarith
    have hG2T2 : G2 * T2 = 0 := by linarith
    -- T1 ≠ 0, because gs * R = (gs + G1) * T1 and R ≠ 0
    have hT1 : T1 ≠ 0 := by
      intro h0
      rw [h0] at hro
      have : gs * R = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (ne_of_gt hgs)
      · exact hR h
    -- g * G2 * T1 = G2 * ((g + G2) * T2) = (g + G2) * (G2 * T2) = 0
    have : g * G2 * T1 = 0 := by
      have : g * G2 * T1 = G2 * ((g + G2) * T2) := by rw [hT2]; ring
      rw [this, show G2 * ((g + G2) * T2) = (g + G2) * (G2 * T2) by ring, hG2T2, mul_zero]
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hT1
  · intro hzero
    -- g * G2 = 0: then G2 * (g * T1) = 0, so G2 * ((g + G2) * T2) = 0, so G2 * T2 = 0 (as g + G2 > 0)
    have h3 : (g + G2) * (G2 * T2) = 0 := by
      have : (g + G2) * (G2 * T2) = G2 * ((g + G2) * T2) := by ring
      rw [this, hT2, show G2 * (g * T1) = g * G2 * T1 by ring, hzero, zero_mul]
    have hG2T2 : G2 * T2 = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (ne_of_gt hsum)
      · exact h
    linarith

end Readout

end Cascade.Quantities
