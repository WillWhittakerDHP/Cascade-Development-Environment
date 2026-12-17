import Cascade.Answer.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Gen9Coverage.Quantities — when does a record force a quantity into the account?

Four recovered arguments about measured quantities, stated and checked.  None uses Version N beyond the answer
field; N has no quantities (Book I §16.3), so this is an extension outside N.

**Thresholds on one quantity** (review of the Gen 9 Book II applications, "one rule for metric evidence"; the
question the first recovery recorded as unchecked: does any record need two thresholds on one quantity read
jointly?).  For thresholds `t₀ < t₁ < …` on one quantity the realised Boolean vectors are exactly those obeying
the chain law — so named threshold facts plus that law lose nothing, and a product of independent facts admits
a vector no value realises.

* `chain_of_value`, `value_of_chain₂` — the two-threshold case (a band `lo ≤ x`, `hi ≤ x`) in full.
* `band_independent_spurious` — without the chain law the query "in the band or below it" is open; with it,
  settled.

**Readings related arithmetically** (same source: a ratio of two readings; and a reader's proposal of
one-source-at-a-time readings to separate two organizations).

* `aggregate_not_sufficient` — a shared-path organization (a fixed fraction of every source) and a
  one-source organization (all of one source, none of the others) can give the same aggregate reading.
* `profile_separates` — the per-source profile separates them: no profile satisfies both.

**Reference-free laws are relative to the question** (inherited qualification in the ASI sourcebook on common
mode: "Radiative value needs absolute-level information; its nonnegative sign can factor through the
difference").

* `sign_fourth_factors` — for nonnegative levels the sign of `a⁴ − b⁴` is the sign of `a − b`.
* `value_fourth_not_factor` — the value is not a function of the difference.
* `sign_fourth_fails_negative` — with a negative level even the sign fails.

**A reading that loads what it reads** (the one named scientific lead in the Gen 9 launch strategy: readout
versus conserving junction; Book IV first investigations).

* `readout_exact_iff` — a writer node with source conductance `gs` to a reference `R` and sink `G1`, joined by
  conductance `g` to a reader node with sink `G2`: the conserving solution agrees with the readout value at the
  writer **iff `g * G2 = 0`** — the reader path carries nothing.
* `recorded_instance` — the recorded values `75/19` and `15/19` against readout values `5` and `1`.
-/

namespace Gen9Coverage.Quantities
open Cascade.Answer

/-! ## Thresholds on one quantity -/

section Thresholds
variable {V : Type} [LinearOrder V]

/-- The chain law: the higher threshold implies the lower. -/
theorem chain_of_value {lo hi : V} (h : lo ≤ hi) (x : V) : hi ≤ x → lo ≤ x := le_trans h

/-- Every vector obeying the chain law is realised, given a value in each of the three cells. -/
theorem value_of_chain₂ {lo hi below mid : V} (hbelow : below < lo) (hmid1 : lo ≤ mid) (hmid2 : mid < hi)
    (a b : Prop) (hchain : b → a) : ∃ x : V, (lo ≤ x ↔ a) ∧ (hi ≤ x ↔ b) := by
  classical
  by_cases hb : b
  · exact ⟨hi, ⟨fun _ => hchain hb, fun _ => le_trans hmid1 hmid2.le⟩, ⟨fun _ => hb, fun _ => le_refl _⟩⟩
  · by_cases ha : a
    · exact ⟨mid, ⟨fun _ => ha, fun _ => hmid1⟩, ⟨fun h => absurd h (not_le.2 hmid2), fun h => absurd h hb⟩⟩
    · exact ⟨below, ⟨fun h => absurd h (not_le.2 hbelow), fun h => absurd h ha⟩,
        ⟨fun h => absurd (le_trans (le_trans hmid1 hmid2.le) h) (not_le.2 hbelow), fun h => absurd h hb⟩⟩

/-- **Independent threshold facts admit a vector no value realises**: over pairs of Booleans read as
`(lo ≤ x, hi ≤ x)` the query "below `hi` or at least `lo`" is open; over the pairs obeying the chain law it is
settled. -/
theorem band_independent_spurious :
    Field.Underdetermined (Set.univ : Set (Bool × Bool)) (fun v => v.1 || !v.2) ∧
      Field.Determined {v : Bool × Bool | v.2 = true → v.1 = true} (fun v => v.1 || !v.2) true := by
  refine ⟨⟨(false, true), trivial, (true, true), trivial, by decide⟩, ⟨(true, true), fun _ => rfl⟩, ?_⟩
  rintro ⟨a, b⟩ h
  cases a <;> cases b <;> simp_all

end Thresholds

/-! ## Aggregate reading versus per-source readings -/

section Sources
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Shared path: the bearer carries one fixed fraction of every source. -/
def SharedPath {n : ℕ} (T r : Fin n → K) : Prop := ∃ ρ : K, 0 < ρ ∧ ρ < 1 ∧ ∀ i, r i = ρ * T i

/-- One source only: the bearer carries all of a source or none of it. -/
def OneSource {n : ℕ} (T r : Fin n → K) : Prop := ∀ i, r i = 0 ∨ r i = T i

/-- **The per-source profile separates the two organizations.** -/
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

/-- **The aggregate does not**: two profiles on two unit sources with the same total, one of each kind. -/
theorem aggregate_not_sufficient :
    ∃ r r' : Fin 2 → K, SharedPath (fun _ => (1 : K)) r ∧ OneSource (fun _ => (1 : K)) r' ∧
      r 0 + r 1 = r' 0 + r' 1 := by
  refine ⟨fun _ => 1 / 2, fun i => if i = 0 then 1 else 0, ⟨1 / 2, by norm_num, by norm_num, fun _ => by simp⟩,
    fun i => ?_, ?_⟩
  · by_cases h : i = 0 <;> simp [h]
  · simp; norm_num

end Sources

/-! ## Reference-free relative to a question -/

section Fourth
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For nonnegative levels the direction of exchange reads only the difference. -/
theorem sign_fourth_factors {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a ^ 4 - b ^ 4 ↔ 0 < a - b := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) := by ring
  constructor
  · intro h
    by_contra hle
    have hle' : a - b ≤ 0 := not_lt.1 hle
    have hnn : 0 ≤ (a + b) * (a ^ 2 + b ^ 2) := mul_nonneg (add_nonneg ha hb) (by positivity)
    have : (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hnn
    rw [hfac] at h
    exact absurd h (not_lt.2 this)
  · intro h
    have hapos : 0 < a := by linarith
    have hpos : 0 < (a + b) * (a ^ 2 + b ^ 2) :=
      mul_pos (by linarith) (by positivity)
    rw [hfac]
    exact mul_pos h hpos

/-- The value does not: equal differences, different exchange. -/
theorem value_fourth_not_factor :
    ((2 : K) - 1 = 3 - 2) ∧ ((2 : K) ^ 4 - 1 ^ 4 ≠ 3 ^ 4 - 2 ^ 4) := by
  constructor
  · norm_num
  · norm_num

/-- With a negative level the sign is lost too. -/
theorem sign_fourth_fails_negative : (0 : K) < (-2) ^ 4 - 1 ^ 4 ∧ ¬ ((0 : K) < -2 - 1) := by
  constructor <;> norm_num

end Fourth

/-! ## A reading that loads what it reads -/

section Readout
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Balance at the writer node (level `T1`) and the reader node (level `T2`). -/
def Balanced (gs G1 g G2 R T1 T2 : K) : Prop :=
  gs * (R - T1) = G1 * T1 + g * (T1 - T2) ∧ g * (T1 - T2) = G2 * T2

/-- The readout reading: the writer is solved as if the reader were absent. -/
def ReadoutWriter (gs G1 R T1 : K) : Prop := gs * (R - T1) = G1 * T1

/-- **The readout value is exact iff the reader path carries nothing.** -/
theorem readout_exact_iff {gs G1 g G2 R T1 T2 : K} (hgs : 0 < gs) (hsum : 0 < g + G2) (hR : R ≠ 0) (hbal : Balanced gs G1 g G2 R T1 T2) :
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

/-- The recorded instance: `gs = 1, G1 = 2, g = 1, G2 = 4, R = 15`. -/
theorem recorded_instance :
    Balanced (1 : K) 2 1 4 15 (75 / 19) (15 / 19) ∧ ReadoutWriter (1 : K) 2 15 5 ∧ (75 / 19 : K) ≠ 5 := by
  refine ⟨⟨by norm_num, by norm_num⟩, by unfold ReadoutWriter; norm_num, by norm_num⟩

end Readout

end Gen9Coverage.Quantities
