import CascadeMemory.Balance.RecordedDifferences.WindowFeasibility
import Cascade.Support
import Cascade.Answer.Field

/-!
# A recorded balance as a family cut out by premises

The bands, the metered balances, the direction of the omitted transfer and the caps are premises on the pairs of a level
and an omitted-outflow sequence. Together they leave the histories of the record (`mem_fam_premises_iff`). When a
history exists, "at least `x` was omitted" is determined to hold over them exactly for `x` up to the window bound
(`determined_omission_iff`), and the exclusion of less than the window bound does not use the caps
(`excludes_less_omission_without_caps`).
-/

set_option autoImplicit false

namespace Cascade.Balance.RecordedDifferences

open Cascade.Support (fam Excludes)
open Cascade.Answer.Field (Determined)

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ} {L U r cap : ℕ → F}

/-- The premises of a recorded balance: the band at a cut, and in an interval the metered balance, the omitted transfer
being outward, and its cap. The store is single and the clock common. -/
inductive Premise
  | band (i : ℕ)
  | balance (i : ℕ)
  | outward (i : ℕ)
  | capacity (i : ℕ)

/-- What a premise says of the levels `p.1` and omitted outflows `p.2`. -/
def Premise.Holds (m : ℕ) (L U r cap : ℕ → F) : Premise → (ℕ → F) × (ℕ → F) → Prop
  | band i, p => i ≤ m → L i ≤ p.1 i ∧ p.1 i ≤ U i
  | balance i, p => 1 ≤ i → i ≤ m → r i = p.1 i - p.1 (i - 1) + p.2 i
  | outward i, p => 1 ≤ i → i ≤ m → 0 ≤ p.2 i
  | capacity i, p => 1 ≤ i → i ≤ m → p.2 i ≤ cap i

omit [IsStrictOrderedRing F] in
theorem mem_fam_premises_iff {p : (ℕ → F) × (ℕ → F)} :
    p ∈ fam Set.univ (Premise.Holds m L U r cap) Set.univ ↔ IsHistory m L U r cap p.1 p.2 := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨fun i => h (.band i) trivial, fun i h1 h2 =>
      ⟨h (.outward i) trivial h1 h2, h (.capacity i) trivial h1 h2, h (.balance i) trivial h1 h2⟩⟩
  · rintro H
    refine ⟨trivial, fun q _ => ?_⟩
    cases q with
    | band i => exact H.band i
    | balance i => exact fun h1 h2 => (H.step i h1 h2).2.2
    | outward i => exact fun h1 h2 => (H.step i h1 h2).1
    | capacity i => exact fun h1 h2 => (H.step i h1 h2).2.1

theorem determined_omission_iff (hfeas : ∃ s h : ℕ → F, IsHistory m L U r cap s h) (x : F) :
    Determined (fam Set.univ (Premise.Holds m L U r cap) Set.univ) (fun p => x ≤ R p.2 0 m) True ↔
      x ≤ omittedBound m L U r := by
  obtain ⟨⟨s, h, H, e⟩, low⟩ := isLeast_omitted hfeas
  constructor
  · rintro ⟨-, hx⟩
    exact e ▸ of_eq_true (hx (s, h) (mem_fam_premises_iff.2 H))
  · intro hx
    exact ⟨⟨(s, h), mem_fam_premises_iff.2 H⟩, fun p hp =>
      eq_true (hx.trans (low ⟨_, _, mem_fam_premises_iff.1 hp, rfl⟩))⟩

theorem excludes_less_omission_without_caps :
    Excludes Set.univ (Premise.Holds m L U r cap) (fun p => R p.2 0 m)
      (Set.Iio (omittedBound m L U r))
      {q | ∀ i, q ≠ .capacity i} := by
  rintro ⟨s, h⟩ ⟨-, H⟩ hx
  have H' : IsHistory m L U r h s h := (mem_fam_premises_iff (p := (s, h))).1 ⟨trivial, fun q _ => by
    cases q with
    | capacity i => exact fun _ _ => le_rfl
    | band i => exact H (.band i) (by simp)
    | balance i => exact H (.balance i) (by simp)
    | outward i => exact H (.outward i) (by simp)⟩
  exact absurd ((isLeast_omitted ⟨s, h, H'⟩).2 ⟨s, h, H', rfl⟩) (not_le.2 (Set.mem_Iio.1 hx))

end Cascade.Balance.RecordedDifferences
