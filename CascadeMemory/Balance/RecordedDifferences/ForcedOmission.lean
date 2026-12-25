import CascadeMemory.Balance.RecordedDifferences.UncappedOmission

/-!
# Omissions forced by a record

With nonnegative caps every record is of one of four kinds.
* It has no history whatever the outflow (`exists_uncapped_iff`).
* It has one without caps and none under them, so the surplus of some window exceeds its caps
  (`window_feasibility`).
* It has one and some window has a positive surplus: every history omits something, at least the surplus within that
  window (`IsHistory.surplus_le`).
* It has one and no window has a positive surplus: some history omits nothing (`exists_history_omitting_nothing_iff`).

In `Examples.FourIntervals.isGreatest_repeated_share`, with two branches of cap `1/3`, the greatest share that some
branch is certain to pass in both middle intervals is `1/6`.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

theorem exists_history_omitting_nothing_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ}
    {L U r cap : ℕ → F} (hfeas : ∃ s h : ℕ → F, IsHistory m L U r cap s h) :
    (∃ s h : ℕ → F, IsHistory m L U r cap s h ∧ ∀ i ∈ Ioc 0 m, h i = 0) ↔
      ∀ a b, a < b → b ≤ m → R r a b + L a - U b ≤ 0 := by
  constructor
  · rintro ⟨s, h, H, h0⟩ a b hab hb
    exact (H.omitted_lower.2 a b hab hb).trans (sum_eq_zero h0).le
  · intro hw
    obtain ⟨⟨s, h, H, e⟩, -⟩ := isLeast_omitted hfeas
    have nn : ∀ i ∈ Ioc 0 m, 0 ≤ h i := fun i hi => (H.step i (mem_Ioc.1 hi).1 (mem_Ioc.1 hi).2).1
    exact ⟨s, h, H, (sum_eq_zero_iff_of_nonneg nn).1
      (le_antisymm (e.symm.trans_le (omittedBound_le_iff.2 ⟨le_rfl, hw⟩)) (sum_nonneg nn))⟩

namespace Examples.FourIntervals

theorem isGreatest_repeated_share :
    IsGreatest {y : ℚ | ∀ s h x, BranchHistory 4 2 La Ua r (fun _ => 0) (fun _ => 1 / 3) s h x →
      ∃ j, y ≤ x 2 j ∧ y ≤ x 3 j} (1 / 6) ∧
    ∃ s h x, BranchHistory 4 2 La Ua r (fun _ => 0) (fun _ => 1 / 3) s h x ∧
      ∀ j, x 2 j = 1 / 4 ∧ x 3 j = 1 / 4 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s h x H
    have e := (fixed_start_located H.1).2.1
    obtain ⟨⟨b2, s2⟩, -⟩ := H.2 2 (by decide)
    obtain ⟨⟨b3, s3⟩, -⟩ := H.2 3 (by decide)
    rw [Fin.sum_univ_two] at s2 s3
    have := b2 0; have := b2 1; have := b3 0; have := b3 1
    rcases le_total (1 / 2) (x 2 0 + x 3 0) with h' | h'
    · exact ⟨0, by linarith, by linarith⟩
    · exact ⟨1, by linarith, by linarith⟩
  · intro y hy
    obtain ⟨j, h2, h3⟩ := hy (fun i => if i = 0 then 1 else if i = 2 then 3 / 2 else if i = 3 then 3 else 0)
      (fun i => if i = 2 ∨ i = 3 then 1 / 2 else 0)
      (fun i j => if i = 2 then ![1 / 3, 1 / 6] j else if i = 3 then ![1 / 6, 1 / 3] j else 0)
      ⟨⟨fun i hi => by interval_cases i <;> norm_num [La, Ua],
        fun i h1 hi => by interval_cases i <;> norm_num [r]⟩, fun i hi => by
          obtain ⟨h1, hi⟩ := mem_Ioc.1 hi
          interval_cases i <;> refine ⟨⟨fun j => ?_, ?_⟩, fun j h => h.le⟩ <;>
            first | (fin_cases j <;> norm_num) | norm_num [Fin.sum_univ_two]⟩
    fin_cases j
    · simpa using h3
    · simpa using h2
  · refine ⟨fun i => if i = 0 then 1 else if i = 2 then 3 / 2 else if i = 3 then 3 else 0,
      fun i => if i = 2 ∨ i = 3 then 1 / 2 else 0, fun i _ => if i = 2 ∨ i = 3 then 1 / 4 else 0,
      ⟨⟨fun i hi => by interval_cases i <;> norm_num [La, Ua],
        fun i h1 hi => by interval_cases i <;> norm_num [r]⟩, fun i hi => ?_⟩, fun j => by norm_num⟩
    obtain ⟨h1, hi⟩ := mem_Ioc.1 hi
    interval_cases i <;> refine ⟨⟨fun j => ?_, ?_⟩, fun j h => h.le⟩ <;> norm_num

end Examples.FourIntervals

end Cascade.Balance.RecordedDifferences
