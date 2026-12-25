import CascadeMemory.Balance.RecordedDifferences.ContributorCounts

/-!
# The least omission when storage is bounded in rate

A store's level is bounded at the cuts and its gain over interval `i` lies between `ρ i` and `σ i`. When a history
exists, the least omitted outflow is the total of the excesses `r i - σ i` that are positive, plus the window bound
for the record with those excesses taken off (`isLeast_omitted_of_gains`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem isLeast_omitted_of_gains {m : ℕ} {L U r cap ρ σ : ℕ → F}
    (hfeas : ∃ s h : ℕ → F, IsHistory m L U r cap s h ∧
      ∀ i, 1 ≤ i → i ≤ m → ρ i ≤ s i - s (i - 1) ∧ s i - s (i - 1) ≤ σ i) :
    IsLeast {x | ∃ s h : ℕ → F, (IsHistory m L U r cap s h ∧
      ∀ i, 1 ≤ i → i ≤ m → ρ i ≤ s i - s (i - 1) ∧ s i - s (i - 1) ≤ σ i) ∧ x = R h 0 m}
      (R (fun i => max 0 (r i - σ i)) 0 m + omittedBound m L U fun i => r i - max 0 (r i - σ i)) := by
  set e : ℕ → F := fun i => max 0 (r i - σ i)
  have key : ∀ s h : ℕ → F, (IsHistory m L U r cap s h ∧
      ∀ i, 1 ≤ i → i ≤ m → ρ i ≤ s i - s (i - 1) ∧ s i - s (i - 1) ≤ σ i) ↔
      IsHistory m L U (fun i => r i - e i) (fun i => min (cap i) (r i - ρ i) - e i) s fun i => h i - e i := by
    intro s h
    rw [← isHistory_and_le_iff (cap := fun i => min (cap i) (r i - ρ i)) fun i _ _ => le_max_left _ _]
    constructor
    · rintro ⟨H, g⟩
      refine ⟨⟨H.band, fun i h1 h2 => ?_⟩, fun i h1 h2 => max_le (H.step i h1 h2).1 ?_⟩ <;>
        obtain ⟨p, q, t⟩ := H.step i h1 h2 <;> have := g i h1 h2
      · exact ⟨p, le_min q (by linarith), t⟩
      · linarith
    · rintro ⟨H, g⟩
      refine ⟨⟨H.band, fun i h1 h2 => ?_⟩, fun i h1 h2 => ?_⟩ <;>
        obtain ⟨p, q, t⟩ := H.step i h1 h2 <;> have := max_le_iff.1 (g i h1 h2) <;>
        have := le_min_iff.1 q
      · exact ⟨p, this.1, t⟩
      · constructor <;> linarith
  have total : ∀ h : ℕ → F, R (fun i => h i - e i) 0 m = R h 0 m - R e 0 m := fun h => sum_sub_distrib _ _
  obtain ⟨s, h, H⟩ := hfeas
  obtain ⟨⟨s', h', H', e'⟩, low⟩ := isLeast_omitted ⟨s, _, (key s h).1 H⟩
  refine ⟨⟨s', fun i => h' i + e i, (key _ _).2 (by simpa using H'), ?_⟩, ?_⟩
  · rw [e']; exact (add_comm _ _).trans sum_add_distrib.symm
  · rintro x ⟨s, h, H, rfl⟩
    have := low ⟨s, _, (key s h).1 H, rfl⟩
    rw [total] at this
    linarith

end Cascade.Balance.RecordedDifferences
