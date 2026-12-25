import CascadeMemory.Balance.Meter.RateAccumulation

/-!
# The meter read through a coarser vocabulary

At rate `1/2`, reading only whether the meter shows `4`, two histories can have the same field now and after every next
reading, and different fields two readings on (`coarse_next_fields_insufficient`): one reading of `4`, and two.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.Meter

/-- The constants consistent with coarse readings `y 0, …, y t`: some exact readings that `ρ` reports as `y`
leave them possible. -/
def coarseField {Y : Type*} (ρ : ℝ → Y) (a : ℝ) (y : ℕ → Y) (t : ℕ) : Set ℝ :=
  {q | ∃ s : ℕ → ℝ, (∀ k ≤ t, ρ (s k) = y k) ∧ q ∈ field a s t}

theorem field_congr {a : ℝ} {s s' : ℕ → ℝ} {t : ℕ} (h : ∀ k ≤ t, s k = s' k) :
    field a s t = field a s' t := by
  have key : ∀ {s s' : ℕ → ℝ}, (∀ k ≤ t, s k = s' k) → field a s t ⊆ field a s' t := by
    rintro s s' h q ⟨hq, b, u, hb, hu, hB, hs, hr⟩
    exact ⟨hq, b, u, hb, hu, hB, fun k hk => h k hk ▸ hs k hk, hr⟩
  exact (key h).antisymm (key fun k hk => (h k hk).symm)

private theorem coarse_all {y : ℕ → Prop} {t : ℕ} (h : ∀ k ≤ t, y k) :
    coarseField (fun x : ℝ => x = 4) (1 / 2) y t = field (1 / 2) (fun _ => 4) t := by
  ext q
  constructor
  · rintro ⟨s, hs, hq⟩
    rwa [field_congr fun k hk => (hs k hk).mpr (h k hk)] at hq
  · exact fun hq => ⟨_, fun k hk => (eq_true (rfl : (4 : ℝ) = 4)).trans (eq_true (h k hk)).symm, hq⟩

private theorem coarse_leave {y : ℕ → Prop} {m : ℕ} (hm : m ≤ 1) (h : ∀ k ≤ m, y k)
    (hn : ¬ y (m + 1)) : coarseField (fun x : ℝ => x = 4) (1 / 2) y (m + 1) = Set.Icc 0 4 := by
  ext q
  constructor
  · rintro ⟨s, hs, hq⟩
    have h0 : s 0 = 4 := (hs 0 (Nat.zero_le _)).mpr (h 0 (Nat.zero_le _))
    have := (consistent_iff _ _ _ _).1 hq
    exact ⟨this.1, h0 ▸ this.2.1⟩
  · rintro ⟨h0, h4⟩
    -- take the least next reading, or any input at all when the branch is already spent
    obtain ⟨v, hv0, hv1, hv⟩ : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ (4 + q) / 2 + v ≠ 4 := by
      rcases h4.lt_or_eq with h | rfl
      · exact ⟨0, le_rfl, by norm_num, by intro e; linarith⟩
      · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
    refine ⟨fun k => if k ≤ m then 4 else (4 + q) / 2 + v, fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk | rfl
      · simp [show k ≤ m by omega, h k (by omega)]
      · simp [hv, hn]
    · refine (consistent_iff _ _ _ _).2 ⟨h0, by simpa using h4, fun k hk => ?_, ?_⟩
      · unfold forcedInput
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · simp only [show k ≤ m by omega, show k + 1 ≤ m by omega, if_true]; linarith
        · simp only [le_refl, if_true, show ¬ k + 1 ≤ k by omega, if_false]; linarith
      · interval_cases m
        · simp [forcedInput]; linarith
        · simp [Finset.sum_range_succ, forcedInput]; linarith

theorem coarse_next_fields_insufficient :
    let F : (ℕ → Prop) → ℕ → Set ℝ := coarseField (fun x : ℝ => x = 4) (1 / 2)
    let h : ℕ → (ℕ → Prop) → ℕ → Prop := fun m z k => k ≤ m ∨ z (k - m - 1)
    (∀ z, F (h 0 z) 0 = F (h 1 z) 1) ∧ (∀ z, F (h 0 z) 1 = F (h 1 z) 2) ∧
      ∃ z, F (h 0 z) 2 ≠ F (h 1 z) 3 := by
  intro F h
  have c1 : field (1 / 2) (fun _ => (4 : ℝ)) 1 = Set.Icc 0 4 := by
    rw [field_const_eq_Icc (by norm_num) 4 le_rfl]; norm_num
  have c2 : field (1 / 2) (fun _ => (4 : ℝ)) 2 = Set.Icc 0 4 := by
    rw [field_const_eq_Icc (by norm_num) 4 (by norm_num)]; norm_num
  have c0 : field (1 / 2) (fun _ => (4 : ℝ)) 0 = Set.Icc 0 4 := by
    ext q; rw [field_half_eq]; simp [remainingBudget]
  refine ⟨fun z => ?_, fun z => ?_, fun _ => True, ?_⟩
  · simp only [F]
    rw [coarse_all (fun k hk => Or.inl hk), coarse_all (fun k hk => Or.inl hk), c0, c1]
  · simp only [F]
    by_cases hz : z 0
    · rw [coarse_all, coarse_all, c1, c2]
      · intro k hk
        rcases Nat.lt_or_ge k 2 with h' | h'
        · exact Or.inl (by omega)
        · obtain rfl : k = 2 := by omega
          exact Or.inr hz
      · intro k hk
        rcases Nat.lt_or_ge k 1 with h' | h'
        · exact Or.inl (by omega)
        · obtain rfl : k = 1 := by omega
          exact Or.inr hz
    · rw [coarse_leave (m := 0) (by omega) (fun k hk => Or.inl hk) (by simpa [h] using hz),
        coarse_leave (m := 1) le_rfl (fun k hk => Or.inl hk) (by simpa [h] using hz)]
  · simp only [F]
    rw [coarse_all (fun _ _ => Or.inr trivial), coarse_all (fun _ _ => Or.inr trivial), c2,
      field_const_eq_Icc (by norm_num) 4 (by norm_num)]
    intro e
    have : (0 : ℝ) ∈ Set.Icc (max 0 (4 - 4 / ((1 - 1 / 2) * ((3 : ℕ) : ℝ)))) 4 :=
      e ▸ (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 4)
    have := (le_max_right _ _).trans this.1
    norm_num at this

end Cascade.Balance.Meter
