import CascadeMemory.Balance.Meter.Basic

/-!
# Records realized by the rate-`1/2` meter

A nonempty field is an interval cut out by the date, the unspent budget and its greatest point (`field_half_eq_Icc`).
The quadruples of date `t`, last reading `σ`, unspent budget `ρ` at the constant `0` and greatest constant `M` that
histories with a nonempty field realize are listed by inequalities (`exists_history_iff`), in which
`4 - (ρ + t * M / 2)` is what the inputs have spent if the constant is `M`.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.Meter

theorem exists_isGreatest_field_half {s : ℕ → ℝ} {t : ℕ} (hne : (field (1 / 2) s t).Nonempty) :
    ∃ M, IsGreatest (field (1 / 2) s t) M := by
  have h := field_half_eq s t
  have hb : BddAbove (field (1 / 2) s t) := ⟨s 0, fun q hq => by rw [h] at hq; exact hq.2.1⟩
  refine ⟨sSup (field (1 / 2) s t), ?_, fun q hq => le_csSup hb hq⟩
  obtain ⟨p, hp⟩ := hne
  have hpM := le_csSup hb hp
  have hp' := hp
  rw [h] at hp'
  have hle : ∀ x, (∀ q ∈ field (1 / 2) s t, q ≤ x) → sSup (field (1 / 2) s t) ≤ x :=
    fun x hx => csSup_le ⟨p, hp⟩ hx
  have hM : sSup (field (1 / 2) s t) ∈ {q | 0 ≤ q ∧ q ≤ s 0 ∧ (∀ k < t, q ≤ 2 * s (k + 1) - s k) ∧
      0 ≤ remainingBudget s t + t * q / 2} := by
    refine ⟨hp'.1.trans hpM, hle _ fun q hq => ?_, fun k hk => hle _ fun q hq => ?_, ?_⟩
    · rw [h] at hq; exact hq.2.1
    · rw [h] at hq; exact hq.2.2.1 k hk
    · have := mul_le_mul_of_nonneg_left hpM (Nat.cast_nonneg (α := ℝ) t)
      linarith [hp'.2.2.2]
  exact h.symm ▸ hM

theorem field_half_eq_Icc {s : ℕ → ℝ} {t : ℕ} {M : ℝ} (hM : IsGreatest (field (1 / 2) s t) M) :
    field (1 / 2) s t = Set.Icc (max 0 (-2 * remainingBudget s t / t)) M := by
  have hM' := hM.1
  rw [field_half_eq] at hM'
  have key : ∀ q, -2 * remainingBudget s t / t ≤ q ∨ t = 0 ↔ 0 ≤ remainingBudget s t + t * q / 2 := by
    intro q
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [remainingBudget]
    · rw [or_iff_left ht.ne', div_le_iff₀ (by exact_mod_cast ht)]
      constructor <;> intro h <;> linarith
  ext q
  constructor
  · intro hq
    have hq' := hq
    rw [field_half_eq] at hq'
    refine ⟨max_le hq'.1 ?_, hM.2 hq⟩
    rcases (key q).2 hq'.2.2.2 with h | rfl
    · exact h
    · simpa using hq'.1
  · rintro ⟨h1, h2⟩
    rw [field_half_eq]
    exact ⟨(le_max_left _ _).trans h1, h2.trans hM'.2.1, fun k hk => h2.trans (hM'.2.2.1 k hk),
      (key q).1 (Or.inl ((le_max_right _ _).trans h1))⟩

theorem exists_history_iff (t : ℕ) (σ ρ M : ℝ) :
    (∃ s, s t = σ ∧ remainingBudget s t = ρ ∧ IsGreatest (field (1 / 2) s t) M) ↔
      0 ≤ M ∧ 0 ≤ ρ + t * M / 2 ∧ ρ + t * M / 2 ≤ 4 ∧
        2 * (4 - (ρ + t * M / 2)) ≤ 2 ^ t * (σ - M) ∧
        (t = 0 → ρ = 4 ∧ σ = M) ∧
        (t = 1 → ρ + t * M / 2 = 4 ∨ σ - M = 4 - (ρ + t * M / 2)) := by
  constructor
  · rintro ⟨s, rfl, rfl, hM, hmax⟩
    have hM' := hM
    rw [field_half_eq] at hM'
    obtain ⟨h0, h1, h2, h3⟩ := hM'
    have hU : ∀ n, 4 - (remainingBudget s n + n * M / 2) = ∑ k ∈ range n, forcedInput (1 / 2) M s k := by
      intro n; rw [remainingBudget_add, sub_sub_cancel]
    have hu : ∀ k < t, 0 ≤ forcedInput (1 / 2) M s k := ((consistent_iff _ _ _ _).1 hM).2.2.1
    have hpos := Finset.sum_nonneg fun k hk => hu k (Finset.mem_range.1 hk)
    refine ⟨h0, h3, by linarith [hU t], ?_, ?_, ?_⟩
    · rw [hU]
      have : ∀ n ≤ t, 2 * ∑ k ∈ range n, forcedInput (1 / 2) M s k ≤ 2 ^ n * (s n - M) := by
        intro n
        induction n with
        | zero => intro _; simpa using h1
        | succ n ih =>
          intro hn
          have hn' := hu n hn
          have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          have e : 2 ^ (n + 1) * (s (n + 1) - M) =
              2 ^ n * (s n - M) + 2 * (2 ^ n * forcedInput (1 / 2) M s n) := by
            unfold forcedInput; ring
          rw [Finset.sum_range_succ, e]
          nlinarith [ih (by omega)]
      exact this t le_rfl
    · rintro rfl
      refine ⟨by simp [remainingBudget], le_antisymm (hmax ?_) h1⟩
      rw [field_half_eq]
      exact ⟨h0.trans h1, le_rfl, by simp, by simp [remainingBudget]⟩
    · rintro rfl
      have hm : min (s 0) (2 * s 1 - s 0) ≤ M := by
        have hle : M ≤ min (s 0) (2 * s 1 - s 0) := le_min h1 (h2 0 one_pos)
        refine hmax ?_
        rw [field_half_eq]
        refine ⟨h0.trans hle, min_le_left _ _, fun k hk => ?_, ?_⟩
        · obtain rfl : k = 0 := by omega
          exact min_le_right _ _
        · push_cast at h3 ⊢; linarith
      have e : remainingBudget s 1 = 4 - (s 1 - s 0 / 2) := by simp [remainingBudget]
      have h20 := h2 0 one_pos
      simp only [zero_add] at h20
      rw [e]; push_cast
      rcases min_le_iff.1 hm with h | h
      · right; linarith
      · left; linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    -- spend everything at the first step, then decay
    let s : ℕ → ℝ := fun k => if k = 0 then M + 2 ^ t * (σ - M) - 2 * (4 - (ρ + t * M / 2))
      else M + 2 ^ t * (σ - M) / 2 ^ k
    have hs0 : s 0 = M + 2 ^ t * (σ - M) - 2 * (4 - (ρ + t * M / 2)) := rfl
    have hsk : ∀ k, s (k + 1) = M + 2 ^ t * (σ - M) / 2 ^ (k + 1) := fun k => rfl
    have hf0 : 2 * s 1 - s 0 = M + 2 * (4 - (ρ + t * M / 2)) := by rw [hsk 0, hs0]; ring
    have hfk : ∀ k, 2 * s (k + 1 + 1) - s (k + 1) = M := by
      intro k; rw [hsk, hsk, pow_succ (2 : ℝ) (k + 1)]; field_simp; ring
    have hst : s t = σ := by
      cases t with
      | zero =>
        obtain ⟨rfl, rfl⟩ := h4 rfl
        rw [hs0]; simp
      | succ t => rw [hsk]; field_simp; ring
    have hρ : remainingBudget s t = ρ := by
      have e : ∑ k ∈ range t, (s (k + 1) - s k / 2) =
          ∑ k ∈ range t, (M / 2 + if k = 0 then 4 - (ρ + t * M / 2) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        cases k with
        | zero => simp only [zero_add, if_true]; linarith
        | succ k => rw [if_neg (Nat.succ_ne_zero k)]; linarith [hfk k]
      rw [remainingBudget, e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.sum_ite_eq']
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [(h4 rfl).1]
      · rw [if_pos (Finset.mem_range.2 ht)]; ring
    refine ⟨s, hst, hρ, ?_, fun q hq => ?_⟩
    · rw [field_half_eq, hρ]
      refine ⟨h0, by rw [hs0]; linarith, fun k _ => ?_, h1⟩
      cases k with
      | zero => rw [hf0]; linarith
      | succ k => exact (hfk k).ge
    · rw [field_half_eq] at hq
      obtain ⟨-, q1, q2, -⟩ := hq
      rcases t with _ | _ | t
      · rw [← (h4 rfl).2, ← hst]; exact q1
      · have q3 := q2 0 (by omega)
        rw [zero_add, hf0] at q3
        rcases h5 rfl with h | h
        · linarith
        · rw [hs0] at q1; norm_num at q1 h ⊢; linarith
      · exact (q2 1 (by omega)).trans (hfk 0).le

end Cascade.Balance.Meter
