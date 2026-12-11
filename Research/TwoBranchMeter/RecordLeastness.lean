import Research.TwoBranchMeter.Basic

/-!
# The date `t` is not part of the least record when the field is degenerate

Claim under review: at rate `1/2`, the least record that determines the field after
every finite continuation is `(t, s_t, Q_t, r)` with `r q = ρ_t + t q / 2`.

Witness: prepending a zero reading to any history that starts at `0` changes the
date `t` (and the function `r` off the field) but never changes any future field.
Concretely `(0, 1)` at `t = 1` and `(0, 0, 1)` at `t = 2` both have field `{0}`,
current reading `1` and unspent budget `3` at `q = 0`, yet `r` is `3 + q/2`
versus `3 + q`. No continuation separates them.
-/

open Finset

namespace TwoBranchMeter

/-- Prepend a reading `0`. -/
def consZero (s : ℕ → ℝ) : ℕ → ℝ := fun k => if k = 0 then 0 else s (k - 1)

theorem consZero_succ (s : ℕ → ℝ) (k : ℕ) : consZero s (k + 1) = s k := by
  simp [consZero]

/-- If a history starts at reading `0`, prepending another `0` reading shifts the date by
one and leaves every field unchanged, at every rate. -/
theorem field_consZero (a : ℝ) (s : ℕ → ℝ) (hs : s 0 = 0) (t : ℕ) :
    field a (consZero s) (t + 1) = field a s t := by
  ext q
  simp only [field, Set.mem_setOf_eq, consistent_iff]
  have h0 : consZero s 0 = 0 := by simp [consZero]
  have hf : ∀ k, forcedInput a q (consZero s) (k + 1) = forcedInput a q s k := by
    intro k; unfold forcedInput; rw [consZero_succ, consZero_succ]
  have hf0 : forcedInput a q (consZero s) 0 = (1 - a) * (-q) := by
    unfold forcedInput; rw [consZero_succ, h0, hs]; ring
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hq : q = 0 := by rw [h0] at h2; linarith
    subst hq
    refine ⟨le_rfl, by rw [hs], fun k hk => ?_, ?_⟩
    · rw [← hf]; exact h3 (k + 1) (by omega)
    · rw [Finset.sum_range_succ', hf0] at h4
      simp only [hf, neg_zero, mul_zero, add_zero] at h4
      exact h4
  · rintro ⟨h1, h2, h3, h4⟩
    have hq : q = 0 := by rw [hs] at h2; linarith
    subst hq
    refine ⟨le_rfl, by rw [h0], fun k hk => ?_, ?_⟩
    · cases k with
      | zero => rw [hf0]; simp
      | succ k => rw [hf]; exact h3 k (by omega)
    · rw [Finset.sum_range_succ', hf0]
      simp only [hf, neg_zero, mul_zero, add_zero]
      exact h4

/-- Any continuation `c` of the history `(0, 1)`. -/
def histA (c : ℕ → ℝ) : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then 1 else c (k - 2)

theorem histA_zero (c : ℕ → ℝ) : histA c 0 = 0 := by simp [histA]
theorem histA_one (c : ℕ → ℝ) : histA c 1 = 1 := by simp [histA]

/-- The same continuation `c` of the history `(0, 0, 1)`. -/
def histB (c : ℕ → ℝ) : ℕ → ℝ := consZero (histA c)

theorem histB_two (c : ℕ → ℝ) : histB c 2 = 1 := by simp [histB, consZero, histA]

/-- Both histories have field `{0}` now (`t = 1` for A, `t = 2` for B). -/
theorem field_histA_one (c : ℕ → ℝ) : field (1 / 2) (histA c) 1 = {0} := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, remainingBudget, Nat.lt_one_iff,
    forall_eq, Finset.sum_range_one, histA_zero, histA_one, Nat.cast_one, zero_add]
  constructor
  · rintro ⟨h1, h2, _, _⟩; linarith
  · rintro rfl; norm_num

theorem field_histB_two (c : ℕ → ℝ) : field (1 / 2) (histB c) 2 = {0} := by
  rw [histB, field_consZero _ _ (histA_zero c), field_histA_one]

/-- The current readings agree. -/
theorem current_reading_eq (c : ℕ → ℝ) : histA c 1 = histB c 2 := by
  rw [histA_one, histB_two]

/-- `ρ_1 = 3` for A and `ρ_2 = 3` for B: so `r_A q = 3 + q/2`, `r_B q = 3 + q`,
equal at the only consistent `q = 0` and different everywhere else. -/
theorem remainingBudget_A (c : ℕ → ℝ) : remainingBudget (histA c) 1 = 3 := by
  simp [remainingBudget, histA]; norm_num

theorem remainingBudget_B (c : ℕ → ℝ) : remainingBudget (histB c) 2 = 3 := by
  simp [remainingBudget, histB, consZero, histA, Finset.sum_range_succ]; norm_num

theorem records_differ_off_field :
    remainingBudget (histA 0) 1 + (1 : ℕ) * (1 : ℝ) / 2 ≠
      remainingBudget (histB 0) 2 + (2 : ℕ) * (1 : ℝ) / 2 := by
  rw [remainingBudget_A, remainingBudget_B]; norm_num

/-- No finite continuation separates the two histories: after the same `n` further
readings `c 0, …, c (n-1)` the fields agree, at every rate. -/
theorem fields_agree_after_continuation (a : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    field a (histA c) (1 + n) = field a (histB c) (2 + n) := by
  rw [histB, show 2 + n = (1 + n) + 1 by omega, field_consZero _ _ (histA_zero c)]

/-- An inconsistent history: `(0, 10)` and `(0, 20)` at `t = 1` both have empty field,
different current readings, and every continuation of either has empty field. -/
theorem field_empty_ten : field (1 / 2) (fun k => if k = 0 then 0 else 10) 1 = ∅ := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, remainingBudget,
    Finset.sum_range_one]
  rintro ⟨h1, h2, _, h4⟩
  simp at h2 h4
  norm_num at h4
  linarith

theorem field_empty_twenty : field (1 / 2) (fun k => if k = 0 then 0 else 20) 1 = ∅ := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, remainingBudget,
    Finset.sum_range_one]
  rintro ⟨h1, h2, _, h4⟩
  simp at h2 h4
  norm_num at h4
  linarith

theorem field_empty_forever {a : ℝ} {s : ℕ → ℝ} {t : ℕ} (h : field a s t = ∅) (n : ℕ) :
    field a s (t + n) = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  have : q ∈ field a s t := Consistent.mono (Nat.le_add_right t n) hq
  rw [h] at this; exact this

end TwoBranchMeter
