import Research.TwoBranchMeter.Basic

/-!
# Two-branch meter at rate `1/2`: the self-updating record

* Part 1: the field after `t+1` transitions is obtained from the field after
  `t` transitions, the last reading `s t`, the remaining budget `ρ_t` and the
  new reading `s (t+1)` alone (`mem_field_half_succ_iff`), and `ρ` updates by
  `ρ_{t+1} = ρ_t - (s (t+1) - s t / 2)` (`remainingBudget_succ`).
* Part 2: an abstract record `(σ, Q, r)` with next-step field
  `next (σ, Q, r) s' = {q ∈ Q | (σ+q)/2 ≤ s' ≤ (σ+q)/2 + r q}`. When `r ≥ 0` on
  `Q`, the map `s' ↦ next R s'` determines `Q`, `r` on `Q`, and (if `Q` is
  nonempty) `σ` (`MeterRecord.eq_of_next_eq`).
* Part 3: the record of a history `(s t, field (1/2) s t, q ↦ ρ_t + t q / 2)`
  has `next (s (t+1)) = field (1/2) s (t+1)`.
-/

open Finset

namespace TwoBranchMeter

/-! ## Part 1: self-update -/

/-- `ρ_{t+1} = ρ_t - (s (t+1) - s t / 2)`. -/
theorem remainingBudget_succ (s : ℕ → ℝ) (t : ℕ) :
    remainingBudget s (t + 1) = remainingBudget s t - (s (t + 1) - s t / 2) := by
  unfold remainingBudget
  rw [Finset.sum_range_succ]
  ring

/-- The field after `t+1` transitions, from the field after `t` transitions,
`s t`, `ρ_t` and the new reading `s (t+1)`. -/
theorem mem_field_half_succ_iff (s : ℕ → ℝ) (t : ℕ) (q : ℝ) :
    q ∈ field (1 / 2) s (t + 1) ↔
      q ∈ field (1 / 2) s t ∧ (s t + q) / 2 ≤ s (t + 1) ∧
        s (t + 1) ≤ (s t + q) / 2 + (remainingBudget s t + t * q / 2) := by
  rw [field_half_eq, field_half_eq]
  simp only [Set.mem_setOf_eq, remainingBudget_succ]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have ht := h3 t (Nat.lt_succ_self t)
    refine ⟨⟨h1, h2, fun k hk => h3 k (Nat.lt_succ_of_lt hk), ?_⟩, by linarith, by linarith⟩
    linarith
  · rintro ⟨⟨h1, h2, h3, _⟩, h5, h6⟩
    refine ⟨h1, h2, fun k hk => ?_, by linarith⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact h3 k hk
    · linarith

theorem field_half_succ_eq (s : ℕ → ℝ) (t : ℕ) :
    field (1 / 2) s (t + 1) = {q | q ∈ field (1 / 2) s t ∧ (s t + q) / 2 ≤ s (t + 1) ∧
        s (t + 1) ≤ (s t + q) / 2 + (remainingBudget s t + t * q / 2)} := by
  ext q; exact mem_field_half_succ_iff s t q

/-! ## Part 2: abstract records and minimality -/

/-- An abstract record: last reading `σ`, current field `Q`, slack function `r`. -/
structure MeterRecord where
  σ : ℝ
  Q : Set ℝ
  r : ℝ → ℝ

namespace MeterRecord

/-- The next-step field of a record on a new reading `s'`. -/
def next (R : MeterRecord) (s' : ℝ) : Set ℝ :=
  {q | q ∈ R.Q ∧ (R.σ + q) / 2 ≤ s' ∧ s' ≤ (R.σ + q) / 2 + R.r q}

theorem next_subset (R : MeterRecord) (s' : ℝ) : R.next s' ⊆ R.Q := fun _ h => h.1

/-- With `r ≥ 0` on `Q`, the union over new readings of the next-step fields is `Q`. -/
theorem iUnion_next (R : MeterRecord) (hr : ∀ q ∈ R.Q, 0 ≤ R.r q) :
    ⋃ s', R.next s' = R.Q := by
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s', h⟩; exact h.1
  · intro hq
    exact ⟨(R.σ + q) / 2, hq, le_rfl, by linarith [hr q hq]⟩

variable {R₁ R₂ : MeterRecord}

theorem Q_eq_of_next_eq (hr₁ : ∀ q ∈ R₁.Q, 0 ≤ R₁.r q) (hr₂ : ∀ q ∈ R₂.Q, 0 ≤ R₂.r q)
    (h : ∀ s', R₁.next s' = R₂.next s') : R₁.Q = R₂.Q := by
  rw [← iUnion_next R₁ hr₁, ← iUnion_next R₂ hr₂]
  simp only [h]

/-- One direction of `σ`: if `q₀ ∈ Q₁` with `r₁ q₀ ≥ 0`, then `σ₂ ≤ σ₁`. -/
theorem σ_le_of_next_eq (h : ∀ s', R₁.next s' = R₂.next s') {q₀ : ℝ} (hq : q₀ ∈ R₁.Q)
    (hr : 0 ≤ R₁.r q₀) : R₂.σ ≤ R₁.σ := by
  have hmem : q₀ ∈ R₁.next ((R₁.σ + q₀) / 2) := ⟨hq, le_rfl, by linarith⟩
  rw [h] at hmem
  linarith [hmem.2.1]

theorem σ_eq_of_next_eq (hr₁ : ∀ q ∈ R₁.Q, 0 ≤ R₁.r q) (hr₂ : ∀ q ∈ R₂.Q, 0 ≤ R₂.r q)
    (h : ∀ s', R₁.next s' = R₂.next s') (hne : R₁.Q.Nonempty) : R₁.σ = R₂.σ := by
  obtain ⟨q₀, hq⟩ := hne
  have hq₂ : q₀ ∈ R₂.Q := Q_eq_of_next_eq hr₁ hr₂ h ▸ hq
  exact le_antisymm (σ_le_of_next_eq (fun s' => (h s').symm) hq₂ (hr₂ q₀ hq₂))
    (σ_le_of_next_eq h hq (hr₁ q₀ hq))

/-- One direction of `r`: with equal `σ`, `r₁ q₀ ≤ r₂ q₀` on `Q₁` (when `r₁ q₀ ≥ 0`). -/
theorem r_le_of_next_eq (h : ∀ s', R₁.next s' = R₂.next s') (hσ : R₁.σ = R₂.σ) {q₀ : ℝ}
    (hq : q₀ ∈ R₁.Q) (hr : 0 ≤ R₁.r q₀) : R₁.r q₀ ≤ R₂.r q₀ := by
  have hmem : q₀ ∈ R₁.next ((R₁.σ + q₀) / 2 + R₁.r q₀) := ⟨hq, by linarith, le_rfl⟩
  rw [h] at hmem
  have := hmem.2.2
  rw [← hσ] at this
  linarith

theorem r_eqOn_of_next_eq (hr₁ : ∀ q ∈ R₁.Q, 0 ≤ R₁.r q) (hr₂ : ∀ q ∈ R₂.Q, 0 ≤ R₂.r q)
    (h : ∀ s', R₁.next s' = R₂.next s') : Set.EqOn R₁.r R₂.r R₁.Q := by
  intro q₀ hq
  have hσ := σ_eq_of_next_eq hr₁ hr₂ h ⟨q₀, hq⟩
  have hq₂ : q₀ ∈ R₂.Q := Q_eq_of_next_eq hr₁ hr₂ h ▸ hq
  exact le_antisymm (r_le_of_next_eq h hσ hq (hr₁ q₀ hq))
    (r_le_of_next_eq (fun s' => (h s').symm) hσ.symm hq₂ (hr₂ q₀ hq₂))

/-- Minimality: with nonnegative slack, the next-step map `s' ↦ next R s'`
determines `Q`, `r` on `Q`, and `σ` when `Q` is nonempty. -/
theorem eq_of_next_eq (hr₁ : ∀ q ∈ R₁.Q, 0 ≤ R₁.r q) (hr₂ : ∀ q ∈ R₂.Q, 0 ≤ R₂.r q)
    (h : ∀ s', R₁.next s' = R₂.next s') :
    R₁.Q = R₂.Q ∧ Set.EqOn R₁.r R₂.r R₁.Q ∧ (R₁.Q.Nonempty → R₁.σ = R₂.σ) :=
  ⟨Q_eq_of_next_eq hr₁ hr₂ h, r_eqOn_of_next_eq hr₁ hr₂ h, σ_eq_of_next_eq hr₁ hr₂ h⟩

/-- Converse: records agreeing on `Q`, on `r` over `Q`, and on `σ` have the same
next-step map. Together with `eq_of_next_eq` (for nonempty `Q`) this is an iff. -/
theorem next_eq_of_eq (hQ : R₁.Q = R₂.Q) (hr : Set.EqOn R₁.r R₂.r R₁.Q) (hσ : R₁.σ = R₂.σ)
    (s' : ℝ) : R₁.next s' = R₂.next s' := by
  ext q
  simp only [next, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hq, h1, h2⟩
    exact ⟨hQ ▸ hq, hσ ▸ h1, by rw [← hσ, ← hr hq]; exact h2⟩
  · rintro ⟨hq, h1, h2⟩
    have hq₁ : q ∈ R₁.Q := hQ ▸ hq
    exact ⟨hq₁, hσ ▸ h1, by rw [hσ, hr hq₁]; exact h2⟩

/-- Boundary: when `Q` is empty, `σ` is not determined (any two `σ`). -/
theorem next_empty (σ : ℝ) (r : ℝ → ℝ) (s' : ℝ) : (⟨σ, ∅, r⟩ : MeterRecord).next s' = ∅ := by
  ext q; simp [next]

/-- Boundary: without `r ≥ 0` the map does not determine `Q`: a point with
negative slack never appears in any next-step field. -/
theorem next_neg_slack (σ : ℝ) (s' : ℝ) :
    (⟨σ, {0}, fun _ => -1⟩ : MeterRecord).next s' = (⟨σ, ∅, fun _ => -1⟩ : MeterRecord).next s' := by
  ext q
  simp only [next, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and,
    iff_false, not_and]
  intro _ h1 h2
  linarith

end MeterRecord

/-! ## Part 3: the record of a history -/

/-- The record of readings `s 0, …, s t` at rate `1/2`. -/
noncomputable def historyRecord (s : ℕ → ℝ) (t : ℕ) : MeterRecord :=
  ⟨s t, field (1 / 2) s t, fun q => remainingBudget s t + t * q / 2⟩

theorem historyRecord_r_nonneg (s : ℕ → ℝ) (t : ℕ) :
    ∀ q ∈ (historyRecord s t).Q, 0 ≤ (historyRecord s t).r q := by
  intro q hq
  change q ∈ field (1 / 2) s t at hq
  rw [field_half_eq] at hq
  exact hq.2.2.2

/-- The history's record, fed the next reading, yields the next field. -/
theorem historyRecord_next (s : ℕ → ℝ) (t : ℕ) :
    (historyRecord s t).next (s (t + 1)) = field (1 / 2) s (t + 1) := by
  ext q
  rw [mem_field_half_succ_iff]
  rfl

/-- Two histories (possibly of different lengths) whose records induce the same
next-step map have the same field, the same slack on it, and (if the field is
nonempty) the same last reading. -/
theorem historyRecord_eq_of_next_eq (s₁ s₂ : ℕ → ℝ) (t₁ t₂ : ℕ)
    (h : ∀ s', (historyRecord s₁ t₁).next s' = (historyRecord s₂ t₂).next s') :
    field (1 / 2) s₁ t₁ = field (1 / 2) s₂ t₂ ∧
      (∀ q ∈ field (1 / 2) s₁ t₁,
        remainingBudget s₁ t₁ + t₁ * q / 2 = remainingBudget s₂ t₂ + t₂ * q / 2) ∧
      ((field (1 / 2) s₁ t₁).Nonempty → s₁ t₁ = s₂ t₂) :=
  MeterRecord.eq_of_next_eq (historyRecord_r_nonneg s₁ t₁) (historyRecord_r_nonneg s₂ t₂) h

/-! ## Examples -/

/-- After `(8, 6)` the record is `(6, [0,4], q ↦ 2 + q/2)`; on reading `7` it gives `[2,4]`. -/
example : (historyRecord histHigh 1).next (histHigh 2) = Set.Icc 2 4 := by
  rw [historyRecord_next, field_histHigh_two]

/-- After `(4, 6)` the record is `(6, [0,4], q ↦ q/2)`; on reading `7` it gives `{4}`. -/
example : (historyRecord histLow 1).next (histLow 2) = {4} := by
  rw [historyRecord_next, field_histLow_two]

/-- The two histories `(4,6)` and `(8,6)` have the same field and last reading but
different slack, so their records give different next-step maps (at `s' = 7`). -/
example : (historyRecord histLow 1).next 7 ≠ (historyRecord histHigh 1).next 7 := by
  have h1 := historyRecord_next histLow 1
  have h2 := historyRecord_next histHigh 1
  rw [histLow_two, field_histLow_two] at h1
  rw [histHigh_two, field_histHigh_two] at h2
  rw [h1, h2]
  intro h
  have : (2 : ℝ) ∈ ({4} : Set ℝ) := h ▸ (⟨le_rfl, by norm_num⟩ : (2 : ℝ) ∈ Set.Icc 2 4)
  norm_num at this

end TwoBranchMeter
