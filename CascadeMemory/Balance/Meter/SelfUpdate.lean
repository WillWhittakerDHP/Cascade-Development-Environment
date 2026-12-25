import CascadeMemory.Balance.Meter.Basic

/-!
# Two-branch meter at rate `1/2`: the self-updating record

* The field after `t+1` transitions is obtained from the field after
  `t` transitions, the last reading `s t`, the remaining budget `ρ_t` and the
  new reading `s (t+1)` alone (`mem_field_half_succ_iff`), and `ρ` updates by
  `ρ_{t+1} = ρ_t - (s (t+1) - s t / 2)` (`remainingBudget_succ`).
* An abstract record `(σ, Q, r)` with next-step field
  `next (σ, Q, r) s' = {q ∈ Q | (σ+q)/2 ≤ s' ≤ (σ+q)/2 + r q}`. When `r ≥ 0` on
  `Q`, the map `s' ↦ next R s'` determines `Q`, `r` on `Q`, and (if `Q` is
  nonempty) `σ` (`MeterRecord.eq_of_next_eq`). It does not determine `σ` when `Q` is empty
  (`MeterRecord.next_empty`), nor `Q` when `r` can be negative (`MeterRecord.next_neg_slack`).
* The record of a history `(s t, field (1/2) s t, q ↦ ρ_t + t q / 2)`
  has `next (s (t+1)) = field (1/2) s (t+1)` (`historyRecord_next`).
-/

open Finset

namespace Cascade.Balance.Meter

/-! ## Self-update -/

theorem remainingBudget_succ (s : ℕ → ℝ) (t : ℕ) :
    remainingBudget s (t + 1) = remainingBudget s t - (s (t + 1) - s t / 2) := by
  unfold remainingBudget
  rw [Finset.sum_range_succ]
  ring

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

/-! ## Abstract records and what the next-step map determines -/

/-- An abstract record: last reading `σ`, current field `Q`, slack function `r`. -/
structure MeterRecord where
  σ : ℝ
  Q : Set ℝ
  r : ℝ → ℝ

namespace MeterRecord

/-- The next-step field of a record on a new reading `s'`. -/
def next (R : MeterRecord) (s' : ℝ) : Set ℝ :=
  {q | q ∈ R.Q ∧ (R.σ + q) / 2 ≤ s' ∧ s' ≤ (R.σ + q) / 2 + R.r q}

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

theorem eq_of_next_eq (hr₁ : ∀ q ∈ R₁.Q, 0 ≤ R₁.r q) (hr₂ : ∀ q ∈ R₂.Q, 0 ≤ R₂.r q)
    (h : ∀ s', R₁.next s' = R₂.next s') :
    R₁.Q = R₂.Q ∧ Set.EqOn R₁.r R₂.r R₁.Q ∧ (R₁.Q.Nonempty → R₁.σ = R₂.σ) :=
  ⟨Q_eq_of_next_eq hr₁ hr₂ h, r_eqOn_of_next_eq hr₁ hr₂ h, σ_eq_of_next_eq hr₁ hr₂ h⟩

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

theorem next_empty (σ : ℝ) (r : ℝ → ℝ) (s' : ℝ) : (⟨σ, ∅, r⟩ : MeterRecord).next s' = ∅ := by
  ext q; simp [next]

theorem next_neg_slack (σ : ℝ) (s' : ℝ) :
    (⟨σ, {0}, fun _ => -1⟩ : MeterRecord).next s' = (⟨σ, ∅, fun _ => -1⟩ : MeterRecord).next s' := by
  ext q
  simp only [next, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and,
    iff_false, not_and]
  intro _ h1 h2
  linarith

end MeterRecord

/-! ## The record of a history -/

/-- The record of readings `s 0, …, s t` at rate `1/2`. -/
noncomputable def historyRecord (s : ℕ → ℝ) (t : ℕ) : MeterRecord :=
  ⟨s t, field (1 / 2) s t, fun q => remainingBudget s t + t * q / 2⟩

theorem historyRecord_r_nonneg (s : ℕ → ℝ) (t : ℕ) :
    ∀ q ∈ (historyRecord s t).Q, 0 ≤ (historyRecord s t).r q := by
  intro q hq
  change q ∈ field (1 / 2) s t at hq
  rw [field_half_eq] at hq
  exact hq.2.2.2

theorem historyRecord_next (s : ℕ → ℝ) (t : ℕ) :
    (historyRecord s t).next (s (t + 1)) = field (1 / 2) s (t + 1) := by
  ext q
  rw [mem_field_half_succ_iff]
  rfl

theorem historyRecord_eq_of_next_eq (s₁ s₂ : ℕ → ℝ) (t₁ t₂ : ℕ)
    (h : ∀ s', (historyRecord s₁ t₁).next s' = (historyRecord s₂ t₂).next s') :
    field (1 / 2) s₁ t₁ = field (1 / 2) s₂ t₂ ∧
      (∀ q ∈ field (1 / 2) s₁ t₁,
        remainingBudget s₁ t₁ + t₁ * q / 2 = remainingBudget s₂ t₂ + t₂ * q / 2) ∧
      ((field (1 / 2) s₁ t₁).Nonempty → s₁ t₁ = s₂ t₂) :=
  MeterRecord.eq_of_next_eq (historyRecord_r_nonneg s₁ t₁) (historyRecord_r_nonneg s₂ t₂) h

end Cascade.Balance.Meter
