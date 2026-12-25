import CascadeMemory.Balance.Meter.LinearBudgets

/-!
# The least record of the meter, and when it fixes the date

At a known rate `a ≠ 0`, two histories, the first with a nonempty field, have the same field under every continuation
iff they agree in last reading, in field and, for each constant in the field, in the total of the inputs it forces
(`field_continued_eq_iff`; `field_half_continued_eq_iff` states this for the unspent budget `ρ_t + t q / 2` at rate
`1/2`). When the field has two points and `a ≠ 1`, this fixes the date `t` (`field_continued_eq_iff_of_nontrivial`).
When it has at most one, for `a > 0`, it does not: some history one date longer has the same fields under every
continuation (`exists_longer_history`). `field_histLow_two` is a field with one point.

Nonemptiness is needed. An empty field stays empty (`field_empty_forever`), and every history that begins with `0` and
a reading above `4` has one (`field_empty_of_jump`), so inconsistent histories with different last readings have the
same fields under every continuation.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.Meter

variable {a : ℝ} {s s₁ s₂ : ℕ → ℝ} {t t₁ t₂ : ℕ}

theorem field_continued_eq_iff (ha : a ≠ 0) (hne : (field a s₁ t₁).Nonempty) :
    (∀ σ n, field a (continued s₁ t₁ σ) (t₁ + n) = field a (continued s₂ t₂ σ) (t₂ + n)) ↔
    s₁ t₁ = s₂ t₂ ∧ field a s₁ t₁ = field a s₂ t₂ ∧ ∀ q ∈ field a s₁ t₁,
      ∑ k ∈ range t₁, forcedInput a q s₁ k = ∑ k ∈ range t₂, forcedInput a q s₂ k := by
  simp only [field_eq_linearField] at hne ⊢
  simpa [linearResidual] using linearField_continued_eq_iff (c₂ := fun _ _ => 1) (B₂ := fun _ => 4) (s₂ := s₂)
    (t₂ := t₂) ha (fun _ _ => rfl) (fun j => ⟨0, one_pos, fun i hi => absurd rfl hi⟩) hne

theorem field_half_continued_eq_iff (hne : (field (1 / 2) s₁ t₁).Nonempty) :
    (∀ σ n, field (1 / 2) (continued s₁ t₁ σ) (t₁ + n) = field (1 / 2) (continued s₂ t₂ σ) (t₂ + n)) ↔
    s₁ t₁ = s₂ t₂ ∧ field (1 / 2) s₁ t₁ = field (1 / 2) s₂ t₂ ∧ ∀ q ∈ field (1 / 2) s₁ t₁,
      remainingBudget s₁ t₁ + t₁ * q / 2 = remainingBudget s₂ t₂ + t₂ * q / 2 := by
  simpa only [remainingBudget_add, sub_right_inj] using field_continued_eq_iff (by norm_num) hne

theorem field_continued_eq_iff_of_nontrivial (ha : a ≠ 0) (ha1 : a ≠ 1) (hne : (field a s₁ t₁).Nontrivial) :
    (∀ σ n, field a (continued s₁ t₁ σ) (t₁ + n) = field a (continued s₂ t₂ σ) (t₂ + n)) ↔
    s₁ t₁ = s₂ t₂ ∧ field a s₁ t₁ = field a s₂ t₂ ∧ t₁ = t₂ ∧
      ∑ k ∈ range t₁, (s₁ (k + 1) - a * s₁ k) = ∑ k ∈ range t₂, (s₂ (k + 1) - a * s₂ k) := by
  rw [field_continued_eq_iff ha hne.nonempty]
  simp only [sum_forcedInput]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h q _ => by rw [h.2, h.1]⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := hne
  have h1 := h p hp
  have h2 := h q hq
  have h3 : ((1 - a) * (p - q)) * ((t₁ : ℝ) - t₂) = 0 := by linarith
  have h4 : (t₁ : ℝ) = t₂ := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left
    (mul_ne_zero (sub_ne_zero.2 ha1.symm) (sub_ne_zero.2 hpq)))
  refine ⟨by exact_mod_cast h4, ?_⟩
  rw [h4] at h1
  linarith

theorem field_half_continued_eq_iff_of_nontrivial (hne : (field (1 / 2) s₁ t₁).Nontrivial) :
    (∀ σ n, field (1 / 2) (continued s₁ t₁ σ) (t₁ + n) = field (1 / 2) (continued s₂ t₂ σ) (t₂ + n)) ↔
    s₁ t₁ = s₂ t₂ ∧ field (1 / 2) s₁ t₁ = field (1 / 2) s₂ t₂ ∧ t₁ = t₂ ∧
      remainingBudget s₁ t₁ = remainingBudget s₂ t₂ := by
  rw [field_continued_eq_iff_of_nontrivial (by norm_num) (by norm_num) hne]
  simp only [remainingBudget, one_div_mul_eq_div, sub_right_inj]

/-! ## One date more -/

theorem field_cons {x p : ℝ} (ha : 0 ≤ a ∨ x ≤ s 0) (h : field a s t ⊆ {p}) (hx : p ≤ x)
    (hp : a * (x - p) = s 0 - p) (n : ℕ) :
    field a (fun k => Nat.casesOn k x s) (t + n + 1) = field a s (t + n) := by
  have hs : field a s (t + n) ⊆ {p} := fun q hq => h (Consistent.mono (Nat.le_add_right t n) hq)
  have e (q) : forcedInput a q (fun k => Nat.casesOn k x s) 0 = (s 0 - q) - a * (x - q) := rfl
  ext q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := (consistent_iff _ _ _ _).1 hq
    have h1 : q ≤ x := h1
    have h20 := h2 0 (by omega)
    rw [Finset.sum_range_succ'] at h3
    refine (consistent_iff _ _ _ _).2 ⟨h0, ?_, fun k hk => h2 (k + 1) (by omega),
      le_trans (le_add_of_nonneg_right h20) h3⟩
    rw [e] at h20
    rcases ha with ha | ha
    · linarith [mul_nonneg ha (sub_nonneg.2 h1)]
    · exact h1.trans ha
  · obtain rfl : q = p := hs hq
    obtain ⟨h0, h1, h2, h3⟩ := (consistent_iff _ _ _ _).1 hq
    refine (consistent_iff _ _ _ _).2 ⟨h0, hx, fun k hk => ?_, ?_⟩
    · cases k with
      | zero => rw [e, hp, sub_self]
      | succ k => exact h2 k (by omega)
    · rw [Finset.sum_range_succ', e, hp, sub_self, add_zero]; exact h3

theorem exists_longer_history {p : ℝ} (ha : 0 < a) (h : field a s t ⊆ {p}) (hp : p ≤ s 0) :
    ∃ s' : ℕ → ℝ, ∀ σ n, field a (continued s t σ) (t + n) = field a (continued s' (t + 1) σ) (t + 1 + n) := by
  refine ⟨fun k => Nat.casesOn k (p + (s 0 - p) / a) s, fun σ n => ?_⟩
  have h' : field a (continued s t σ) t ⊆ {p} := by
    simpa only [field_eq_linearField, linearField_continued] using h
  have h0 : continued s t σ 0 = s 0 := continued_of_le _ _ (Nat.zero_le _)
  rw [← field_cons (x := p + (s 0 - p) / a) (.inl ha.le) h'
    (by have := div_nonneg (sub_nonneg.2 hp) ha.le; linarith) (by rw [h0]; field_simp; ring) n,
    Nat.add_right_comm t 1 n]
  congr 1
  funext k
  cases k <;> simp [continued]

/-! ## Inconsistent histories -/

theorem field_empty_of_jump (h0 : s 0 = 0) (h1 : 4 < s 1) : field a s 1 = ∅ :=
  Set.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨p, p0, -, p4⟩ := (consistent_iff _ _ _ _).1 hq
    obtain rfl : q = 0 := le_antisymm (h0 ▸ p0) p
    simp [forcedInput, h0] at p4
    linarith

theorem field_empty_forever (h : field a s t = ∅) (n : ℕ) : field a s (t + n) = ∅ :=
  Set.subset_empty_iff.1 (h ▸ fun _ hq => Consistent.mono (Nat.le_add_right t n) hq)

end Cascade.Balance.Meter
