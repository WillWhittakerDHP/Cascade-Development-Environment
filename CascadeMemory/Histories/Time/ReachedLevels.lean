import CascadeMemory.Histories.Time.RateBounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# When a level first reaches a threshold

A continuous level that starts at `θ` or below and ends at `θ` or above has a first date at which it is at least `θ`,
and equals `θ` then (`exists_first_reach`).  Neither continuity nor the completeness of the order of dates can be left
out: a jump right after a date leaves no first date (`jump_no_first_reach`), and the rational level `t ^ 2` passes from
`0` to `4` on `[0, 2]`, with a bounded rate of change, and is never `2` (`rational_square_skips_two`).  If the level
starts at `x < θ` at the date `a` and changes at most at the rate `ρ`, the possible first dates are those `τ` with
`θ - x ≤ ρ * (τ - a)` (`first_reach_date_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

theorem exists_first_reach {T L : Type*} [ConditionallyCompleteLinearOrder T] [DenselyOrdered T] [TopologicalSpace T]
    [OrderTopology T] [LinearOrder L] [TopologicalSpace L] [OrderClosedTopology L] {f : T → L} {a b : T} {θ : L}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ θ) (hb : θ ≤ f b) :
    ∃ τ, IsLeast {t ∈ Icc a b | θ ≤ f t} τ ∧ f τ = θ := by
  have hc : IsCompact {t ∈ Icc a b | θ ≤ f t} :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun _ h => h.1
  obtain ⟨τ, hτ⟩ := hc.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc hτ.1.1.1 (hf.mono (Icc_subset_Icc_right hτ.1.1.2)) ⟨ha, hτ.1.2⟩
  obtain rfl : τ = s := (hτ.2 ⟨⟨hs.1, hs.2.trans hτ.1.1.2⟩, e.ge⟩).antisymm hs.2
  exact ⟨τ, hτ, e⟩

theorem jump_no_first_reach :
    ¬ ∃ τ, IsLeast {t ∈ Icc (0 : ℝ) 1 | (1 : ℝ) ≤ if 0 < t then 1 else 0} τ := by
  rintro ⟨τ, ⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hτ : 0 < τ := by
    by_contra h
    rw [if_neg h] at h2
    exact zero_lt_one.not_ge h2
  have := h3 (a := τ / 2) ⟨⟨by linarith, by linarith⟩, by rw [if_pos (by linarith)]⟩
  linarith

theorem rational_square_skips_two :
    (∀ s t : ℚ, 0 ≤ s → s ≤ t → t ≤ 2 → |t ^ 2 - s ^ 2| ≤ 4 * (t - s)) ∧ (0 : ℚ) ^ 2 < 2 ∧ (2 : ℚ) < 2 ^ 2 ∧
      ∀ t : ℚ, t ^ 2 ≠ 2 := by
  refine ⟨fun s t hs hst ht => ?_, by norm_num, by norm_num, fun t h => ?_⟩
  · rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · refine irrational_sqrt_two ⟨|t|, ?_⟩
    rw [← Real.sqrt_sq (Rat.cast_nonneg.2 (abs_nonneg t)), ← Rat.cast_pow, sq_abs, h, Rat.cast_ofNat]

theorem first_reach_date_iff {ρ a c x θ τ : ℝ} (hx : x < θ) (h1 : a ≤ τ) (h2 : τ ≤ c) :
    (∃ p, (rateLaw univ ρ).L.Adm a c p ∧ p a = x ∧ IsLeast {t ∈ Icc a c | θ ≤ p t} τ) ↔ θ - x ≤ ρ * (τ - a) := by
  constructor
  · rintro ⟨p, hp, rfl, hτ⟩
    have := slopeLaw_const_iff.1 hp.2 a ⟨le_rfl, h1.trans h2⟩ τ ⟨h1, h2⟩ h1
    exact (sub_le_sub_right hτ.1.2 _).trans this.2
  · intro h
    have hd : 0 < τ - a := (sub_nonneg.2 h1).lt_of_ne fun e => by rw [← e, mul_zero] at h; linarith
    set k := (θ - x) / (τ - a) with hk
    have hk0 : 0 < k := div_pos (sub_pos.2 hx) hd
    have hkρ : k ≤ ρ := (div_le_iff₀ hd).2 h
    have e : k * (τ - a) = θ - x := div_mul_cancel₀ _ hd.ne'
    refine ⟨fun t => x + k * (min t τ - a), ⟨fun _ _ _ => trivial, slopeLaw_const_iff.2 fun s _ t _ hst => ?_⟩, ?_,
      ⟨⟨h1, h2⟩, ?_⟩, fun t ht => ?_⟩
    · have h3 : min s τ ≤ min t τ := min_le_min_right _ hst
      have h4 : min t τ - min s τ ≤ t - s := by
        rcases le_total s τ with h | h <;> rcases le_total t τ with h' | h' <;>
          simp only [min_eq_left, min_eq_right, h, h'] <;> linarith
      simp only [id]
      constructor <;> nlinarith
    · simp [h1]
    · simp only [min_self, e]; linarith
    · by_contra hlt
      have := ht.2
      simp only [min_eq_left (not_le.1 hlt).le] at this
      nlinarith [not_le.1 hlt]

end Cascade.Histories.Time
