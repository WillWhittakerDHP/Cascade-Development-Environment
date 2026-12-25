import CascadeMemory.Histories.Time.SlopeLaws
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reals that change at most at a given rate

`rateAtMost ρ` is the law of the behaviours `p` with `|p t - p s| ≤ ρ * (t - s)` for `s ≤ t` (`rate_adm_iff`).  A real
whose slopes lie between `lo` and `hi` changes at most at the rate `max |lo| |hi|` (`rate_of_slopes`), so it is
continuous (`continuousOn_of_slopes`).

Let `q` change with slopes between `lo` and `hi`, where `lo ≤ hi`, and let `0 ≤ ρ`.  Every such `q` that stays in `S`
gives an `f q` that changes at most at the rate `ρ` exactly when `max |lo| |hi| * |f t - f s| ≤ ρ * (t - s)` whenever
`s ≤ t` and `S` contains the interval from `s` to `t` (`rate_on_iff`).  Here `f` need not be monotone, injective or
onto.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

variable {Λ ρ lo hi : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

/-- The behaviours of a real that change at most at the rate `ρ`. -/
noncomputable abbrev rateAtMost (ρ : ℝ) : IntervalLaw ℝ ℝ := slopeLaw id (fun _ => -ρ) fun _ => ρ

theorem rate_adm_iff {a c : ℝ} {p : ℝ → ℝ} :
    (rateAtMost ρ).Adm a c p ↔ ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, s ≤ t → |p t - p s| ≤ ρ * (t - s) := by
  simp only [slopeLaw_const_iff, id, neg_mul, abs_le]

theorem rate_of_slopes {a c : ℝ} {q : ℝ → ℝ} (h : (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c q) :
    (rateAtMost (max |lo| |hi|)).Adm a c q := by
  rw [slopeLaw_const_iff] at h
  refine rate_adm_iff.2 fun s hs t ht hst => abs_le.2 ?_
  obtain ⟨h1, h2⟩ := h s hs t ht hst
  have h0 := sub_nonneg.2 hst
  have h3 : -max |lo| |hi| ≤ lo := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le lo)
  have h4 : hi ≤ max |lo| |hi| := (le_abs_self hi).trans (le_max_right _ _)
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h3 h0, show id (q t) - id (q s) = q t - q s from rfl],
    by linarith [mul_le_mul_of_nonneg_right h4 h0, show id (q t) - id (q s) = q t - q s from rfl]⟩

theorem continuousOn_of_slopes {a c : ℝ} {q : ℝ → ℝ} (h : (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c q) :
    ContinuousOn q (Icc a c) := by
  have h0 : 0 ≤ max |lo| |hi| := (abs_nonneg _).trans (le_max_left _ _)
  have := (corridor_iff_lipschitzOnWith (neg_le_self h0)).1 (slopeLaw_const_iff.1 (rate_of_slopes h))
  simpa using this.continuousOn

theorem rate_comp (hρ : 0 ≤ ρ) (H : ∀ s t, s ≤ t → Icc s t ⊆ S → Λ * |f t - f s| ≤ ρ * (t - s)) {a c : ℝ} {q : ℝ → ℝ}
    (hS : ∀ t ∈ Icc a c, q t ∈ S) (hq : (rateAtMost Λ).Adm a c q) : (rateAtMost ρ).Adm a c fun t => f (q t) := by
  rw [rate_adm_iff] at hq ⊢
  intro s hs t ht hst
  have hq' := hq s hs t ht hst
  have cont : ContinuousOn q (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact (continuousOn_of_slopes (rate_adm_iff.2 hq)).mono (Icc_subset_Icc hs.1 ht.2)
  have hsub : uIcc (q s) (q t) ⊆ S := (intermediate_value_uIcc cont).trans <| by
    rintro _ ⟨r, hr, rfl⟩
    rw [uIcc_of_le hst] at hr
    exact hS r (Icc_subset_Icc hs.1 ht.2 hr)
  have key : Λ * |f (q t) - f (q s)| ≤ ρ * |q t - q s| := by
    rcases le_total (q s) (q t) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact H _ _ h (uIcc_of_le h ▸ hsub)
    · rw [abs_sub_comm, abs_sub_comm (q t), abs_of_nonneg (sub_nonneg.2 h)]
      exact H _ _ h (uIcc_of_ge h ▸ hsub)
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h0 : 0 ≤ Λ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hq') (sub_pos.2 hlt)
  rcases h0.eq_or_lt with rfl | hΛ
  · have e : q t = q s := by simpa [sub_eq_zero] using hq'
    simpa [e] using mul_nonneg hρ (sub_nonneg.2 hst)
  · refine le_of_mul_le_mul_left (key.trans ?_) hΛ
    calc ρ * |q t - q s| ≤ ρ * (Λ * (t - s)) := mul_le_mul_of_nonneg_left hq' hρ
      _ = Λ * (ρ * (t - s)) := by ring

theorem rate_on_iff (hlo : lo ≤ hi) (hρ : 0 ≤ ρ) :
    (∀ a c q, a ≤ c → (∀ t ∈ Icc a c, q t ∈ S) → (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c q →
        (rateAtMost ρ).Adm a c fun t => f (q t)) ↔
      ∀ s t, s ≤ t → Icc s t ⊆ S → max |lo| |hi| * |f t - f s| ≤ ρ * (t - s) := by
  refine ⟨fun H s t hst hS => ?_, fun H a c q _ hS hq => rate_comp hρ H hS (rate_of_slopes hq)⟩
  have h0 := sub_nonneg.2 hst
  obtain ⟨r, hr, h1, h2⟩ : ∃ r, |r| = max |lo| |hi| ∧ lo ≤ r ∧ r ≤ hi := by
    rcases max_choice |lo| |hi| with h | h
    exacts [⟨lo, h.symm, le_rfl, hlo⟩, ⟨hi, h.symm, hlo, le_rfl⟩]
  rw [← hr]
  have ramp (x : ℝ) (a c : ℝ) : (slopeLaw id (fun _ => lo) fun _ => hi).Adm a c fun τ => x + r * τ :=
    slopeLaw_const_iff.2 fun s _ t _ hst => by
      have h0 := sub_nonneg.2 hst
      rw [show id (x + r * t) - id (x + r * s) = r * (t - s) by simp only [id]; ring]
      exact ⟨mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right h2 h0⟩
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hT : 0 ≤ (t - s) / -r := div_nonneg h0 (neg_pos.2 hr).le
    have hr' := hr.ne
    have e : t + r * ((t - s) / -r) = s := by field_simp; ring
    have := rate_adm_iff.1 (H 0 ((t - s) / -r) (fun τ => t + r * τ) hT (fun τ hτ => hS ⟨by
      rw [← e]
      linarith [mul_le_mul_of_nonpos_left hτ.2 hr.le], by
      linarith [mul_nonpos_of_nonpos_of_nonneg hr.le hτ.1]⟩) (ramp t _ _)) 0 ⟨le_rfl, hT⟩ _ ⟨hT, le_rfl⟩ hT
    simp only [e, mul_zero, add_zero, sub_zero] at this
    rw [abs_of_neg hr, abs_sub_comm]
    calc -r * |f s - f t| ≤ -r * (ρ * ((t - s) / -r)) := mul_le_mul_of_nonneg_left this (neg_pos.2 hr).le
      _ = ρ * (t - s) := by field_simp
  · simpa using mul_nonneg hρ h0
  · have hT : 0 ≤ (t - s) / r := div_nonneg h0 hr.le
    have e : s + r * ((t - s) / r) = t := by field_simp; ring
    have := rate_adm_iff.1 (H 0 ((t - s) / r) (fun τ => s + r * τ) hT (fun τ hτ => hS ⟨by
      linarith [mul_nonneg hr.le hτ.1], by
      rw [← e]
      linarith [mul_le_mul_of_nonneg_left hτ.2 hr.le]⟩) (ramp s _ _)) 0 ⟨le_rfl, hT⟩ _ ⟨hT, le_rfl⟩ hT
    simp only [e, mul_zero, add_zero, sub_zero] at this
    rw [abs_of_pos hr]
    calc r * |f t - f s| ≤ r * (ρ * ((t - s) / r)) := mul_le_mul_of_nonneg_left this hr.le
      _ = ρ * (t - s) := by field_simp

end Cascade.Histories.Time
