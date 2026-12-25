import CascadeMemory.Histories.Time.WindowDurations

/-!
# Durations when time is rescaled, reversed or rearranged

The time that a set of dates occupies in a window (`Dur`) is multiplied by the factor of a change of clock
(`Dur.comp_mul_add`) and kept by a reversal (`Dur.comp_sub_left`).  It is also kept when the two parts of the window
before and after a date change places (`dur_exchange_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

variable {S S' : Set ℝ} {s m e d : ℝ}

theorem Dur.comp_mul_add (h : Dur S s e d) {k : ℝ} (hk : 0 < k) (l : ℝ) :
    Dur {t | k * t + l ∈ S} ((s - l) / k) ((e - l) / k) (d / k) := by
  have lt1 {u t : ℝ} : (u - l) / k < t ↔ u < k * t + l := by rw [div_lt_iff₀' hk, sub_lt_iff_lt_add]
  have lt2 {u t : ℝ} : t < (u - l) / k ↔ k * t + l < u := by rw [lt_div_iff₀' hk, lt_sub_iff_add_lt]
  induction h with
  | full h hS =>
    exact (Dur.full (S := {t | k * t + l ∈ S}) (div_le_div_of_nonneg_right (sub_le_sub_right h l) hk.le)
      fun t h1 h2 => hS _ (lt1.1 h1) (lt2.1 h2)).of_eq (by ring)
  | empty h hS =>
    exact (Dur.empty (S := {t | k * t + l ∈ S}) (div_le_div_of_nonneg_right (sub_le_sub_right h l) hk.le)
      fun t h1 h2 => hS _ (lt1.1 h1) (lt2.1 h2)).of_eq (by simp)
  | cat _ _ h₁ h₂ => exact (h₁.cat h₂).of_eq (by ring)

theorem Dur.comp_sub_left (h : Dur S s e d) (κ : ℝ) : Dur {t | κ - t ∈ S} (κ - e) (κ - s) d := by
  induction h with
  | full h hS =>
    exact (Dur.full (S := {t | κ - t ∈ S}) (by linarith)
      fun t h1 h2 => hS _ (by linarith) (by linarith)).of_eq (by ring)
  | empty h hS =>
    exact Dur.empty (S := {t | κ - t ∈ S}) (by linarith) fun t h1 h2 => hS _ (by linarith) (by linarith)
  | cat _ _ h₁ h₂ => exact (h₂.cat h₁).of_eq (by ring)

private theorem dur_exchange (h : Dur S s e d) (hsm : s ≤ m) (hme : m ≤ e)
    (h₁ : ∀ t, s < t → t < s + (e - m) → (t ∈ S' ↔ t + (m - s) ∈ S))
    (h₂ : ∀ t, s + (e - m) < t → t < e → (t ∈ S' ↔ t - (e - m) ∈ S)) : Dur S' s e d := by
  obtain ⟨d₁, d₂, k₁, k₂, rfl⟩ := h.split hsm hme
  have q₂ := k₂.comp_mul_add one_pos (m - s)
  have q₁ := k₁.comp_mul_add one_pos (-(e - m))
  simp only [one_mul, div_one] at q₁ q₂
  rw [show m - (m - s) = s by ring, show e - (m - s) = s + (e - m) by ring] at q₂
  rw [show s - -(e - m) = s + (e - m) by ring, show m - -(e - m) = e by ring] at q₁
  exact ((q₂.congr fun t a b => (h₁ t a b).symm).cat (q₁.congr fun t a b => (h₂ t a b).symm)).of_eq (add_comm _ _)

theorem dur_exchange_iff (hsm : s ≤ m) (hme : m ≤ e)
    (h₁ : ∀ t, s < t → t < s + (e - m) → (t ∈ S' ↔ t + (m - s) ∈ S))
    (h₂ : ∀ t, s + (e - m) < t → t < e → (t ∈ S' ↔ t - (e - m) ∈ S)) : Dur S' s e d ↔ Dur S s e d := by
  refine ⟨fun h => dur_exchange (m := s + (e - m)) h (by linarith) (by linarith) (fun t a b => ?_) fun t a b => ?_,
    fun h => dur_exchange h hsm hme h₁ h₂⟩
  · rw [h₂ _ (by linarith) (by linarith)]
    ring_nf
  · rw [h₁ _ (by linarith) (by linarith)]
    ring_nf

end Cascade.Histories.Time
