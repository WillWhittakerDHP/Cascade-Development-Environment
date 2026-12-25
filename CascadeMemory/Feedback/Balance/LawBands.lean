import Mathlib
import CascadeMemory.Feedback.Balance.LoopWellPosedness

/-!
# Balances when the laws are known only to lie in a band

The pool lies between `p₁` and `p₂` and the target between `t₁` and `t₂`, on a part `S` of the line and on the
readings `u - h s` it gives.  For connected `S` and continuous edges, every continuous pair of laws in the band has a
balance in `S` exactly when two loops have one: the largest pool with the smallest target, and the smallest pool with
the largest target (`forall_band_balance_iff`).  If the two residuals are strictly increasing on `S`, every balance in
`S` of any pair in the band lies between the balances of the two (`band_balance_mem_Icc`).  The laws through a known
point whose slopes lie between `a` and `b` lie between the least and the greatest of the lines of slopes `a` and `b`
through it (`mem_band_of_slopes`).
-/

set_option autoImplicit false

open Set

namespace Cascade.Feedback.Balance

variable {S : Set ℝ} {p₁ p₂ t₁ t₂ : ℝ → ℝ} {h u : ℝ}

theorem forall_band_balance_iff (hS : IsPreconnected S) (hp₁ : ContinuousOn p₁ S) (hp₂ : ContinuousOn p₂ S)
    (ht₁ : ContinuousOn t₁ ((u - h * ·) '' S)) (ht₂ : ContinuousOn t₂ ((u - h * ·) '' S))
    (hp : ∀ s ∈ S, p₁ s ≤ p₂ s) (ht : ∀ s ∈ S, t₁ (u - h * s) ≤ t₂ (u - h * s)) :
    (∀ p t : ℝ → ℝ, ContinuousOn p S → ContinuousOn t ((u - h * ·) '' S) → (∀ s ∈ S, p s ∈ Icc (p₁ s) (p₂ s)) →
        (∀ s ∈ S, t (u - h * s) ∈ Icc (t₁ (u - h * s)) (t₂ (u - h * s))) → ∃ s ∈ S, p s = t (u - h * s)) ↔
      (∃ s ∈ S, p₂ s = t₁ (u - h * s)) ∧ ∃ s ∈ S, p₁ s = t₂ (u - h * s) := by
  constructor
  · intro H
    exact ⟨H p₂ t₁ hp₂ ht₁ (fun s hs => ⟨hp s hs, le_rfl⟩) fun s hs => ⟨le_rfl, ht s hs⟩,
      H p₁ t₂ hp₁ ht₂ (fun s hs => ⟨le_rfl, hp s hs⟩) fun s hs => ⟨ht s hs, le_rfl⟩⟩
  · rintro ⟨⟨a, ha, ea⟩, b, hb, eb⟩ p t hpc htc hpb htb
    exact hS.intermediate_value₂ ha hb hpc (htc.comp (by fun_prop) (mapsTo_image _ S))
      ((hpb a ha).2.trans (ea.le.trans (htb a ha).1)) ((htb b hb).2.trans (eb.ge.trans (hpb b hb).1))

theorem mem_band_of_slopes {a b : ℝ} {p : ℝ → ℝ} (h : ∀ x y, x ≤ y → p y - p x ∈ Icc (a * (y - x)) (b * (y - x)))
    (x₀ s : ℝ) : p s ∈ Icc (min (p x₀ + a * (s - x₀)) (p x₀ + b * (s - x₀)))
      (max (p x₀ + a * (s - x₀)) (p x₀ + b * (s - x₀))) := by
  rcases le_total x₀ s with hs | hs
  · obtain ⟨h1, h2⟩ := h x₀ s hs
    exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩
  · obtain ⟨h1, h2⟩ := h s x₀ hs
    exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩

theorem band_balance_mem_Icc (h₁ : StrictMonoOn (loopG p₁ t₂ h u) S) (h₂ : StrictMonoOn (loopG p₂ t₁ h u) S)
    {a b s : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hs : s ∈ S) (ea : p₂ a = t₁ (u - h * a)) (eb : p₁ b = t₂ (u - h * b))
    {p t : ℝ → ℝ} (hp : p s ∈ Icc (p₁ s) (p₂ s)) (ht : t (u - h * s) ∈ Icc (t₁ (u - h * s)) (t₂ (u - h * s)))
    (es : p s = t (u - h * s)) : s ∈ Icc a b := by
  refine ⟨(h₂.le_iff_le ha hs).1 ?_, (h₁.le_iff_le hs hb).1 ?_⟩ <;> simp only [loopG] <;>
    linarith [hp.1, hp.2, ht.1, ht.2]

end Cascade.Feedback.Balance
