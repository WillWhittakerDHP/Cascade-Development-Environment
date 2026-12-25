import CascadeMemory.Settling.Strategies.Settleability

/-!
# Probes used up when they break

A drop of a probe answers yes or no, and a yes (it broke) uses the probe up.  With `k` probes and `d` drops, any
strategy for yes-or-no tests tells apart at most `∑ i ≤ k, d.choose i` cases (`encard_le_of_withinBreaks`), and a
threshold among `m` candidates, the test at `j` breaking when the threshold is at most `j`, can be found iff `m` is at
most that sum (`exists_withinBreaks_iff`).
-/

set_option autoImplicit false

namespace Cascade.Settling

open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X ι : Type}

/-- `σ` makes at most `d` drops along any branch and has `k` probes: the outcome `true` uses one up, and nothing is
dropped once all are used. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinBreaks {Y : Type} :
    Tree ι Bool Y → ℕ → ℕ → Prop
  | .done _, _, _ => True
  | .ask _ _, 0, _ => False
  | .ask _ _, _ + 1, 0 => False
  | .ask _ k, e + 1, d + 1 => (k true).WithinBreaks e d ∧ (k false).WithinBreaks (e + 1) d

theorem one_le_sum_choose (k d : ℕ) : 1 ≤ ∑ i ∈ Finset.range (k + 1), d.choose i := by
  simpa using Finset.single_le_sum (f := d.choose) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 k.succ_pos)

theorem sum_choose_succ (e d : ℕ) : ∑ i ∈ Finset.range (e + 1 + 1), (d + 1).choose i =
    ∑ i ∈ Finset.range (e + 1), d.choose i + ∑ i ∈ Finset.range (e + 1 + 1), d.choose i := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (d.choose ·) (e + 1)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  ring

theorem encard_le_of_withinBreaks (t : ι → X → Bool) : ∀ (σ : Tree ι Bool X) (k d : ℕ) (Γ : Set X),
    σ.WithinBreaks k d → settles (· = ·) t σ Γ → Γ.encard ≤ ∑ i ∈ Finset.range (k + 1), d.choose i
  | .done y, k, d, Γ, _, hs => (Set.encard_le_encard (t := {y}) fun x hx => hs x hx).trans
      (by simpa using (by exact_mod_cast one_le_sum_choose k d : (1 : ℕ∞) ≤ _))
  | .ask _ _, 0, _, _, h, _ | .ask _ _, _ + 1, 0, _, h, _ => h.elim
  | .ask i k, e + 1, d + 1, Γ, ⟨h1, h2⟩, hs => by
    have hΓ : Γ ⊆ cell t Γ i true ∪ cell t Γ i false := fun x hx => by cases h : t i x <;> simp [cell, hx, h]
    refine (Set.encard_le_encard hΓ).trans ((Set.encard_union_le _ _).trans ?_)
    rw [sum_choose_succ, Nat.cast_add]
    exact add_le_add (encard_le_of_withinBreaks t _ e d _ h1 (hs true))
      (encard_le_of_withinBreaks t _ (e + 1) d _ h2 (hs false))

theorem exists_withinBreaks (d : ℕ) : ∀ (k a m : ℕ), m ≤ ∑ i ∈ Finset.range (k + 1), d.choose i →
    ∀ Γ ⊆ Set.Ico a (a + m), ∃ σ : Tree ℕ Bool ℕ, σ.WithinBreaks k d ∧
      settles (· = ·) (fun j x => decide (x ≤ j)) σ Γ := by
  induction d with
  | zero => exact fun k a m h Γ hΓ => ⟨.done a, trivial, fun x hx => by
      have := hΓ hx; simp [Finset.sum_range_succ', Nat.choose_zero_succ] at h this; omega⟩
  | succ d ih =>
    intro k a m h Γ hΓ
    by_cases hm : m ≤ 1
    · exact ⟨.done a, trivial, fun x hx => by have := hΓ hx; simp at this; omega⟩
    obtain _ | e := k
    · simp at h; omega
    rw [sum_choose_succ] at h
    have h1 := one_le_sum_choose (e + 1) d
    set p := min (m - 1) (∑ i ∈ Finset.range (e + 1), d.choose i)
    have hp1 : 1 ≤ p := le_min (by omega) (one_le_sum_choose e d)
    have hp2 : p = m - 1 ∨ p = ∑ i ∈ Finset.range (e + 1), d.choose i := by omega
    obtain ⟨σ₁, w₁, s₁⟩ := ih e a p (min_le_right _ _) {x ∈ Γ | x ≤ a + p - 1} fun x hx => by
      have := hΓ hx.1; simp at this ⊢; have := hx.2; omega
    obtain ⟨σ₂, w₂, s₂⟩ := ih (e + 1) (a + p) (m - p) (by omega) {x ∈ Γ | ¬ x ≤ a + p - 1} fun x hx => by
      have := hΓ hx.1; simp at this ⊢; have := hx.2; omega
    refine ⟨.ask (a + p - 1) fun b => cond b σ₁ σ₂, ⟨w₁, w₂⟩, fun b => ?_⟩
    cases b
    · exact settles_mono _ _ σ₂ (show cell _ Γ _ false ⊆ {x ∈ Γ | ¬ x ≤ a + p - 1} from
        fun x hx => ⟨hx.1, by simpa using hx.2⟩) s₂
    · exact settles_mono _ _ σ₁ (show cell _ Γ _ true ⊆ {x ∈ Γ | x ≤ a + p - 1} from
        fun x hx => ⟨hx.1, by simpa using hx.2⟩) s₁

theorem exists_withinBreaks_iff (k d m : ℕ) :
    (∃ σ : Tree ℕ Bool ℕ, σ.WithinBreaks k d ∧ settles (· = ·) (fun j x => decide (x ≤ j)) σ (Set.Iio m)) ↔
      m ≤ ∑ i ∈ Finset.range (k + 1), d.choose i := by
  refine ⟨fun ⟨σ, w, s⟩ => ?_, fun h => exists_withinBreaks d k 0 m h _ fun x hx => by simpa using hx⟩
  have := encard_le_of_withinBreaks _ σ k d _ w s
  rwa [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range, Nat.cast_le] at this

end Cascade.Settling
