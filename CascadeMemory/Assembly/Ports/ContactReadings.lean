import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What two readings of a one-sided contact determine

A contact of stiffness `k > 0` and gap `g` takes the load `k * max (s - g) 0` at the settlement `s` (`contactLoad`).
From its loads at two settlements `s₁ < s₂`, both positive, its stiffness and gap are found by the line through the two
readings (`stiffness_eq`, `gap_eq`).  If the contact is not loaded at the first settlement, the two readings leave
another contact possible.  So they determine the contact exactly when it is loaded at the first
(`readings_determine_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k g s s₁ s₂ : K}

/-- The load of the contact at the settlement `s`. -/
def contactLoad (k g s : K) : K := k * max (s - g) 0

theorem contactLoad_pos_iff (hk : 0 < k) : 0 < contactLoad k g s ↔ g < s := by
  rw [contactLoad, mul_pos_iff_of_pos_left hk, lt_max_iff, sub_pos, or_iff_left (lt_irrefl _)]

theorem contactLoad_of_le (h : g ≤ s) : contactLoad k g s = k * (s - g) := by
  rw [contactLoad, max_eq_left (sub_nonneg.2 h)]

theorem contactLoad_of_ge (h : s ≤ g) : contactLoad k g s = 0 := by
  rw [contactLoad, max_eq_right (sub_nonpos.2 h), mul_zero]

theorem stiffness_eq (hs : s₁ < s₂) (h : g ≤ s₁) :
    k = (contactLoad k g s₂ - contactLoad k g s₁) / (s₂ - s₁) := by
  rw [contactLoad_of_le h, contactLoad_of_le (h.trans hs.le), eq_div_iff (sub_pos.2 hs).ne']
  ring

theorem gap_eq (hk : k ≠ 0) (h : g ≤ s₁) : g = s₁ - contactLoad k g s₁ / k := by
  rw [contactLoad_of_le h, mul_div_cancel_left₀ _ hk, sub_sub_cancel]

theorem readings_determine_iff (hk : 0 < k) (hs : s₁ < s₂) :
    (∀ k' g', 0 < k' → contactLoad k' g' s₁ = contactLoad k g s₁ → contactLoad k' g' s₂ = contactLoad k g s₂ →
      k' = k ∧ g' = g) ↔ g < s₁ := by
  constructor
  · intro H
    by_contra! h
    rcases le_or_gt s₂ g with h' | h'
    · have := (H k (g + 1) hk (by rw [contactLoad_of_ge h, contactLoad_of_ge (by linarith)])
        (by rw [contactLoad_of_ge h', contactLoad_of_ge (by linarith)])).2
      linarith
    · have := (H (2 * k) ((g + s₂) / 2) (by linarith)
        (by rw [contactLoad_of_ge h, contactLoad_of_ge (by linarith)])
        (by rw [contactLoad_of_le h'.le, contactLoad_of_le (by linarith)]; ring)).2
      linarith
  · intro h k' g' hk' h1 h2
    have hg' : g' < s₁ := (contactLoad_pos_iff hk').1 (h1 ▸ (contactLoad_pos_iff hk).2 h)
    have e : k' = k := by rw [stiffness_eq (k := k') hs hg'.le, h1, h2, ← stiffness_eq hs h.le]
    exact ⟨e, by rw [gap_eq (g := g') hk'.ne' hg'.le, h1, e, ← gap_eq hk.ne' h.le]⟩

end Cascade.Assembly.Ports
