import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The values at the junction of two weights in series

Two ends held at `v₀ < v₁` are joined to a junction by weights `g₀` and `g₁`, and the flow `g * drop` is the same on
both sides.  The junction value is the weighted mean `divider v₀ v₁ g₁ g₀` (`eq_divider_iff`).  At fixed `g₁`, the
value reverses the order of the positive `g₀` and takes each value strictly between the ends exactly once, at the weight
`g₁ (v₁ - t) / (t - v₀)` (`dividerIso`), over any linearly ordered field.

So if only intervals of positive weights are known, the values are exactly those between two corners of the box
(`divider_image_Icc`, `divider_image_box`), and a weight known only to be at least `L` gives all values above `v₀` up to
the value at `L` (`divider_image_Ici`).  A monotone answer about the junction value is constant on the box iff it is the
same at these two corners (`forall_box_iff_corners`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Set

variable {K : Type*} [Field K] {v₀ v₁ g₁ g₀ t : K}

/-- The mean of `v₁` with weight `g₁` and `v₀` with weight `g₀`. -/
def divider (v₀ v₁ g₁ g₀ : K) : K := (g₁ * v₁ + g₀ * v₀) / (g₁ + g₀)

theorem eq_divider_iff (h : g₁ + g₀ ≠ 0) : t = divider v₀ v₁ g₁ g₀ ↔ g₀ * (t - v₀) = g₁ * (v₁ - t) := by
  rw [divider, eq_div_iff h]
  constructor <;> intro h <;> linear_combination h

theorem divider_mul {c : K} (hc : c ≠ 0) (v₀ v₁ g₁ g₀ : K) :
    divider v₀ v₁ (c * g₁) (c * g₀) = divider v₀ v₁ g₁ g₀ := by
  rw [divider, divider, ← mul_div_mul_left (g₁ * v₁ + g₀ * v₀) (g₁ + g₀) hc]
  congr 1 <;> ring

theorem divider_eq_one (h₁ : g₁ ≠ 0) (v₀ v₁ g₀ : K) : divider v₀ v₁ g₁ g₀ = divider v₀ v₁ 1 (g₀ / g₁) := by
  rw [← divider_mul h₁ v₀ v₁ 1, mul_one, mul_div_cancel₀ _ h₁]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem lt_divider_iff (h : 0 < g₁ + g₀) : t < divider v₀ v₁ g₁ g₀ ↔ g₀ * (t - v₀) < g₁ * (v₁ - t) := by
  rw [divider, lt_div_iff₀ h]
  constructor <;> intro h <;> linarith

theorem divider_le_iff (h : 0 < g₁ + g₀) : divider v₀ v₁ g₁ g₀ ≤ t ↔ g₁ * (v₁ - t) ≤ g₀ * (t - v₀) :=
  not_lt.symm.trans ((not_congr (lt_divider_iff h)).trans not_lt)

theorem divider_mem_Ioo (hv : v₀ < v₁) (h₁ : 0 < g₁) (h₀ : 0 < g₀) : divider v₀ v₁ g₁ g₀ ∈ Ioo v₀ v₁ := by
  have h := add_pos h₁ h₀
  rw [divider, mem_Ioo, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

/-- The positive weights `g₀` in the opposite order are the values strictly between the ends. -/
def dividerIso (hv : v₀ < v₁) (h₁ : 0 < g₁) : Ioi (0 : K) ≃o (Ioo v₀ v₁)ᵒᵈ where
  toFun g := OrderDual.toDual ⟨divider v₀ v₁ g₁ g, divider_mem_Ioo hv h₁ g.2⟩
  invFun t := ⟨g₁ * (v₁ - (OrderDual.ofDual t).1) / ((OrderDual.ofDual t).1 - v₀),
    div_pos (mul_pos h₁ (sub_pos.2 (OrderDual.ofDual t).2.2)) (sub_pos.2 (OrderDual.ofDual t).2.1)⟩
  left_inv g := by
    have h := (eq_divider_iff (v₀ := v₀) (v₁ := v₁) (add_pos h₁ g.2).ne').1 rfl
    have := sub_pos.2 (divider_mem_Ioo hv h₁ g.2).1
    exact Subtype.ext ((div_eq_iff this.ne').2 h.symm)
  right_inv t := by
    obtain ⟨t, h0, h1⟩ := t
    have h0' := sub_pos.2 h0
    have := div_pos (mul_pos h₁ (sub_pos.2 h1)) h0'
    exact Subtype.ext ((eq_divider_iff (add_pos h₁ this).ne').2 (div_mul_cancel₀ _ h0'.ne')).symm
  map_rel_iff' {a b} := by
    change divider v₀ v₁ g₁ b ≤ divider v₀ v₁ g₁ a ↔ a ≤ b
    have h := (eq_divider_iff (v₀ := v₀) (v₁ := v₁) (add_pos h₁ a.2).ne').1 rfl
    rw [divider_le_iff (add_pos h₁ b.2), ← h, mul_le_mul_iff_left₀ (sub_pos.2 (divider_mem_Ioo hv h₁ a.2).1)]
    rfl

theorem divider_le_divider_iff {a b : K} (hv : v₀ < v₁) (h₁ : 0 < g₁) (ha : 0 < a) (hb : 0 < b) :
    divider v₀ v₁ g₁ b ≤ divider v₀ v₁ g₁ a ↔ a ≤ b :=
  (dividerIso hv h₁).le_iff_le (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)

theorem exists_divider_eq (hv : v₀ < v₁) (h₁ : 0 < g₁) (ht : t ∈ Ioo v₀ v₁) : ∃ g > 0, divider v₀ v₁ g₁ g = t :=
  let ⟨g, hg⟩ := (dividerIso hv h₁).surjective (OrderDual.toDual ⟨t, ht⟩)
  ⟨g.1, g.2, congrArg Subtype.val hg⟩

theorem divider_image_Icc {L U : K} (hv : v₀ < v₁) (h₁ : 0 < g₁) (hL : 0 < L) (hLU : L ≤ U) :
    divider v₀ v₁ g₁ '' Icc L U = Icc (divider v₀ v₁ g₁ U) (divider v₀ v₁ g₁ L) := by
  have hU := hL.trans_le hLU
  ext t
  constructor
  · rintro ⟨g, ⟨h, h'⟩, rfl⟩
    have hg := hL.trans_le h
    exact ⟨(divider_le_divider_iff hv h₁ hg hU).2 h', (divider_le_divider_iff hv h₁ hL hg).2 h⟩
  · rintro ⟨h, h'⟩
    obtain ⟨g, hg, rfl⟩ := exists_divider_eq hv h₁
      ⟨(divider_mem_Ioo hv h₁ hU).1.trans_le h, h'.trans_lt (divider_mem_Ioo hv h₁ hL).2⟩
    exact ⟨g, ⟨(divider_le_divider_iff hv h₁ hL hg).1 h', (divider_le_divider_iff hv h₁ hg hU).1 h⟩, rfl⟩

theorem divider_image_Ici {L : K} (hv : v₀ < v₁) (h₁ : 0 < g₁) (hL : 0 < L) :
    divider v₀ v₁ g₁ '' Ici L = Ioc v₀ (divider v₀ v₁ g₁ L) := by
  ext t
  constructor
  · rintro ⟨g, h, rfl⟩
    have hg := hL.trans_le h
    exact ⟨(divider_mem_Ioo hv h₁ hg).1, (divider_le_divider_iff hv h₁ hL hg).2 h⟩
  · rintro ⟨h, h'⟩
    obtain ⟨g, hg, rfl⟩ := exists_divider_eq hv h₁ ⟨h, h'.trans_lt (divider_mem_Ioo hv h₁ hL).2⟩
    exact ⟨g, (divider_le_divider_iff hv h₁ hL hg).1 h', rfl⟩

theorem divider_image_box {L₁ U₁ L₀ U₀ : K} (hv : v₀ < v₁) (h₁ : 0 < L₁) (hU₁ : L₁ ≤ U₁) (h₀ : 0 < L₀)
    (hU₀ : L₀ ≤ U₀) : (fun g : K × K => divider v₀ v₁ g.1 g.2) '' Icc L₁ U₁ ×ˢ Icc L₀ U₀ =
      Icc (divider v₀ v₁ L₁ U₀) (divider v₀ v₁ U₁ L₀) := by
  have hq : (fun g : K × K => g.2 / g.1) '' Icc L₁ U₁ ×ˢ Icc L₀ U₀ = Icc (L₀ / U₁) (U₀ / L₁) := by
    ext r
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨h, h'⟩, h2, h2'⟩, rfl⟩
      exact ⟨div_le_div₀ (h₀.le.trans h2) h2 (h₁.trans_le h) h',
        div_le_div₀ (h₀.le.trans hU₀) h2' h₁ h⟩
    · rintro ⟨h, h'⟩
      have hU := h₁.trans_le hU₁
      rw [div_le_iff₀ hU] at h
      rw [le_div_iff₀ h₁] at h'
      have hr : 0 < r := pos_of_mul_pos_left (h₀.trans_le h) hU.le
      rcases le_total L₀ (r * L₁) with hc | hc
      · exact ⟨(L₁, r * L₁), ⟨⟨le_rfl, hU₁⟩, hc, h'⟩, mul_div_cancel_right₀ _ h₁.ne'⟩
      · exact ⟨(L₀ / r, L₀), ⟨⟨(le_div_iff₀ hr).2 (by linarith), (div_le_iff₀ hr).2 (by linarith)⟩, le_rfl, hU₀⟩,
          div_div_cancel₀ h₀.ne'⟩
  have hU := h₁.trans_le hU₁
  rw [divider_eq_one h₁.ne', divider_eq_one hU.ne', ← divider_image_Icc hv one_pos (div_pos h₀ hU)
    (div_le_div₀ (h₀.le.trans hU₀) hU₀ h₁ hU₁), ← hq, image_image]
  exact image_congr fun g hg => divider_eq_one (h₁.trans_le hg.1.1).ne' _ _ _

theorem forall_box_iff_corners {P : Type*} [PartialOrder P] {f : K → P} (hf : Monotone f) {L₁ U₁ L₀ U₀ : K}
    (hv : v₀ < v₁) (h₁ : 0 < L₁) (hU₁ : L₁ ≤ U₁) (h₀ : 0 < L₀) (hU₀ : L₀ ≤ U₀) :
    (∃ p, ∀ g₁ ∈ Icc L₁ U₁, ∀ g₀ ∈ Icc L₀ U₀, f (divider v₀ v₁ g₁ g₀) = p) ↔
      f (divider v₀ v₁ L₁ U₀) = f (divider v₀ v₁ U₁ L₀) := by
  refine ⟨fun ⟨p, h⟩ => (h _ ⟨le_rfl, hU₁⟩ _ ⟨hU₀, le_rfl⟩).trans (h _ ⟨hU₁, le_rfl⟩ _ ⟨le_rfl, hU₀⟩).symm,
    fun h => ⟨f (divider v₀ v₁ L₁ U₀), fun g₁ h1 g₀ h0 => ?_⟩⟩
  have := (divider_image_box hv h₁ hU₁ h₀ hU₀).subset ⟨(g₁, g₀), ⟨h1, h0⟩, rfl⟩
  exact ((hf this.2).trans h.ge).antisymm (hf this.1)

end Cascade.Assembly.Ports
