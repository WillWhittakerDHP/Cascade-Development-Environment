import Mathlib

/-!
# Verbatim excerpts from B3-A08 `Feedback.lean` and `Step.lean`

Copied (B031, formalizer-2) from exp:65074903006883cc580ad3e9325fe4514288df19:
`COMMISSIONS/B3-A08/organized/Feedback.lean` (sha256 7a8be2db…) and
`COMMISSIONS/B3-A08/organized/Step.lean` (sha256 f84df205…).  The originals import
`Cascade.Assembly`, which these declarations do not use; here they import Mathlib only.
Kept: `B3A08.Feedback.{SlopeAgg, SlopeAgg.strictMono, SlopeAgg.injective, SlopeAgg.surjective,
loopG, DownSlope, residual_slope, unified_exists_unique}` and
`B3A08.Step.{stepMap, Consistent, Compose.E2, Compose.par}`.  Statements and proofs unaltered.
-/

set_option autoImplicit false

namespace B3A08.Feedback

noncomputable section

/-- A pooled response with slope at least `m > 0` (the replay's `SlopeAgg`, re-stated). -/
structure SlopeAgg (F : ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  cont : Continuous F
  slope : ∀ s t : ℝ, s ≤ t → m * (t - s) ≤ F t - F s

namespace SlopeAgg

variable {F : ℝ → ℝ} {m : ℝ}

theorem strictMono (h : SlopeAgg F m) : StrictMono F := fun s t hst => by
  have h1 := h.slope s t hst.le
  have h2 : 0 < m * (t - s) := mul_pos h.pos (by linarith)
  linarith

theorem injective (h : SlopeAgg F m) : Function.Injective F := h.strictMono.injective

/-- **Global surjectivity**: a slope bound on the whole line reaches every value. -/
theorem surjective (h : SlopeAgg F m) : Function.Surjective F := by
  intro y
  have hm := h.pos
  set lo := -(|y - F 0| / m) - 1
  set hi := |y - F 0| / m + 1
  have hlo : lo ≤ 0 := by have := div_nonneg (abs_nonneg (y - F 0)) hm.le; linarith
  have hhi : 0 ≤ hi := by have := div_nonneg (abs_nonneg (y - F 0)) hm.le; linarith
  have e1 : m * (0 - lo) = |y - F 0| + m := by
    simp only [lo]; field_simp; ring
  have e2 : m * (hi - 0) = |y - F 0| + m := by
    simp only [hi]; field_simp; ring
  have a1 := h.slope lo 0 hlo
  have a2 := h.slope 0 hi hhi
  have b1 := neg_abs_le (y - F 0)
  have b2 := le_abs_self (y - F 0)
  have hFlo : F lo ≤ y := by linarith
  have hFhi : y ≤ F hi := by linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith) h.cont.continuousOn ⟨hFlo, hFhi⟩
  exact ⟨s, hs⟩

end SlopeAgg

variable {pool tgt : ℝ → ℝ} {m Λ h : ℝ}

/-- The loop balance at drive `u`. -/
def loopG (pool tgt : ℝ → ℝ) (h u : ℝ) : ℝ → ℝ := fun s => pool s - tgt (u - h * s)

/-- The target falls at most at rate `c`. -/
def DownSlope (tgt : ℝ → ℝ) (c : ℝ) : Prop := ∀ y y', y' ≤ y → -(c * (y - y')) ≤ tgt y - tgt y'

theorem residual_slope {c : ℝ} (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h) (u : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (m - c * h) * (b - a) ≤ loopG pool tgt h u b - loopG pool tgt h u a := by
  have h1 := hS.slope a b hab
  have h2 := hd (u - h * a) (u - h * b) (by nlinarith)
  have e : c * (u - h * a - (u - h * b)) = c * h * (b - a) := by ring
  rw [e] at h2
  simp only [loopG]
  nlinarith

/-- **Unified well-posedness** (critic's theorem, re-proved): `c h < m` suffices for every drive. -/
theorem unified_exists_unique {c : ℝ} (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m) (u : ℝ) : ∃! s, pool s = tgt (u - h * s) := by
  have hG : SlopeAgg (loopG pool tgt h u) (m - c * h) :=
    ⟨by linarith, hS.cont.sub (hc.comp (continuous_const.sub (continuous_const.mul continuous_id))),
      fun a b hab => residual_slope hS hd hh u hab⟩
  obtain ⟨s, hs⟩ := hG.surjective 0
  refine ⟨s, by simp only [loopG] at hs; linarith, fun t ht => hG.injective ?_⟩
  have ht' : pool t = tgt (u - h * t) := ht
  simp only [loopG] at hs ⊢
  linarith

end

end B3A08.Feedback

namespace B3A08.Step

variable {Ev : Type}

/-- The map whose fixed points are the consistent same-step responses to external events `E`. -/
def stepMap (F : Set Ev → Set Ev) (E : Set Ev) (G : Set Ev) : Set Ev := F (E ∪ G)

/-- Global consistency: the generated events are exactly what is generated when they are present. -/
def Consistent (F : Set Ev → Set Ev) (E G : Set Ev) : Prop := G = F (E ∪ G)

namespace Compose

/-- Events `a` (`false`) and `b` (`true`). -/
abbrev E2 := Bool

/-- Broadcast composition: both react to the same present events. -/
def par (F G : Set E2 → Set E2) : Set E2 → Set E2 := fun S => F S ∪ G S

end Compose

end B3A08.Step
