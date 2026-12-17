import Mathlib
import COMMISSIONS.«B3-A08».organized.Feedback

open B3A08.Feedback (SlopeAgg)


/-!
# Scalar feedback balances: the `SlopeAgg` and `Fibre` sections (verbatim excerpt)

Verbatim copy (B031, formalizer-2) of lines 1–171 of `Research/Organized/FeedbackBalance.lean` at
exp:3b4f40628651b0b8d5038f1ba2b40792215af987 (sha256 05f2248e…), i.e. the header options, `SlopeAgg`
and `Fibre`, with the closing `end`s.  The `Contraction`, `ZeroMargin`, `NegMargin` and `Evolution`
sections are omitted; nothing kept is altered.  Original docstring of the file: cards x527arm2,
snsqw6x9, hdrgc9p4, y4wak78q (B3-A08).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.FeedbackBalance

noncomputable section


namespace SlopeAgg

variable {F : ℝ → ℝ} {m : ℝ}


theorem bijective (h : SlopeAgg F m) : Function.Bijective F := ⟨h.injective, h.surjective⟩

/-- Two-sided form of the slope bound. -/
theorem abs_le (h : SlopeAgg F m) (s t : ℝ) : m * |s - t| ≤ |F s - F t| := by
  rcases le_total s t with hst | hst
  · have := h.slope s t hst
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm,
      abs_of_nonneg (by nlinarith [h.pos])]
    exact this
  · have := h.slope t s hst
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith [h.pos])]
    exact this

end SlopeAgg

/-! ## The drive-fibre criterion (snsqw6x9) -/

namespace Fibre

variable (p : ℝ ≃ ℝ) (t : ℝ → ℝ) (h : ℝ)

/-- `k e = p⁻¹ (t e)`. -/
def k (e : ℝ) : ℝ := p.symm (t e)

/-- The drive map `U e = e + h k e`. -/
def U (e : ℝ) : ℝ := e + h * k p t e

/-- Balances at drive `u`. -/
def Balance (u s : ℝ) : Prop := p s = t (u - h * s)

/-- **Fibres of the drive map are the balances.** -/
def fibreEquiv (u : ℝ) : {e // U p t h e = u} ≃ {s // Balance p t h u s} where
  toFun e := ⟨k p t e.1, by
    have he : e.1 + h * k p t e.1 = u := e.2
    show p (k p t e.1) = t (u - h * k p t e.1)
    rw [show u - h * k p t e.1 = e.1 by linarith]
    simp [k]⟩
  invFun s := ⟨u - h * s.1, by
    have hs : p s.1 = t (u - h * s.1) := s.2
    show u - h * s.1 + h * k p t (u - h * s.1) = u
    rw [k, ← hs]; simp⟩
  left_inv e := by
    apply Subtype.ext
    have he : e.1 + h * k p t e.1 = u := e.2
    show u - h * k p t e.1 = e.1
    linarith
  right_inv s := by
    apply Subtype.ext
    have hs : p s.1 = t (u - h * s.1) := s.2
    show k p t (u - h * s.1) = s.1
    rw [k, ← hs]; simp

theorem exists_iff_surjective :
    (∀ u, ∃ s, Balance p t h u s) ↔ Function.Surjective (U p t h) := by
  constructor
  · intro hb u
    obtain ⟨s, hs⟩ := hb u
    obtain ⟨e, he⟩ := (fibreEquiv p t h u).symm ⟨s, hs⟩
    exact ⟨e, he⟩
  · intro hs u
    obtain ⟨e, he⟩ := hs u
    obtain ⟨s, hs'⟩ := fibreEquiv p t h u ⟨e, he⟩
    exact ⟨s, hs'⟩

theorem atMostOne_iff_injective :
    (∀ u s s', Balance p t h u s → Balance p t h u s' → s = s') ↔ Function.Injective (U p t h) := by
  constructor
  · intro hb e e' hee
    have h1 := (fibreEquiv p t h (U p t h e')).symm.injective
      (a₁ := ⟨_, (fibreEquiv p t h (U p t h e') ⟨e, hee⟩).2⟩)
      (a₂ := ⟨_, (fibreEquiv p t h (U p t h e') ⟨e', rfl⟩).2⟩)
    have hs := hb _ _ _ (fibreEquiv p t h (U p t h e') ⟨e, hee⟩).2
      (fibreEquiv p t h (U p t h e') ⟨e', rfl⟩).2
    have := congrArg Subtype.val (congrArg (fibreEquiv p t h (U p t h e')).symm
      (Subtype.ext hs : (fibreEquiv p t h (U p t h e') ⟨e, hee⟩) = fibreEquiv p t h (U p t h e') ⟨e', rfl⟩))
    simpa using this
  · intro hU u s s' hs hs'
    have e1 := ((fibreEquiv p t h u).symm ⟨s, hs⟩).2
    have e2 := ((fibreEquiv p t h u).symm ⟨s', hs'⟩).2
    have : ((fibreEquiv p t h u).symm ⟨s, hs⟩) = (fibreEquiv p t h u).symm ⟨s', hs'⟩ :=
      Subtype.ext (hU (e1.trans e2.symm))
    exact congrArg Subtype.val ((fibreEquiv p t h u).symm.injective this)

theorem existsUnique_iff_bijective :
    (∀ u, ∃! s, Balance p t h u s) ↔ Function.Bijective (U p t h) := by
  rw [Function.Bijective, ← exists_iff_surjective, ← atMostOne_iff_injective]
  constructor
  · intro hb
    exact ⟨fun u s s' hs hs' => (hb u).unique hs hs', fun u => (hb u).exists⟩
  · rintro ⟨hi, hs⟩ u
    obtain ⟨s, hs⟩ := hs u
    exact ⟨s, hs, fun s' hs' => hi u s' s hs' hs⟩

end Fibre

end

end RR18.FeedbackBalance
