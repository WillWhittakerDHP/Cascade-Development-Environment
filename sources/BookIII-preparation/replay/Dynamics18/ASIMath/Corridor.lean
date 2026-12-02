import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ASIMath.Interval

/-!
# ASIMath.Corridor — a two-sided rate corridor for a real readout, an interval law that forbids rest

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Real numbers via Mathlib (pinned `v4.35.0`); no physics.

`CorridorLaw ch lo hi` admits a behaviour `p` on `[a,b]` iff its scalar readout `ch ∘ p` moves, between any two
instants `s ≤ t` of the interval, by at least `lo (t − s)` and at most `hi (t − s)`.  With `lo > 0` it is a
**forcing law** (the readout must keep rising): it is an interval law (`ext`, `glue`, `mono`), it is vacuous at
one instant, it reads only `ch`, and it is **not satisfied by a constant behaviour on a nondegenerate
interval** (`not_rest`).  It is the supplied outer-context law used by `ASIMath.ChannelFit` consumers: a context
that reads only a retained reference trace and forbids rest, so the constant-boundary-and-rest mechanism of
`ASIMath.Contextual` does not apply to it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe v

variable {V : Type v}

/-- The two-sided rate corridor law of a real readout. -/
def CorridorLaw (ch : V → ℝ) (lo hi : ℝ) : ILaw ℝ V where
  Adm a b p := ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    lo * (t - s) ≤ ch (p t) - ch (p s) ∧ ch (p t) - ch (p s) ≤ hi * (t - s)
  ext := by
    intro a b p q h hp s t hs hst ht
    have e₁ := h s hs (tle_trans hst ht)
    have e₂ := h t (tle_trans hs hst) ht
    rw [← e₁, ← e₂]
    exact hp s t hs hst ht
  glue := by
    intro a b c p hab hbc h₁ h₂ s t hs hst ht
    by_cases htb : t ≤ b
    · exact h₁ s t hs hst htb
    · have hbt : b ≤ t := tle_of_not htb
      by_cases hbs : b ≤ s
      · exact h₂ s t hbs hst ht
      · have hsb : s ≤ b := tle_of_not hbs
        have x₁ := h₁ s b hs hsb (tle_refl b)
        have x₂ := h₂ b t (tle_refl b) hbt ht
        have e : lo * (t - b) + lo * (b - s) = lo * (t - s) := by ring
        have e' : hi * (t - b) + hi * (b - s) = hi * (t - s) := by ring
        constructor <;> linarith [x₁.1, x₁.2, x₂.1, x₂.2]
  mono := by
    intro a b a' b' p h1 h2 h3 hp s t hs hst ht
    exact hp s t (tle_trans h1 hs) hst (tle_trans ht h3)

namespace CorridorLaw

variable {ch : V → ℝ} {lo hi : ℝ}

/-- Vacuous at one instant (the unit premise of a context). -/
theorem unit (a : ℝ) (x : V) : (CorridorLaw ch lo hi).Adm a a (fun _ => x) := by
  intro s t hs hst ht
  have : s = t := le_antisymm hst (le_trans ht hs)
  subst this
  simp

/-- The corridor bounds the absolute drift of the readout when `0 ≤ lo`. -/
theorem abs_drift {a b : ℝ} {p : ℝ → V} (hlo : 0 ≤ lo) (h : (CorridorLaw ch lo hi).Adm a b p) {s t : ℝ}
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : |ch (p t) - ch (p s)| ≤ hi * (t - s) := by
  have := h s t hs hst ht
  have h0 : 0 ≤ lo * (t - s) := mul_nonneg hlo (by linarith)
  rw [abs_of_nonneg (by linarith)]
  exact this.2

/-- **A forcing corridor forbids rest**: a constant behaviour is not admissible on a nondegenerate interval
when `0 < lo`. -/
theorem not_rest {a b : ℝ} (hlo : 0 < lo) (hab : a < b) (x : V) :
    ¬ (CorridorLaw ch lo hi).Adm a b (fun _ => x) := by
  intro h
  have := (h a b (le_refl a) hab.le (le_refl b)).1
  simp only [sub_self] at this
  have : 0 < lo * (b - a) := mul_pos hlo (by linarith)
  linarith

/-- The law reads the readout only: behaviours with the same readout trace are admitted together. -/
theorem reads_trace {a b : ℝ} {p p' : ℝ → V}
    (hag : ∀ t, a ≤ t → t ≤ b → ch (p' t) = ch (p t)) (h : (CorridorLaw ch lo hi).Adm a b p) :
    (CorridorLaw ch lo hi).Adm a b p' := by
  intro s t hs hst ht
  rw [hag s hs (le_trans hst ht), hag t (le_trans hs hst) ht]
  exact h s t hs hst ht

end CorridorLaw

end ASIMath
