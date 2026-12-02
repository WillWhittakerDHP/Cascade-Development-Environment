import ASIMath.TimedInput.Plan

/-!
# ASIMath.TimedInput.Translate — carrying scheduled realizations along a state-dependent input translation

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Generic; no physics.

`InputHistory.simSteps f hx` translates a history of `A` into a history of `B`, translating each input at the
state it is consumed in.  This file proves that a timed realization and a schedule of a plan for `A` are a timed
realization and a schedule of a plan for `B` against the SAME dynamics, along that translation, whenever the two
plans declare the same descriptions and supply the same pieces at corresponding admissible steps.  It is how
the v3 linear-ramp account embeds into the profile-capable account (`ASIMath.TimedInput.Profile`).

Scope.  Forward translation only (`simSteps`); no backward lifting of a prescribed word is claimed here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

variable {X X' Y Y' V K : Type} {A : RMoore X Y} {B : RMoore X' Y'} {D : Dyn ℝ V} {π : V → K}

/-- **Schedules translate** when every `Ok` step of `A` is `Ok` for the translated step of `B`. -/
theorem sched_translate (P : Plan A D π) (Q : Plan B D π) (f : A.S → B.S) (hx : A.S → X → X')
    (hok : ∀ {t d : ℝ} {s : A.S} {u : X} {s' : A.S}, A.adm s → A.step s u s' → A.adm s' →
      P.Ok t d s u s' → Q.Ok t d (f s) (hx s u) (f s')) :
    ∀ (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S), Hist A s r → Sched P t s r ds →
      Sched Q t (f s) (simSteps f hx s r) ds
  | [], [], _, _, _, _ => trivial
  | (u, s') :: r, d :: ds, t, s, hh, hsch => by
      obtain ⟨has, hst, hr⟩ := (hist_cons A s u s' r).1 hh
      exact ⟨hok has hst (hist_adm_start hr) hsch.1, sched_translate P Q f hx hok r ds (t + d) s' hr hsch.2⟩
  | [], _ :: _, _, _, _, hsch => hsch.elim
  | _ :: _, [], _, _, _, hsch => hsch.elim

/-- **Timed realizations translate** along `simSteps f hx`, with the same junction presents and the same span,
when the plans agree on declared descriptions and on supplied pieces at corresponding admissible steps. -/
theorem treal_translate (P : Plan A D π) (Q : Plan B D π) (f : A.S → B.S) (hx : A.S → X → X')
    (henc : ∀ s, Q.enc (f s) = P.enc s)
    (hpieces : ∀ {t d : ℝ} {s : A.S} {u : X} {s' : A.S}, A.adm s → A.step s u s' →
      Q.pieces t d (f s) (hx s u) (f s') = P.pieces t d s u s') :
    ∀ (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S) (x y : V), Hist A s r →
      TReal P t s r ds x y → TReal Q t (f s) (simSteps f hx s r) ds x y
  | [], [], _, s, x, y, _, h => by
      obtain ⟨rfl, hx', he⟩ := h
      exact ⟨rfl, hx', he.trans (henc s).symm⟩
  | (u, s') :: r, d :: ds, t, s, x, y, hh, h => by
      obtain ⟨has, hst, hr⟩ := (hist_cons A s u s' r).1 hh
      obtain ⟨he, z, hz, h'⟩ := h
      refine ⟨he.trans (henc s).symm, z, ?_, treal_translate P Q f hx henc hpieces r ds (t + d) s' z y hr h'⟩
      rw [hpieces has hst]
      exact hz
  | [], _ :: _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, h => h.elim

end

end ASIMath.TimedInput
