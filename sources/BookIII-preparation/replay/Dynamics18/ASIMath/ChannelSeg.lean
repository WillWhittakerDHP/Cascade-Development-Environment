import ASIMath.ChannelFit

/-!
# ASIMath.ChannelSeg — joint segments constructed from independently supplied member data and a reference profile

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Real numbers via Mathlib (pinned `v4.35.0`); generic over a functional organized whole
with the pooled compatibility structure `Functional.Fits`; no physics.

## What is proved

* `exists_seg_pooled` (**joint realization built from member data**): for a bearer `b` of the class (its
  installed member data, supplied independently, member by member) and ANY reference profile `y` on `[a,c]`
  that satisfies the supplied premises (nonnegative — which is necessary — and drift `ρx` with `Λ ρx ≤ m ρσ`, a sufficient premise not claimed necessary), there is a segment of the
  organized dynamics with bearer `b` and reference trace `y`.  Nothing about a previously formed behaviour
  is assumed: at each instant the shared assignment is the solution of the pooled equation (existence by the
  intermediate value theorem, `SlopeAgg.exists_solve`), and its rate regularity is derived from the pooled
  slope (`SlopeAgg.lip_rate'`).  This is a construction of a joint realization from the members' own data,
  not an unfolding of whole-admissibility.
* `seg_unique_pooled` (**characterization**): within the class the segment with a given bearer and reference
  trace is unique (the shared assignment is determined by uniqueness of the pooled solution), so the
  assembly of the independently supplied member data and the reference profile is *the* joint history.

Scope.  `Fits` and the drift premises are supplied; the interpretation modules discharge them from the actual
member laws.  A class of bearers is required; nothing is claimed outside it (installed data may fail to admit any
shared assignment, e.g. a preloaded contact with negative gap; no theorem is given for this example).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

noncomputable section

namespace Functional

variable {W : OWhole} (F : Functional W)

/-- **A joint segment built from a bearer's member data and a reference profile** — the common
`Driven.exists_seg` for the reference-driven realizer `Fits.toDriven` (driver `ex x`, driver values `[0, ∞)`). -/
theorem exists_seg_pooled {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {m Λ ρσ ρx : ℝ}
    (hfit : F.Fits ex es κ m Λ) (hΛ : 0 ≤ Λ) (hρ : Λ * ρx ≤ m * ρσ)
    {al : Allowed W}
    (hunit : ∀ (a : ℝ) (p : OPres W), p.Valid →
      (RBoundLaw (fun p : OPres W => es p.σ) ρσ).Adm a a (fun _ => p))
    (b : Σ G : W.O, Asg W.St (W.mem G)) (hκ : κ b) {a c : ℝ} (y : ℝ → W.X)
    (hy0 : ∀ t, a ≤ t → t ≤ c → 0 ≤ ex (y t))
    (hdr : ∀ s t, a ≤ s → s ≤ t → t ≤ c → |ex (y t) - ex (y s)| ≤ ρx * (t - s)) :
    ∃ p : ℝ → OPres W,
      (orgDyn al (RBoundLaw (fun p : OPres W => es p.σ) ρσ) hunit).L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → (p t).bearer = b ∧ (p t).x = y t := by
  obtain ⟨p, hp, hpb⟩ := hfit.toDriven.exists_seg hΛ hρ (al := al) hunit b hκ (a := a) (c := c)
    (fun t => ex (y t)) hy0 hdr
  exact ⟨p, hp, fun t h1 h2 => ⟨(hpb t h1 h2).1, ex.injective (hpb t h1 h2).2⟩⟩

/-- **Uniqueness** — the common `Driven.unique` for the reference-driven realizer: within the class, formed
presents with the same bearer and the same reference are equal, so a segment is determined by its bearer and
reference trace. -/
theorem seg_unique_pooled {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {m Λ : ℝ}
    (hfit : F.Fits ex es κ m Λ) {q q' : OPres W} (hq : q.Valid) (hq' : q'.Valid)
    (hb : q.bearer = q'.bearer) (hκ : κ q.bearer) (hx : q.x = q'.x) : q = q' :=
  hfit.toDriven.unique hq hq' hb hκ (congrArg ex hx)

end Functional

end

end ASIMath
