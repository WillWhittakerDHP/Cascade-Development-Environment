import ASIMath.Formed
import ASIMath.Connected

/-!
# ASIMath.OuterCoupling — the bearer of an organized whole under outer interval constraints

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Constructed in MathDev-04; its MathDev-04 frozen-candidate review (no selected originals or S5; report in the MathDev-04 return)
is preserved in custody.  Verification and review scope of this version: the MathDev-05 account.  The read-only `Cascade` 3.0.0
reference (through `ASIMath.Formed`; Cascade imports Mathlib); no direct Mathlib import.

`ASIMath.Formed.cutJoint_replace_bearer` replaces an organized whole by the bearer-level machine at
declared cuts.  `ASIMath.Connected.contSufficient_restrict` says when a continuation-sufficient
boundary survives an outer constraint over whole intervals.  Their combination for an organized whole
is stated here: if the outer interval constraint `J` reads a segment only through its bearer trace,
the bearer is still a continuation-sufficient interface of the *constrained* whole, under the same two
premises as `orgDyn_contSufficient_bearer` (rest is permitted; events transfer along the bearer).

Strength.  For an organized whole the bearer is constant on every segment, so a constraint that reads
only the bearer trace is, on admissible segments, a condition on the *start bearer* (for a bearer gate:
`¬ c ≤ a → P (start bearer)`).  The result is therefore modest: bearer-level admissibility
conditions preserve bearer-sufficiency.  A gate may remove all positive-duration behaviour
(`P := False`), and the theorem still applies.

Scope.  The outer constraint reads the bearer; it does not read the shared assignment, responses or
exogenous reference inside the interval.  An outer constraint that reads hidden values in the interior
need not preserve sufficiency (`ASIMath.restrict_not_contSufficient`).  No claim is made for several
interacting components, arbitrary wiring or continuous outer feedback.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath
open ASIMath.Move

universe u

section Org
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- **Segments of an organized whole lift trace-faithfully along the bearer** when rest is permitted:
the resting segment at a formed present with the same bearer has the same bearer trace (the bearer
is constant on every segment). -/
theorem orgDyn_traceLift (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p)) :
    TraceLift (orgDyn al Lreg hunit) OPres.bearer := by
  intro a c p x' hac h hΦ hb
  refine ⟨fun _ => x', ⟨fun t _ _ => hΦ, ⟨fun t _ _ => rfl, hrest a c x' hΦ hac⟩⟩, rfl, ?_⟩
  intro t h1 h2
  have hc : (p t).bearer = (p a).bearer := h.2.1 t h1 h2
  exact hb.trans hc.symm

/-- **Events of an organized whole lift along the bearer** under the event-transfer premise. -/
theorem orgDyn_eventLift (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hxfer : ∀ p q p' : OPres W, OEvent al p q → p'.Valid → p'.bearer = p.bearer →
      ∃ q' : OPres W, OEvent al p' q' ∧ q'.bearer = q.bearer) :
    EventLift (orgDyn al Lreg hunit) OPres.bearer :=
  fun {x y x'} h hΦ hb => hxfer x y x' h hΦ hb

/-- **The bearer stays continuation-sufficient under an outer interval constraint that reads only
through the bearer.**  For an organized whole whose segments rest and whose events transfer along the
bearer, adding any interval constraint `J` that depends on a segment only through its bearer trace
leaves the bearer a continuation-sufficient interface of the constrained dynamics.  Local contracts at
cuts then give joint realizations for the constrained whole (`ASIMath.cutJoint_of_contracts`). -/
theorem orgDyn_restrict_contSufficient_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (hxfer : ∀ p q p' : OPres W, OEvent al p q → p'.Valid → p'.bearer = p.bearer →
      ∃ q' : OPres W, OEvent al p' q' ∧ q'.bearer = q.bearer)
    (J : ILaw T (OPres W))
    (hJ : ∀ (a : T) (x : OPres W), x.Valid → J.Adm a a (fun _ => x))
    (hr : ReadsThrough OPres.bearer J) :
    ContSufficient ((orgDyn al Lreg hunit).restrict J hJ) OPres.bearer :=
  contSufficient_restrict hr (orgDyn_traceLift al Lreg hunit hrest)
    (orgDyn_eventLift al Lreg hunit hxfer)

end Org


section Gate
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- **A positive-duration bearer gate**: on every sub-interval of positive length, the bearer at its
start satisfies `P`.  It is silent at a zero-length interval (valid unit presents are preserved) and
reads a segment only through its bearer trace (`readsThrough_bearerGate`).  Example reading: "the
whole may persist for a positive duration only in organizations of the allowed kind". -/
def bearerGate (P : (Σ G : W.O, Asg W.St (W.mem G)) → Prop) : ILaw T (OPres W) where
  Adm a c p := ∀ s t, a ≤ s → s ≤ t → ¬ t ≤ s → t ≤ c → P (p s).bearer
  ext := by
    intro a b p q h hp s t h1 h2 h3 h4
    rw [← h s h1 (tle_trans h2 h4)]
    exact hp s t h1 h2 h3 h4
  glue := by
    intro a b c p hab hbc h₁ h₂ s t h1 h2 h3 h4
    by_cases hbs : b ≤ s
    · exact h₂ s t hbs h2 h3 h4
    · exact h₁ s b h1 (tle_of_not hbs) hbs (tle_refl b)
  mono := by
    intro a b a' b' p h1 h2 h3 hp s t hs hst hn ht
    exact hp s t (tle_trans h1 hs) hst hn (tle_trans ht h3)

/-- A zero-length interval satisfies every bearer gate. -/
theorem bearerGate_unit (P : (Σ G : W.O, Asg W.St (W.mem G)) → Prop) (a : T) (x : OPres W) :
    (bearerGate (T := T) P).Adm a a (fun _ => x) :=
  fun _ _ h1 _ h3 h4 => absurd (tle_trans h4 h1) h3

/-- A bearer gate reads a segment only through its bearer trace. -/
theorem readsThrough_bearerGate (P : (Σ G : W.O, Asg W.St (W.mem G)) → Prop) :
    ReadsThrough (T := T) OPres.bearer (bearerGate P) := by
  intro a c p q h hp s t h1 h2 h3 h4
  rw [← h s h1 (tle_trans h2 h4)]
  exact hp s t h1 h2 h3 h4

/-- **The bearer remains continuation-sufficient for an organized whole constrained by a bearer
gate**, under rest and event transfer. -/
theorem orgDyn_gate_contSufficient_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (hxfer : ∀ p q p' : OPres W, OEvent al p q → p'.Valid → p'.bearer = p.bearer →
      ∃ q' : OPres W, OEvent al p' q' ∧ q'.bearer = q.bearer)
    (P : (Σ G : W.O, Asg W.St (W.mem G)) → Prop) :
    ContSufficient ((orgDyn al Lreg hunit).restrict (bearerGate P)
      (fun a x _ => bearerGate_unit P a x)) OPres.bearer :=
  orgDyn_restrict_contSufficient_bearer al Lreg hunit hrest hxfer (bearerGate P)
    (fun a x _ => bearerGate_unit P a x) (readsThrough_bearerGate P)

end Gate

end ASIMath
