import ASIMath.ChannelFit
import ASIMath.ChannelSeg
import ASIMath.OptionalAssembly

/-!
# ASIMath.OptionalRealization — admission by allowed data transport: the common event-lifting instance

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-08 construction.  Generic over an `Opt3Spec` (a whole with one optional member) and a functional
structure on it; no physics.

The common event-lifting principle `Functional.Driven.evFit` (in `ASIMath.Realization`) needs the allowed
moves to be *transport-closed* in the class of bearers: from a class bearer the same move has a lawful
transported bearer that is again in the class.  Here that closure is proved for the admission move of an
optional-member whole (`Opt3Spec.transportClosed`) from the explicit entrant datum `e` (`ini e`) and the entrant
compatibility `hent`; and the reference-driven instance of event lifting (`refEvFit`) is derived.  The
feedback instance (`connEvFit`) is in `ASIMath.FeedbackRun`.  Neither assumes an entrant is admissible nor any
continuity of the shared channel across admission.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u

noncomputable section

namespace Opt3Spec

variable (P : Opt3Spec)

/-- Attach a member with datum `e` to the installed data of an organization-`false` bearer. -/
def extend (a' : Asg P.whole.St (P.whole.mem false)) (e : P.D) :
    Asg P.whole.St (P.whole.mem true) :=
  fun b _ => if b = 0 then a' 0 (Or.inl fin3_ne_02) else if b = 1 then a' 1 (Or.inl fin3_ne_12) else e

end Opt3Spec

section Event

/-- **The attachment move is transport-closed in a class** that is closed under attaching a fixed admissible
entrant: for the datum `e` with `ini e`, `hent` says attaching `e` to a class bearer of organization `false`
keeps it in the class.  This is the explicit entrant/class compatibility; no entrant is assumed admissible
(`hent` must be discharged by the consumer) and no continuity across admission is assumed. -/
theorem Opt3Spec.transportClosed (P : Opt3Spec) (ini : P.D → Prop) (e : P.D) (he : ini e)
    {κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop}
    (hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩) :
    Functional.TransportClosed (P.attachAllowed ini) κ := by
  intro G H m hm a₁ hκ
  obtain ⟨hG, hH, hchg, hini⟩ := hm
  subst hG hH
  refine ⟨P.extend a₁ e, ⟨?_, ?_⟩, hent a₁ hκ⟩
  · intro b hG hH
    refine (hchg b _ _).2 ?_
    exact Opt3Spec.fin3_cases (fun b => ∀ (hG : P.whole.mem false b) (hH : P.whole.mem true b),
      a₁ b hG = P.extend a₁ e b hH)
      (fun _ _ => by simp [Opt3Spec.extend]) (fun _ _ => by simp [Opt3Spec.extend])
      (fun hG _ => absurd rfl ((Opt3Spec.memb_false_iff 2).1 hG)) b hG hH
  · intro b hH hn
    have hb2 : b = 2 := by
      by_cases h : b = 2
      · exact h
      · exact absurd ((Opt3Spec.memb_false_iff b).2 h) hn
    subst hb2
    refine (hini 2 _).2 ?_
    simpa [Opt3Spec.extend] using he

/-- **Event fitting for the reference-driven optional-member whole** — the same common principle for the
reference realizer `Fits.toDriven`: the old event `OEvent` (inner reference kept) transfers to every formed
present of the class with the same organization and reference.  Only the pooled hypotheses `Fits` and the
entrant closure `hent` are used; no monotone target, bracket or gain. -/
theorem refEvFit (P : Opt3Spec) (F : Functional P.whole) {ex : P.X ≃ ℝ} {es : P.S ≃ ℝ}
    {κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop} {m Λ : ℝ}
    (hfit : F.Fits ex es κ m Λ) (ini : P.D → Prop) (e : P.D) (he : ini e)
    (hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩)
    {Lreg : ILaw ℝ (OPres P.whole)} {hunit} {J : ILaw ℝ (OPres P.whole)} {hJ} :
    EvFit ((orgDyn (P.attachAllowed ini) Lreg hunit).within
      (fun p => κ p.bearer) J hJ) (fun p : OPres P.whole => (p.G, p.x)) := by
  refine hfit.toDriven.evFit_ref (P.transportClosed ini e he hent) (K := fun p => κ p.bearer)
    (fun p h => h) ?_ (fun p q hp hq _ => hq) (Lreg := Lreg) (hunit := hunit) (J := J) (hJ := hJ)
  intro p hv hk
  obtain ⟨_, _, _, _, _, h1, _, _⟩ := hfit p.bearer hk
  exact (h1 p.x p.σ (F.chanOk_of_valid hv)).1

end Event

end

end ASIMath
