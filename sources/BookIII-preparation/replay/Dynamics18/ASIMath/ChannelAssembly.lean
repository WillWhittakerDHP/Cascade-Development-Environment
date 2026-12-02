import ASIMath.MemberAssembly
import ASIMath.Formed

/-!
# ASIMath.ChannelAssembly — members that respond functionally at a shared channel: formation lives on the channel

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Generic over an `OWhole` (no physics; no direct Mathlib import, though its imports reach the read-only `Cascade` 3.0.0 reference, which imports Mathlib).

## What this file adds to `ASIMath.MemberAssembly`

`MemberAssembly` places independently supplied member histories at one shared channel and proves that
admissibility is "member laws + joint balance + fixed installed data + regularity".  That statement is an
unfolding: `law`, `bal` and `Lreg` are unrestricted, so the balance may contain the whole problem.

Here a **restricted compatibility structure** is supplied.  A *functional* organized whole (`Functional`)
is one whose member law determines the response from the member's own installed datum and the shared
channel: `law b d x σ v ↔ dom b d x σ ∧ v = resp b d x σ`.  For such a whole:

* the member responses are *derived*, not independently supplied: they are `respOf` the installed data
  and the channel (`eq_assemble`: a formed present is the assembly of its bearer and its channel);
* formation is a condition on the **channel against the installed data only** (`ChanOk`: every member's
  domain condition and the balance of the derived responses); this is the *only* joint condition
  (`valid_assemble_iff`), the pooled condition at a shared potential;
* a segment is the assembly of a bearer and a **channel history**, and it is admissible iff the channel
  is `ChanOk` at every instant and the regularity law holds (`orgDyn_fnSeg_iff`); every admissible segment
  is of this form on its interval (`agree_fnSeg`);
* completion is unique iff the channel is uniquely determined by the reference at a bearer
  (`completionUnique_iff_sigma`).

So what independently supplied members contribute is exactly (installed datum, response law) per member;
the rest of a formed history is the channel history.  This is a reduction of the joint-compatibility
content to ONE predicate `ChanOk` on a channel history.  It does not by itself say that such a history
exists or is regular: existence and regularity from member-level data is the job of a *selector* with
proved properties (`ASIMath.MonotoneBalance` and the interpretation modules), and the regularity law
`Lreg` is still supplied (its discharge is exercised in the consumers).

Scope: fixed-organization segments, as in `MemberAssembly`.  No claim that `ChanOk` is satisfiable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u v

/-- A **functional** organized whole: each member's law determines its response from its own installed
datum and the shared channel `(x, σ)`; the law may also carry a domain condition on those. -/
structure Functional (W : OWhole) where
  resp : ∀ b, W.St b → W.X → W.S → W.V b
  dom : ∀ b, W.St b → W.X → W.S → Prop
  law_iff : ∀ b d x σ v, W.law b d x σ v ↔ dom b d x σ ∧ v = resp b d x σ

namespace Functional

variable {W : OWhole} (F : Functional W)
include F

/-- The responses of the members of `G`, computed by their own laws from the installed data and a channel. -/
def respOf (G : W.O) (a : Asg W.St (W.mem G)) (c : OChan W) : ∀ b, W.mem G b → W.V b :=
  fun b h => F.resp b (a b h) c.x c.σ

/-- **Channel-level formation**: every member's domain condition holds at the channel, and the derived
responses balance. -/
def ChanOk (G : W.O) (a : Asg W.St (W.mem G)) (c : OChan W) : Prop :=
  (∀ b (h : W.mem G b), F.dom b (a b h) c.x c.σ) ∧ W.bal G c.x a (F.respOf G a c)

/-- The present assembled from a bearer and a channel (responses derived). -/
def assemble (G : W.O) (a : Asg W.St (W.mem G)) (c : OChan W) : OPres W :=
  ⟨G, c.x, a, c.σ, F.respOf G a c⟩

/-- **Formation of an assembled present is channel-level formation.** -/
theorem valid_assemble_iff (G : W.O) (a : Asg W.St (W.mem G)) (c : OChan W) :
    (F.assemble G a c).Valid ↔ F.ChanOk G a c := by
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨fun b h => ((F.law_iff _ _ _ _ _).1 (hl b h)).1, hb⟩
  · rintro ⟨hd, hb⟩
    exact ⟨fun b h => (F.law_iff _ _ _ _ _).2 ⟨hd b h, rfl⟩, hb⟩

/-- **A formed present is the assembly of its bearer and its channel**: the responses are derived. -/
theorem eq_assemble {p : OPres W} (hp : p.Valid) : p = F.assemble p.G p.a p.chan := by
  rcases p with ⟨G, x, a, σ, r⟩
  obtain ⟨hl, _⟩ := hp
  have hr : r = F.respOf G a ⟨x, σ⟩ := by
    funext b h
    exact ((F.law_iff _ _ _ _ _).1 (hl b h)).2
  simp only [assemble, OPres.chan]
  rw [← hr]

theorem assemble_congr {G' G : W.O} {a' : Asg W.St (W.mem G')} {a : Asg W.St (W.mem G)} (c : OChan W)
    (h : (⟨G', a'⟩ : Σ G : W.O, Asg W.St (W.mem G)) = ⟨G, a⟩) :
    F.assemble G' a' c = F.assemble G a c := by
  cases h
  rfl

/-- **Interface determination.**  Formed presents with the same bearer and the same channel are equal. -/
theorem eq_of_chan {p q : OPres W} (hp : p.Valid) (hq : q.Valid) (hb : p.bearer = q.bearer)
    (hc : p.chan = q.chan) : p = q := by
  rw [F.eq_assemble hp, F.eq_assemble hq, hc]
  exact F.assemble_congr _ hb

/-- **Unique completion is uniqueness of the channel's shared assignment** at a bearer and a reference. -/
theorem completionUnique_iff_sigma :
    CompletionUnique W ↔ ∀ p q : OPres W, p.Valid → q.Valid → p.bearer = q.bearer → p.x = q.x →
      p.σ = q.σ := by
  constructor
  · intro h p q hp hq hb hx
    exact congrArg OPres.σ (h p q hp hq hb hx)
  · intro h p q hp hq hb hx
    refine F.eq_of_chan hp hq hb ?_
    have := h p q hp hq hb hx
    simp only [OPres.chan, this, hx]

/-! ### Segments of a functional whole: a bearer and a channel history -/

section Segs
variable {T : Type u} [LE T] [Std.IsLinearOrder T]

/-- The behaviour assembled from a bearer and a channel history. -/
def fnSeg (G : W.O) (a : Asg W.St (W.mem G)) (ch : T → OChan W) : T → OPres W :=
  fun t => F.assemble G a (ch t)

theorem fnSeg_bearer (G : W.O) (a : Asg W.St (W.mem G)) (ch : T → OChan W) (t : T) :
    (F.fnSeg G a ch t).bearer = ⟨G, a⟩ := rfl

variable {al : Allowed W} {Lreg : ILaw T (OPres W)}
  {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)}

/-- **A segment of a functional whole is a bearer and a channel history.**  The assembled behaviour is
admissible iff the channel is `ChanOk` against the installed data at every instant and the regularity law
holds.  The member responses are not supplied: they are derived. -/
theorem orgDyn_fnSeg_iff {s e : T} (G : W.O) (a : Asg W.St (W.mem G)) (ch : T → OChan W) :
    (orgDyn al Lreg hunit).L.Adm s e (F.fnSeg G a ch) ↔
      (∀ t, s ≤ t → t ≤ e → F.ChanOk G a (ch t)) ∧ Lreg.Adm s e (F.fnSeg G a ch) := by
  constructor
  · rintro ⟨hv, _, hr⟩
    exact ⟨fun t h1 h2 => (F.valid_assemble_iff G a (ch t)).1 (hv t h1 h2), hr⟩
  · rintro ⟨hok, hr⟩
    exact ⟨fun t h1 h2 => (F.valid_assemble_iff G a (ch t)).2 (hok t h1 h2), fun t _ _ => rfl, hr⟩

/-- **Every admissible segment is, on its interval, the assembly of its bearer and its channel history.** -/
theorem agree_fnSeg {s e : T} {p : T → OPres W} (hp : (orgDyn al Lreg hunit).L.Adm s e p) :
    Agree s e p (F.fnSeg (p s).G (p s).a (fun t => (p t).chan)) := by
  intro t h1 h2
  refine (F.eq_assemble (hp.1 t h1 h2)).trans ?_
  exact F.assemble_congr _ (hp.2.1 t h1 h2)

/-- Two admissible segments with the same bearer and the same channel history agree: the member
responses add no information. -/
theorem seg_eq_of_chan {s e : T} {p q : T → OPres W} (hp : (orgDyn al Lreg hunit).L.Adm s e p)
    (hq : (orgDyn al Lreg hunit).L.Adm s e q) (hb : (p s).bearer = (q s).bearer)
    (hc : ∀ t, s ≤ t → t ≤ e → (p t).chan = (q t).chan) : Agree s e p q := by
  intro t h1 h2
  refine F.eq_of_chan (hp.1 t h1 h2) (hq.1 t h1 h2) ?_ (hc t h1 h2)
  exact (hp.2.1 t h1 h2).trans (hb.trans (hq.2.1 t h1 h2).symm)

end Segs

end Functional

end ASIMath
