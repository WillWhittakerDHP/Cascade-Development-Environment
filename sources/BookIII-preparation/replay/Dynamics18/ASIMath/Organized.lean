import ASIMath.Move
import ASIMath.Whole
import ASIMath.Run
import ASIMath.Context

/-!
# ASIMath.Organized — organized wholes whose membership varies; segments; membership events

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Core Lean only.  Generic: no bearing, heat or other physical narrative.

## The abstract account (Level 1: generic structure)

* **Participants and organizations.**  Participant identifiers `B`; organizations `O`, each with a
  membership `mem G ⊆ B`.  Members carry heterogeneous installed data `St b` (a dependent family:
  participants need not share a carrier).  A *borne condition* of an organization is a dependent
  assignment `Asg St (mem G)`; a non-member has no coordinate.  (`ASIMath.Move.Asg`.)
* **Law, shared assignment, joint balance.**  `law b d x σ v`: a member with datum `d` may respond `v` at
  the *shared* assignment `σ` and exogenous reference `x` (no single member bears `σ`).  `bal G x a r`: the members' responses
  `r` balance for organization `G`, exogenous reference `x` (a context channel, *not* part of the
  organization) and installed data `a`.
* **Formed present** (`OPres`, `OPres.Valid`): an organization, an exogenous reference, a borne
  condition, a shared assignment and responses such that *every member's law holds at the same σ and
  the responses balance*.  Valid is *defined* by these two conjuncts; it is not an assumed predicate.
  Formation makes sense at a single instant (no interval is mentioned).
* **Segments** (`orgDyn`): formation holds throughout; the *bearer* (organization together with the
  installed data) is constant; the exogenous reference, shared assignment and responses vary subject
  to a regularity law.  An organization can change only at an event (`Run.org_changed`).
* **Events** (`OEvent`): both presents valid; exogenous reference kept; the borne condition moves by a
  supplied R11 transport `Tr m` (framed change of preserved members, supplied admission condition `ini`
  of a member that enters, removal of a member that leaves).  The shared assignment and responses are
  *not* declared to persist: they are re-established by formation at the new organization.  An event
  is a modelling convention relating two presents at one instant; it asserts nothing about how long a
  physical reconfiguration takes.

## Connections inside the extension

* `OEvent` is exactly an R11 `PStep` of the present-condition presentation `OWhole.presAt x`
  (`oevent_iff_pstep`); consecutive events compose through one shared valid intermediate present
  (`oevent_seq_iff`, reusing R11 `seq_pstep_iff`, with its side condition).
* Admission and removal: `OEvent.admission` (an admitted member satisfies the supplied `ini`).
* `Whole.toOWhole`: R13's `Whole` with all members active is the static special case
  (`toOWhole_valid_iff`); membership change is exactly what `OWhole` adds.

Nothing here claims existence of a formed present, uniqueness of the completion, or that a stipulated
`ini` is physically attainable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u v

/-- An organized whole: participants, organizations with memberships, heterogeneous installed data,
a shared assignment type, heterogeneous responses, a member law and a joint balance. -/
structure OWhole where
  B : Type
  O : Type
  mem : O → B → Prop
  X : Type
  St : B → Type
  S : Type
  V : B → Type
  law : ∀ b, St b → X → S → V b → Prop
  bal : ∀ G : O, X → (∀ b, mem G b → St b) → (∀ b, mem G b → V b) → Prop

namespace OWhole

variable (W : OWhole)

/-- The one-site organization system of `W` (R11 vocabulary): the single site is the whole itself, to
which every member is attached. -/
def os : OrgSys W.B Unit where
  O := W.O
  gph := fun G => ⟨W.mem G, fun b _ => W.mem G b, fun _ _ h => h⟩

end OWhole

/-- A present of an organized whole: organization, exogenous reference, borne condition, shared
assignment and responses of the members. -/
structure OPres (W : OWhole) where
  G : W.O
  x : W.X
  a : Asg W.St (W.mem G)
  σ : W.S
  r : ∀ b, W.mem G b → W.V b

/-- **Formation.**  Every member's law holds at the *same* shared assignment, and the responses
balance.  Neither conjunct alone forms a present. -/
def OPres.Valid {W : OWhole} (p : OPres W) : Prop :=
  (∀ b (h : W.mem p.G b), W.law b (p.a b h) p.x p.σ (p.r b h)) ∧ W.bal p.G p.x p.a p.r

/-- The bearer of a present: the organization with its installed data.  Constant on a segment. -/
def OPres.bearer {W : OWhole} (p : OPres W) : Σ G : W.O, Asg W.St (W.mem G) := ⟨p.G, p.a⟩

/-! ## Presents as R11 present conditions -/

/-- The static present-condition presentation of `W` at an exogenous reference `x` (R11 `Pres`, one
site).  The re-formed part is `(σ, r)`. -/
def OWhole.presAt (W : OWhole) (x : W.X) : Pres W.os (fun b => W.St b) where
  Op := fun G => W.S × (∀ b, W.mem G b → W.V b)
  valid := fun G a op => OPres.Valid (W := W) ⟨G, x, a, op.1, op.2⟩
  Dsc := W.O
  sdesc := fun G _ => G
  ok := fun G _ a => ∃ op : W.S × (∀ b, W.mem G b → W.V b),
    OPres.Valid (W := W) ⟨G, x, a, op.1, op.2⟩
  real_iff := fun G a => ⟨fun h _ => h, fun h => h ()⟩
  ok_local := by
    intro G H s a a' hd _ ha
    have hGH : G = H := hd
    subst hGH
    have haa : a = a' := by
      funext b hb
      exact ha b hb hb hb
    subst haa
    exact Iff.rfl

/-! ## Events -/

section Events
variable {W : OWhole}

/-- A family of *allowed* moves (the supplied operation semantics of the reconfigurations under
consideration). -/
abbrev Allowed (W : OWhole) := ∀ G H : W.O, Mv W.os W.St G H → Prop

/-- **Event.**  Both presents valid, exogenous reference kept, and the borne condition moves by an
allowed transport.  The re-formed part is *not* carried across: it is re-established by formation. -/
def OEvent (al : Allowed W) (p q : OPres W) : Prop :=
  p.Valid ∧ q.Valid ∧ q.x = p.x ∧ ∃ m : Mv W.os W.St p.G q.G, al p.G q.G m ∧ Tr m p.a q.a

theorem OEvent.valid {al : Allowed W} {p q : OPres W} (h : OEvent al p q) : p.Valid ∧ q.Valid :=
  ⟨h.1, h.2.1⟩

/-- **Admission.**  A member present after an event but absent before it satisfies the supplied
admission condition of the move that effected the event. -/
theorem OEvent.admission {al : Allowed W} {p q : OPres W} (h : OEvent al p q) {b : W.B}
    (hq : W.mem q.G b) (hp : ¬ W.mem p.G b) :
    ∃ m : Mv W.os W.St p.G q.G, al p.G q.G m ∧ m.ini b (q.a b hq) := by
  obtain ⟨_, _, _, m, hm, t⟩ := h
  exact ⟨m, hm, t.2 b hq hp⟩

/-- **Preserved members change only as the move allows**; with a framed move they keep their datum. -/
theorem OEvent.preserved {al : Allowed W} {p q : OPres W} (h : OEvent al p q) {b : W.B}
    (hp : W.mem p.G b) (hq : W.mem q.G b) :
    ∃ m : Mv W.os W.St p.G q.G, al p.G q.G m ∧ m.chg b (p.a b hp) (q.a b hq) := by
  obtain ⟨_, _, _, m, hm, t⟩ := h
  exact ⟨m, hm, t.1 b hp hq⟩

/-- An event is exactly an R11 `PStep` of `presAt x` (with the exogenous reference kept). -/
theorem oevent_iff_pstep (al : Allowed W) (p q : OPres W) :
    OEvent al p q ↔ q.x = p.x ∧ ∃ m : Mv W.os W.St p.G q.G, al p.G q.G m ∧
      PStep (W.presAt p.x) m p.a ⟨p.σ, p.r⟩ q.a ⟨q.σ, q.r⟩ ∧ True := by
  constructor
  · rintro ⟨hp, hq, hx, m, hm, t⟩
    refine ⟨hx, m, hm, ⟨hp, t, ?_⟩, trivial⟩
    show OPres.Valid (W := W) ⟨q.G, p.x, q.a, q.σ, q.r⟩
    have : q = ⟨q.G, q.x, q.a, q.σ, q.r⟩ := rfl
    rw [← hx]
    exact hq
  · rintro ⟨hx, m, hm, ⟨hp, t, hq⟩, _⟩
    refine ⟨hp, ?_, hx, m, hm, t⟩
    show OPres.Valid (W := W) ⟨q.G, q.x, q.a, q.σ, q.r⟩
    rw [hx]
    exact hq

/-- **Composition of two events through ONE shared valid intermediate present** (R11
`seq_pstep_iff`): two successive events exist exactly when both end presents are valid and some
intermediate borne condition is realizable and linked by both transports.  Independently possible
endpoints do not give this. -/
theorem oevent_seq_iff (x : W.X) {G H K : W.O} (m₁ : Mv W.os W.St G H) (m₂ : Mv W.os W.St H K)
    (a : Asg W.St (W.mem G)) (s : W.S × (∀ b, W.mem G b → W.V b))
    (a'' : Asg W.St (W.mem K)) (s'' : W.S × (∀ b, W.mem K b → W.V b)) :
    (∃ a' s', PStep (W.presAt x) m₁ a s a' s' ∧ PStep (W.presAt x) m₂ a' s' a'' s'') ↔
      (W.presAt x).valid G a s ∧ (W.presAt x).valid K a'' s'' ∧
        ∃ a' : Asg W.St (W.mem H), Tr m₁ a a' ∧ Tr m₂ a' a'' ∧ Realizable (W.presAt x) H a' :=
  seq_pstep_iff (W.presAt x) m₁ m₂ a s a'' s''

end Events

/-! ## Dynamics of an organized whole -/

section Dynamics
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- Dynamics of an organized whole: segments are formed throughout, keep the bearer (organization and
installed data) fixed and satisfy a regularity law `Lreg` (a hypothesis on the varying channels);
events are `OEvent`s.  `Lreg` must be vacuous for constant behaviours at one instant. -/
def orgDyn (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)) : Dyn T (OPres W) :=
  Dyn.ofFormation (T := T) OPres.Valid
    (ILaw.inf (ConstOn OPres.bearer) Lreg) (OEvent al) hunit' (fun h => h.valid)
where
  hunit' : ∀ (a : T) (p : OPres W), p.Valid →
      (ILaw.inf (ConstOn (T := T) OPres.bearer) Lreg).Adm a a (fun _ => p) :=
    fun a p hp => ⟨constOn_unit OPres.bearer a p, hunit a p hp⟩

/-- **An organization changes only at an event.**  If a run of an organized whole ends at a different
organization than it started, some event of the run relates valid presents (and the organization is
constant on every segment). -/
theorem Run.org_changed {al : Allowed W} {Lreg : ILaw T (OPres W)}
    {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)} {a c : T}
    {p q : OPres W} (r : Run (orgDyn al Lreg hunit) a c p q) (hne : p.G ≠ q.G) :
    ∃ p' q' : OPres W, OEvent al p' q' := by
  induction r with
  | @seg a b f hab h =>
    exfalso
    have hc := h.2.1 b hab (tle_refl b)
    have e : (f b).bearer = (f a).bearer := hc
    exact hne (congrArg Sigma.fst e).symm
  | ev h => exact ⟨_, _, h⟩
  | @seq a b c x y z _ _ ih₁ ih₂ =>
    by_cases h : x.G = y.G
    · exact ih₂ (fun h' => hne (h.trans h'))
    · exact ih₁ h

end Dynamics

/-! ## R13's `Whole` is the static all-active special case -/

/-- An R13 `Whole` with every member active, as an organized whole with a single organization per
exogenous reference (`O := W.X`, no membership change; the exogenous reference of the present is
the organization itself, so `X := Unit`). -/
def Whole.toOWhole (W : Whole) (hact : ∀ m, W.act m) : OWhole where
  B := W.M
  O := W.X
  mem := fun _ m => W.act m
  X := Unit
  St := fun _ => W.D
  S := W.S
  V := fun _ => W.V
  law := fun _ d _ σ v => W.law d σ v
  bal := fun G _ a r => W.bal G (fun m => W.bd (a m (hact m))) (fun m => r m (hact m))

/-- **R13 formation is organized-whole formation in the all-active static case.**  For a context `c`,
`Formed` of the relocated `Whole` is exactly `OPres.Valid` of the corresponding organized present. -/
theorem Whole.toOWhole_valid_iff (W : Whole) (hact : ∀ m, W.act m) (c : Cx W) (σ : W.S)
    (r : W.M → W.V) :
    W.Formed c σ r ↔
      OPres.Valid (W := W.toOWhole hact) ⟨c.exo, (), fun m _ => c.dat m, σ, fun m _ => r m⟩ :=
  Iff.rfl

end ASIMath
