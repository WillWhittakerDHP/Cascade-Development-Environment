import ASIMath.Organized
import ASIMath.Shape

/-!
# ASIMath.MemberAssembly — assembling member histories, on a common shape, into a formed whole

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 construction.  Verification and review scope: the MathDev-05 account.  Core Lean only; generic over an `OWhole` (no physics).

## The account

A formed present of an organized whole (`OPres`) has **two kinds of parts** that this file separates:

* the **shared channel** `OChan = (exogenous reference x, shared assignment σ)` — a single witness
  that every member reads (no member bears σ);
* the **member conditions** `Conds W G`: for each member `b` *of the organization `G`*, its installed
  datum and its response.  The type is indexed by membership: **a member absent from `G` has no
  condition**, so nothing is installed or responded on its behalf (no fictitious data to complete a
  fixed product).

`OPres.assemble G c m` builds a present from a channel and member conditions; `OPres.chan` and
`OPres.conds` restrict.  They are inverse (`assemble_chan_conds`, `chan_assemble`, `conds_assemble`,
all by structure eta): the present *is* a channel with member conditions, and nothing else.  In
particular, **in this representation, a whole carries no state above its channel and its compatible members**
(a fact about the structure `OPres`, not a physical claim of absence of further state).  Relation to the
component layer: `OChan` is ONE channel for the whole, i.e. the one-component case of `ASIMath.Components`
(`OPres.valid_iff_compAt`); per-component channels and their assembly are not built.

**Segments.**  A `SegHist G` is a channel history and, for each member of `G`, an *independently
supplied* member-condition history.  `SegHist.beh` assembles it into a behaviour of presents.
`orgDyn_seg_iff_assembly` identifies admissibility of that behaviour in `orgDyn` with exactly four things: every
member's own law along the history *at the shared channel*; the **joint balance** at every instant;
the installed data fixed over the segment; and the regularity law.  The joint-compatibility condition
is the shared channel (built into the construction: one σ-history read by every member) together with
the balance — both **pointwise** laws, hence interval laws with restriction/gluing (`Throughout`),
which also constrain a zero-length interval.  (`CellOnlyAdm` of `ASIMath.Interval` is the contrast; see
`cellOnly_not_glue` below: an all-pairs condition need not even glue.  This connector is *instantaneous*: it
cannot express R06's start-of-cell or end-of-cell cell connectors, which are outside this layer and for which
no bridge is built.)

**What is and is not content (honest scope).**  `OWhole.law`, `OWhole.bal` and the regularity law `Lreg` are
supplied and **unrestricted**: with `law := True`, `bal := (the whole law)` and `Lreg := (the whole interval
law)` the iff of `orgDyn_seg_iff_assembly` holds trivially.  So `orgDyn_seg_iff_assembly`, `oevent_members`
and the round-trip equations are definitional unfoldings (useful equipment, not a characterization of a
restricted connector class); no structured class of balances (flow/conservation form, locality,
monotonicity) is stated here.  The non-definitional content is: restriction of an admissible segment to
member histories (`exists_segHist`, `orgDyn_seg_restrict`, using that the organization is constant on a
segment); the shape-level chaining through ONE shared present per cut (`asmRun_iff_shapeRun`,
`run_iff_asm`, `asm_seg_evt_seg`); that members absent from an organization carry no condition; and, for
witness compatibility, `seg_ref_ext` and `ASIMath.WitnessCoordination`.

**Restriction.**  Every admissible segment is the assembly of its member histories
(`exists_segHist`); the assembly of independently supplied histories is admissible iff the four
conditions hold.  So admissibility *is* the member laws plus joint compatibility
(`orgDyn_seg_iff_assembly`) — an unfolding, as stated above.  A restricted compatibility structure with content
(functional members, a pooled slope-bounded balance, derived existence, uniqueness and rate regularity) is built
downstream in `ASIMath.ChannelAssembly`, `ASIMath.MonotoneBalance` and `ASIMath.ChannelFit`.

**Shapes.**  On the shape of `ASIMath.Shape`, `MPiece` places member data on each piece: a segment piece
carries a `SegHist`, an event piece carries the member conditions (as the two presents) before and
after the instant.  `AsmRun` chains the pieces through shared cut presents.
`asmRun_iff_shapeRun` : *a run of the whole over a shape exists iff member data on that shape
assemble through shared cut presents* (`run_iff_asm` for runs).  An event
(`oevent_members`) is a joint present before and after (both formed), the reference kept, and a
transport that is, member by member, a lawful change for members present both sides, an admission
premise for each member that enters, and nothing for a member that leaves.

**Existence is ONE selection that is pointwise a completion and regular** (not a demonstrated need to choose witnesses together).  `exists_seg_iff_selection`: a segment
with prescribed bearer and reference trace exists iff there is ONE selection (σ-history with
responses) that is pointwise a completion and satisfies the regularity law (this iff is itself an unfolding
of admissibility).  What is *demonstrated*: (i) when completion is NOT unique, the segment is not determined by
bearer and reference, and pointwise-valid selections need not be regular —
`ASIMath.WitnessCoordination` (an abstract instance where both `σ = 1` and `σ = 2` complete and the alternating
choice is a formed present at every instant but not a segment; its regime-jump theorem is regime change versus
regularity, not coordination; an instance where an early choice is forced is NOT built); (ii) in the two interpreted wholes completion is unique, so no consumer has a genuine choice;
`ASIInterp.ThermalR.pointwise_not_segment` shows only that formed presents at every instant (with a
discontinuous reference) do not give a regular history, by the interaction of a rate law, the reference trace
and unique completion — it is not a failure of member compatibility (that is `Components.member_possible_not_component_formed`
at one instant).  Unique completion makes the segment determined by bearer and reference trace
(`seg_ref_ext`; instances `ASIInterp.ThermalR.thermal_seg_determined`,
`ASIInterp.BearingR.bearing_seg_determined`).

Scope.  Only fixed-organization segments and explicitly supplied shapes.  Per-member event
*locality* of the allowed transport is the interpretation's supplied premise; the generic account does
not derive that a global `Allowed` is a product of member-level allowances.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u v

/-! ## 1. Channel and member conditions -/

section Members
variable {W : OWhole}

/-- A member's own condition: its installed datum and its response.  Exists only for a member. -/
abbrev OWhole.Cond (W : OWhole) (b : W.B) : Type := W.St b × W.V b

/-- The channel shared by all members of a present: exogenous reference and shared assignment. -/
structure OChan (W : OWhole) where
  x : W.X
  σ : W.S

/-- The conditions of the members of organization `G` (indexed by membership). -/
abbrev Conds (W : OWhole) (G : W.O) : Type := ∀ b, W.mem G b → W.Cond b

/-- The channel of a present. -/
def OPres.chan (p : OPres W) : OChan W := ⟨p.x, p.σ⟩

/-- The member conditions of a present. -/
def OPres.conds (p : OPres W) : Conds W p.G := fun b h => (p.a b h, p.r b h)

/-- Assemble a present from an organization, a shared channel and member conditions. -/
def OPres.assemble (G : W.O) (c : OChan W) (m : Conds W G) : OPres W :=
  ⟨G, c.x, fun b h => (m b h).1, c.σ, fun b h => (m b h).2⟩

/-- **A present is its channel and its member conditions, and nothing else.** -/
theorem OPres.assemble_chan_conds (p : OPres W) : OPres.assemble p.G p.chan p.conds = p := rfl

theorem OPres.chan_assemble (G : W.O) (c : OChan W) (m : Conds W G) :
    (OPres.assemble G c m).chan = c := by cases c; rfl

theorem OPres.conds_assemble (G : W.O) (c : OChan W) (m : Conds W G) :
    (OPres.assemble G c m).conds = m := rfl

/-- The joint balance of the members' conditions at a reference. -/
def JointBal (W : OWhole) (G : W.O) (x : W.X) (m : Conds W G) : Prop :=
  W.bal G x (fun b h => (m b h).1) (fun b h => (m b h).2)

/-- **Formation of an assembled present = every member's own law at the shared channel + the joint
balance.**  Neither conjunct alone forms a present. -/
theorem valid_assemble_iff (G : W.O) (c : OChan W) (m : Conds W G) :
    (OPres.assemble G c m).Valid ↔
      (∀ b (h : W.mem G b), W.law b (m b h).1 c.x c.σ (m b h).2) ∧ JointBal W G c.x m :=
  Iff.rfl

/-- Equality of presents: same organization, reference, assignment, and member-wise equal data and
responses (a non-member contributes nothing to compare). -/
theorem OPres.ext' {p q : OPres W} (hG : p.G = q.G) (hx : p.x = q.x) (hσ : p.σ = q.σ)
    (ha : ∀ b (hp : W.mem p.G b) (hq : W.mem q.G b), p.a b hp = q.a b hq)
    (hr : ∀ b (hp : W.mem p.G b) (hq : W.mem q.G b), p.r b hp = q.r b hq) : p = q := by
  cases p; cases q
  simp only at hG hx hσ ha hr
  subst hG hx hσ
  have h1 : _ = _ := funext fun b => funext fun h => ha b h h
  have h2 : _ = _ := funext fun b => funext fun h => hr b h h
  subst h1 h2
  rfl

end Members

/-! ## 2. Segments: independently supplied member histories at one organization -/

section Segments
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- Member histories on a segment of organization `G`: ONE shared channel history and, for each member
of `G` only, an independently supplied history of its own condition. -/
structure SegHist (T : Type u) (W : OWhole) (G : W.O) where
  ch : T → OChan W
  m : ∀ b, W.mem G b → T → W.Cond b

/-- The behaviour of presents obtained by assembling the member histories at every instant. -/
def SegHist.beh {G : W.O} (h : SegHist T W G) : T → OPres W :=
  fun t => OPres.assemble G (h.ch t) (fun b hb => h.m b hb t)

/-- Restriction after assembly returns the channel and the member histories (literally). -/
theorem SegHist.restrict_beh {G : W.O} (h : SegHist T W G) (t : T) :
    (h.beh t).chan = h.ch t ∧ (h.beh t).conds = (fun b hb => h.m b hb t) :=
  ⟨OPres.chan_assemble _ _ _, rfl⟩

/-- **Assembly after restriction (up to agreement on the interval).**  (`SegHist.m` is total over `T`; at
instants outside `[a,c]`, or where the organization differs, the stored values are filler and no theorem
reads them.)  A behaviour whose organization is
constant on `[a,c]` is, on `[a,c]`, the assembly of its channel history and its member histories. -/
theorem exists_segHist {a c : T} {p : T → OPres W} (hac : a ≤ c)
    (hG : ∀ t, a ≤ t → t ≤ c → (p t).G = (p a).G) :
    ∃ h : SegHist T W (p a).G, Agree a c p h.beh := by
  classical
  refine ⟨⟨fun t => (p t).chan, fun b hb t =>
    if hm : W.mem (p t).G b then ((p t).a b hm, (p t).r b hm) else ((p a).a b hb, (p a).r b hb)⟩, ?_⟩
  intro t h1 h2
  have hGt := hG t h1 h2
  refine OPres.ext' (by simpa [SegHist.beh, OPres.assemble] using hGt) rfl rfl ?_ ?_
  · intro b hp hq
    have hm : W.mem (p t).G b := hp
    simp [SegHist.beh, OPres.assemble, dif_pos hm]
  · intro b hp hq
    have hm : W.mem (p t).G b := hp
    simp [SegHist.beh, OPres.assemble, dif_pos hm]

/-- Two assemblies that agree on `[a,c]` have the same channel and member histories there. -/
theorem segHist_unique {a c : T} {G : W.O} {h h' : SegHist T W G}
    (hag : Agree a c h.beh h'.beh) {t : T} (h1 : a ≤ t) (h2 : t ≤ c) :
    h.ch t = h'.ch t ∧ ∀ b (hb : W.mem G b), h.m b hb t = h'.m b hb t := by
  have e := hag t h1 h2
  simp only [SegHist.beh, OPres.assemble, OPres.mk.injEq, heq_eq_eq, true_and] at e
  obtain ⟨ex, ea, eσ, er⟩ := e
  refine ⟨?_, fun b hb => ?_⟩
  · cases hc : h.ch t
    cases hc' : h'.ch t
    simp only [hc, hc'] at ex eσ
    simp [ex, eσ]
  · have e1 := congrFun (congrFun ea b) hb
    have e2 := congrFun (congrFun er b) hb
    exact Prod.ext e1 e2

variable {al : Allowed W} {Lreg : ILaw T (OPres W)}
  {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)}

/-- **A zero-length segment is exactly a formed present.** -/
theorem orgDyn_unit_iff {a : T} (p : T → OPres W) :
    (orgDyn al Lreg hunit).L.Adm a a p ↔ (p a).Valid := by
  constructor
  · intro h
    exact h.1 a (tle_refl a) (tle_refl a)
  · intro h
    refine (orgDyn al Lreg hunit).L.ext (p := fun _ => p a) ?_
      ((orgDyn al Lreg hunit).unit a (p a) h)
    intro t h1 h2
    have : t = a := tle_antisymm h2 h1
    subst this
    rfl

/-- **Admissibility of an assembled segment = member laws + joint compatibility + regularity.**
For member histories supplied independently on a segment of organization `G`, the assembled behaviour
is admissible in `orgDyn` iff (1) every member's own law holds along its history at the SHARED channel,
(2) the joint balance holds at every instant, (3) the installed data are fixed over the segment, and
(4) the regularity law holds.  (1)–(3) are pointwise; (4) is the supplied regularity of the
varying channels.  A member of another organization has no history here. -/
theorem orgDyn_seg_iff_assembly {a c : T} {G : W.O} (h : SegHist T W G) :
    (orgDyn al Lreg hunit).L.Adm a c h.beh ↔
      (∀ t, a ≤ t → t ≤ c → ∀ b (hb : W.mem G b),
          W.law b (h.m b hb t).1 (h.ch t).x (h.ch t).σ (h.m b hb t).2) ∧
      (∀ t, a ≤ t → t ≤ c → JointBal W G (h.ch t).x (fun b hb => h.m b hb t)) ∧
      (∀ t, a ≤ t → t ≤ c → ∀ b (hb : W.mem G b), (h.m b hb t).1 = (h.m b hb a).1) ∧
      Lreg.Adm a c h.beh := by
  have hb : ∀ t, (h.beh t).bearer = (h.beh a).bearer ↔
      ∀ b (hb : W.mem G b), (h.m b hb t).1 = (h.m b hb a).1 := by
    intro t
    simp only [OPres.bearer, SegHist.beh, OPres.assemble, Sigma.mk.injEq, heq_eq_eq, true_and]
    constructor
    · intro e b hb'
      exact congrFun (congrFun e b) hb'
    · intro e
      exact funext fun b => funext fun hb' => e b hb'
  constructor
  · rintro ⟨hv, hc, hr⟩
    refine ⟨fun t h1 h2 b hb' => (hv t h1 h2).1 b hb', fun t h1 h2 => (hv t h1 h2).2,
      fun t h1 h2 => (hb t).1 (hc t h1 h2), hr⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun t ha hc' => ⟨h1 t ha hc', h2 t ha hc'⟩, fun t ha hc' => (hb t).2 (h3 t ha hc'), h4⟩

/-- **Restriction: every admissible segment is the assembly of its member histories.** -/
theorem orgDyn_seg_restrict {a c : T} {p : T → OPres W} (hac : a ≤ c)
    (hp : (orgDyn al Lreg hunit).L.Adm a c p) :
    ∃ h : SegHist T W (p a).G, Agree a c p h.beh ∧ (orgDyn al Lreg hunit).L.Adm a c h.beh := by
  have hG : ∀ t, a ≤ t → t ≤ c → (p t).G = (p a).G := fun t h1 h2 =>
    congrArg Sigma.fst (hp.2.1 t h1 h2)
  obtain ⟨h, hag⟩ := exists_segHist hac hG
  exact ⟨h, hag, (orgDyn al Lreg hunit).L.ext hag hp⟩

/-- **Existence needs ONE selection.**  A segment of `orgDyn` with the bearer `β` and the reference
trace `ξ` exists iff there is a single selection `q` — one behaviour of presents, hence one
shared-assignment history with its member responses — that is a completion (a formed present with
bearer `β` and reference `ξ t`) at every instant of `[a,c]` and satisfies the regularity law.  Members
that are formed at each instant need not give it (`pointwise_not_segment` in
`ASIInterp.AssemblyConsumers`, namespace `ASIInterp.ThermalR`): a regular *history* is needed. -/
theorem exists_seg_iff_selection {a c : T} (β : Σ G : W.O, Asg W.St (W.mem G)) (ξ : T → W.X) :
    (∃ p : T → OPres W, (orgDyn al Lreg hunit).L.Adm a c p ∧ (p a).bearer = β ∧
        ∀ t, a ≤ t → t ≤ c → (p t).x = ξ t) ↔
    ∃ q : T → OPres W, (q a).bearer = β ∧
      (∀ t, a ≤ t → t ≤ c → (q t).x = ξ t ∧ (q t).bearer = β ∧ (q t).Valid) ∧ Lreg.Adm a c q := by
  constructor
  · rintro ⟨p, hp, hb, hx⟩
    exact ⟨p, hb, fun t h1 h2 => ⟨hx t h1 h2, (hp.2.1 t h1 h2).trans hb, hp.1 t h1 h2⟩, hp.2.2⟩
  · rintro ⟨q, hb, hq, hr⟩
    refine ⟨q, ⟨fun t h1 h2 => (hq t h1 h2).2.2, fun t h1 h2 =>
      ((hq t h1 h2).2.1.trans hb.symm), hr⟩, hb, fun t h1 h2 => (hq t h1 h2).1⟩

/-- **Unique completion makes a segment determined by its bearer and reference trace**: two admissible
segments over `[a,c]` with the same bearer at `a` and the same reference trace agree on `[a,c]`, provided
completion is unique (valid presents with equal bearer and reference are equal). -/
theorem seg_ref_ext {a c : T} (hU : ∀ p p' : OPres W, p.Valid → p'.Valid → p.bearer = p'.bearer →
      p.x = p'.x → p = p')
    {p q : T → OPres W} (hp : (orgDyn al Lreg hunit).L.Adm a c p)
    (hq : (orgDyn al Lreg hunit).L.Adm a c q) (hb : (p a).bearer = (q a).bearer)
    (hx : ∀ t, a ≤ t → t ≤ c → (p t).x = (q t).x) : Agree a c p q := by
  intro t h1 h2
  refine hU _ _ (hp.1 t h1 h2) (hq.1 t h1 h2) ?_ (hx t h1 h2)
  exact (hp.2.1 t h1 h2).trans (hb.trans (hq.2.1 t h1 h2).symm)

end Segments

/-! ## 3. Placing member data on a common shape -/

section Shapes
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- A piece of a shape carrying member data: a segment piece carries independently supplied member
histories at one organization; an event piece carries the joint presents (channel and member
conditions) before and after the instant. -/
inductive MPiece (T : Type u) (W : OWhole) : Type (max u 1)
  | seg (a c : T) (G : W.O) (h : SegHist T W G) : MPiece T W
  | evt (a : T) (p q : OPres W) : MPiece T W

namespace MPiece

/-- The shape of the piece (the member data forgotten). -/
def shape : MPiece T W → Piece T
  | seg a c _ _ => Piece.seg a c
  | evt a _ _ => Piece.evt a

/-- The joint present at the start of the piece. -/
def start : MPiece T W → OPres W
  | seg a _ _ h => h.beh a
  | evt _ p _ => p

/-- The joint present at the end of the piece. -/
def stop : MPiece T W → OPres W
  | seg _ c _ h => h.beh c
  | evt _ _ q => q

/-- The piece is a lawful step of the organized dynamics. -/
def Ok (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)) : MPiece T W → Prop
  | seg a c _ h => a ≤ c ∧ (orgDyn al Lreg hunit).L.Adm a c h.beh
  | evt _ p q => OEvent al p q

end MPiece

/-- **Member data on a shape, chained through shared cut presents.**  The data of consecutive pieces meet
in ONE joint present (the end of one piece is the start of the next), each piece is a lawful step, and
the empty chain is a formed present. -/
def AsmRun (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)) :
    List (MPiece T W) → OPres W → OPres W → Prop
  | [], x, y => x = y ∧ x.Valid
  | m :: ms, x, y => m.start = x ∧ m.Ok al Lreg hunit ∧ AsmRun al Lreg hunit ms m.stop y

/-- **Assembly of member data on a shape = a run of the whole over that shape.**  A run of the organized
dynamics over the shape `sh` exists from `x` to `y` iff member data on `sh` (one `MPiece` per piece, of
exactly that shape) chain through shared cut presents from `x` to `y`.  The direction (←) is the
restriction of a run to member histories; (→) is assembly. -/
theorem asmRun_iff_shapeRun {al : Allowed W} {Lreg : ILaw T (OPres W)}
    {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)} :
    ∀ (sh : List (Piece T)) (x y : OPres W),
      ShapeRun (orgDyn al Lreg hunit) sh x y ↔
        ∃ ms : List (MPiece T W), ms.map MPiece.shape = sh ∧ AsmRun al Lreg hunit ms x y
  | [], x, y => by
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨ms, hms, h⟩
      cases ms with
      | nil => exact h
      | cons m ms => simp at hms
  | Piece.seg a b :: sh, x, y => by
    constructor
    · rintro ⟨p, hab, hp, hpa, hr⟩
      obtain ⟨h, hag, hadm⟩ := orgDyn_seg_restrict (al := al) (Lreg := Lreg) (hunit := hunit) hab hp
      have e1 : h.beh a = x := (hag a (tle_refl a) hab).symm.trans hpa
      have e2 : h.beh b = p b := (hag b hab (tle_refl b)).symm
      have hr' : ShapeRun (orgDyn al Lreg hunit) sh (h.beh b) y := by rw [e2]; exact hr
      obtain ⟨ms, hms, hasm⟩ := (asmRun_iff_shapeRun sh (h.beh b) y).1 hr'
      exact ⟨MPiece.seg a b (p a).G h :: ms, by simp [MPiece.shape, hms],
        e1, ⟨hab, hadm⟩, hasm⟩
    · rintro ⟨ms, hms, hasm⟩
      cases ms with
      | nil => simp at hms
      | cons m ms =>
        simp only [List.map_cons, List.cons.injEq] at hms
        obtain ⟨hm, hms⟩ := hms
        cases m with
        | evt a' p q => simp [MPiece.shape] at hm
        | seg a' c' G h =>
          simp only [MPiece.shape, Piece.seg.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          obtain ⟨hs, ⟨hab, hadm⟩, hr⟩ := hasm
          exact ⟨h.beh, hab, hadm, hs, (asmRun_iff_shapeRun sh _ y).2 ⟨ms, hms, hr⟩⟩
  | Piece.evt a :: sh, x, y => by
    constructor
    · rintro ⟨z, hE, hr⟩
      obtain ⟨ms, hms, hasm⟩ := (asmRun_iff_shapeRun sh z y).1 hr
      exact ⟨MPiece.evt a x z :: ms, by simp [MPiece.shape, hms], rfl, hE, hasm⟩
    · rintro ⟨ms, hms, hasm⟩
      cases ms with
      | nil => simp at hms
      | cons m ms =>
        simp only [List.map_cons, List.cons.injEq] at hms
        obtain ⟨hm, hms⟩ := hms
        cases m with
        | seg a' c' G h => simp [MPiece.shape] at hm
        | evt a' p q =>
          obtain ⟨hs, hE, hr⟩ := hasm
          have hs' : p = x := hs
          subst hs'
          exact ⟨q, hE, (asmRun_iff_shapeRun sh q y).2 ⟨ms, hms, hr⟩⟩

/-- **Segment ; event ; segment, with the member histories exposed.**  An admissible segment over `[a,b]`, an
event at `b`, and an admissible segment over `[b,c]` give member histories `h₁` (organization of the first
segment) and `h₂` (organization after the event) that agree with the segments, and the chain of the three
pieces is an assembly run through the shared presents `p a`, `p b`, `q b`, `q c`.  The pieces carry member
conditions only for the members of their own organization. -/
theorem asm_seg_evt_seg {al : Allowed W} {Lreg : ILaw T (OPres W)}
    {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)} {a b c : T}
    {p q : T → OPres W} (hab : a ≤ b) (hbc : b ≤ c)
    (hp : (orgDyn al Lreg hunit).L.Adm a b p) (hq : (orgDyn al Lreg hunit).L.Adm b c q)
    (e : OEvent al (p b) (q b)) :
    ∃ (h₁ : SegHist T W (p a).G) (h₂ : SegHist T W (q b).G),
      Agree a b p h₁.beh ∧ Agree b c q h₂.beh ∧
        (orgDyn al Lreg hunit).L.Adm a b h₁.beh ∧ (orgDyn al Lreg hunit).L.Adm b c h₂.beh ∧
        AsmRun al Lreg hunit [MPiece.seg a b (p a).G h₁, MPiece.evt b (p b) (q b),
          MPiece.seg b c (q b).G h₂] (p a) (q c) := by
  obtain ⟨h₁, hag₁, hadm₁⟩ := orgDyn_seg_restrict (al := al) (Lreg := Lreg) (hunit := hunit) hab hp
  obtain ⟨h₂, hag₂, hadm₂⟩ := orgDyn_seg_restrict (al := al) (Lreg := Lreg) (hunit := hunit) hbc hq
  have s1 : h₁.beh a = p a := (hag₁ a (tle_refl a) hab).symm
  have s2 : h₁.beh b = p b := (hag₁ b hab (tle_refl b)).symm
  have s3 : h₂.beh b = q b := (hag₂ b (tle_refl b) hbc).symm
  have s4 : h₂.beh c = q c := (hag₂ c hbc (tle_refl c)).symm
  refine ⟨h₁, h₂, hag₁, hag₂, hadm₁, hadm₂, ?_⟩
  refine ⟨s1, ⟨hab, hadm₁⟩, ?_⟩
  show AsmRun al Lreg hunit [MPiece.evt b (p b) (q b), MPiece.seg b c (q b).G h₂] (h₁.beh b) (q c)
  rw [s2]
  refine ⟨rfl, e, ?_⟩
  show AsmRun al Lreg hunit [MPiece.seg b c (q b).G h₂] (q b) (q c)
  refine ⟨s3, ⟨hbc, hadm₂⟩, ?_⟩
  show AsmRun al Lreg hunit [] (h₂.beh c) (q c)
  rw [s4]
  exact ⟨rfl, (orgDyn al Lreg hunit).formed hq c hbc (tle_refl c)⟩

/-- **Runs of an organized whole are assemblies of member data on a finite shape.** -/
theorem run_iff_asm {al : Allowed W} {Lreg : ILaw T (OPres W)}
    {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)} {a c : T}
    {x y : OPres W} :
    Run (orgDyn al Lreg hunit) a c x y ↔
      ∃ ms : List (MPiece T W), Shape.Spans a (ms.map MPiece.shape) c ∧ AsmRun al Lreg hunit ms x y := by
  rw [run_iff_shapeRun]
  constructor
  · rintro ⟨sh, hs, hr⟩
    obtain ⟨ms, hms, h⟩ := (asmRun_iff_shapeRun sh x y).1 hr
    exact ⟨ms, hms ▸ hs, h⟩
  · rintro ⟨ms, hs, h⟩
    exact ⟨ms.map MPiece.shape, hs, (asmRun_iff_shapeRun _ x y).2 ⟨ms, rfl, h⟩⟩

end Shapes

/-! ## 4. Events member by member -/

section EventMembers
variable {W : OWhole}

/-- **An event, member by member.**  An event between joint presents `p` and `q` is: both formed (their
member laws hold at their own shared channels and their balances hold), the reference kept, and ONE
allowed transport that is — for each member present on both sides — a lawful change of its datum,
and — for each member that enters — satisfaction of the supplied admission premise.  A member that
leaves is required nothing: it simply has no condition after.  The shared assignment and responses are
not required to persist. -/
theorem oevent_members {al : Allowed W} {p q : OPres W} :
    OEvent al p q ↔ p.Valid ∧ q.Valid ∧ q.x = p.x ∧
      ∃ m : Mv W.os W.St p.G q.G, al p.G q.G m ∧
        (∀ b (hp : W.mem p.G b) (hq : W.mem q.G b), m.chg b (p.a b hp) (q.a b hq)) ∧
        (∀ b (hq : W.mem q.G b), ¬ W.mem p.G b → m.ini b (q.a b hq)) :=
  Iff.rfl

end EventMembers

/-! ## 5. All-pairs conditions are not interval laws; pointwise connectors are -/

section CellVersusPoint
open ASIMath

/-- **An all-pairs condition need not satisfy gluing.**  (`CellOnlyAdm` quantifies over all pairs of
distinct instants of the interval, not over consecutive cells of a cut shape; R06's cell connectors, on
consecutive cells of a specified shape, are a different situation and are not covered.)  `C x y := (y = x + 1)` on `ℕ`-valued
behaviours holds on `[0,1]` and on `[1,2]` of `t ↦ t`, but not on `[0,2]`.  So `CellOnlyAdm C` is not
an `ILaw` in general: it cannot be used as a connector without a separate bridge.  By contrast a
pointwise connector `Throughout Φ` is an `ILaw` (`Throughout`) for every `Φ`, and constrains the
zero-length interval (`throughout_pt`). -/
theorem cellOnly_not_glue :
    ¬ ∀ {a b c : Nat} {p : Nat → Nat}, a ≤ b → b ≤ c →
        CellOnlyAdm (T := Nat) (fun x y => y = x + 1) a b p →
        CellOnlyAdm (T := Nat) (fun x y => y = x + 1) b c p →
        CellOnlyAdm (T := Nat) (fun x y => y = x + 1) a c p := by
  intro h
  have h1 : CellOnlyAdm (T := Nat) (fun x y => y = x + 1) 0 1 (fun t => t) := by
    intro s t hs hst ht hne
    show t = s + 1
    omega
  have h2 : CellOnlyAdm (T := Nat) (fun x y => y = x + 1) 1 2 (fun t => t) := by
    intro s t hs hst ht hne
    show t = s + 1
    omega
  have h3 : (2 : Nat) = 0 + 1 :=
    h (by omega) (by omega) h1 h2 0 2 (by omega) (by omega) (by omega) (by omega)
  omega

end CellVersusPoint

end ASIMath
