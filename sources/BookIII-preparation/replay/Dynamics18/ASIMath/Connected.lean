import ASIMath.Run
import ASIMath.Interface
import ASIMath.Context

/-!
# ASIMath.Connected — joint behaviours of several members, connectors over intervals, derived members

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Constructed in MathDev-04; its MathDev-04 frozen-candidate review (no selected originals or S5; report in the MathDev-04 return)
is preserved in custody.  Verification and review scope of this version: the MathDev-05 account.  Core Lean only.

## Why this file exists

`ASIMath.Formed.CutJoint` couples an outer relation to an inner account **only at declared cuts**: it
fixes a list of exposed boundary values and asks for one inner route through them.  Nothing there
constrains the interior of an interval or inner values that are not exposed.  The R06 source
(`ASI_Math_Core.lean`: `wholeLaw`, `wholeAdm_iff`, `pack_adm_iff`) supplies the missing relation
between a *whole* behaviour and *member* behaviours: a whole behaviour is admissible exactly when
every member projection is admissible and a **connector** holds on the whole behaviour over the
closed interval.  This file is a **related interval-law construction**, not a port: R06's connector is stated
on cut histories of a specified `SameShape` (it needs cell extensionality), whereas `J : ILaw` here must also
satisfy interval restriction and gluing (`ILaw.ext`, `ILaw.glue`, `ILaw.mono`).  Those are additional
requirements, not merely the removal of real-number notation, and no carrier map proves that the two history
accounts agree.  R06's common-shape packing (`SameShape`, `pack`) is not ported; the shape-level assembly for
organized wholes is `ASIMath.MemberAssembly`.

* `ILaw.pi`, `ILaw.joint`, `joint_adm_iff`, `joint_adm_pack`: product of member laws, with an
  interval connector `J : ILaw T (∀ j, S j)`.  Whole-first is sound for relational assembly
  (`joint_adm_member`); relational assembly of admissible member behaviours is the whole exactly when
  the connector holds (`joint_iff_free_and_connector`; `joint_top_iff` for the free connector).
  Locality, restriction and gluing are inherited (`joint_join_adm_iff`).
* `run_member`: a run of a joint dynamics projects to a run of every member dynamics whenever the
  joint segment law implies the member law, formation implies member formation, and every joint event
  either is a member event or leaves that member unchanged.  This is the *restriction* direction; it
  says nothing about assembling independently supplied member runs (that needs a common shape, as
  R06 `SameShape`, and a connector: independent member possibility is not joint formation; for organized
  wholes see `ASIMath.MemberAssembly`).
* `ILaw.lift`, `ILaw.graph`, `derived_adm_iff`, `derived_zero_length`, `derived_unique`: a *derived
  member* (R08 `Derive`): a coordinate defined by an evaluation of the others, admitted by the graph connector
  **throughout** the interval.  R08 already records the point limitation of its cell-law account
  (`zero_length_adm_iff`: at zero length the extended whole is admissible iff the physical one is) and repairs it
  by adding the explicit cut condition `DerivedCuts` (`Gx := Adm ∧ DerivedCuts`).  The throughout form here is a
  different, sound formation convention that constrains the derived coordinate at a zero-length interval as well;
  it is not a claim that R08 lacked an account of the limitation, nor that R08's construction is ported.
* `TraceImg`, `trace_replace_iff`: an outer context that reads the inner account through a readout of
  the whole segment *trace* (not only its end values) can replace the inner account exactly when
  the trace images agree.  A cut readout is the special case `cutRead`
  (`bRun_of_trace`); `cut_blind_to_hidden` exhibits two laws with the same images under the
  boundary `fst` that a readout of the hidden coordinate separates.  The separating readout is itself a
  cut readout of another coordinate, so this shows only that a boundary choice is blind to what it does
  not expose; it does NOT show that interior-of-segment readouts see more than all cut readouts.
  `trace_replace_iff` is the static image criterion on the subtype of admissible segments: one segment,
  no composition across segments or events.

Scope.  Everything is conditional on the supplied laws.  The statements concern one admissible
segment (and, for `run_member`, a run).  Assembling member histories on a common shape, with events, is
`ASIMath.MemberAssembly`; contexts that read inner values and the dynamics `Dyn.within` are
`ASIMath.Contextual` (`Dyn.restrict` is the case `κ = True`, `restrict_runs_iff_within`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v w

section Product
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {M : Type w} {S : M → Type v}

/-- The behaviour of member `i` read from a joint behaviour. -/
def memberBeh (i : M) (p : T → ∀ j, S j) : T → S i := fun t => p t i

/-- Pack member behaviours into a joint behaviour. -/
def packBeh (q : ∀ i, T → S i) : T → ∀ j, S j := fun t j => q j t

theorem memberBeh_packBeh (q : ∀ i, T → S i) (i : M) : memberBeh i (packBeh q) = q i := rfl

theorem packBeh_memberBeh (p : T → ∀ j, S j) : packBeh (fun i => memberBeh i p) = p := rfl

/-- The trivial law: every behaviour on every interval is admitted (the *free* connector). -/
def ILaw.top (T : Type u) (V : Type v) [LE T] : ILaw T V where
  Adm := fun _ _ _ => True
  ext := fun _ _ => trivial
  glue := fun _ _ _ _ => trivial
  mono := fun _ _ _ _ => trivial

/-- The independent product of member laws: every member projection is admissible. -/
def ILaw.pi (L : ∀ i, ILaw T (S i)) : ILaw T (∀ j, S j) where
  Adm a b p := ∀ i, (L i).Adm a b (memberBeh i p)
  ext := by
    intro a b p q h hp i
    exact (L i).ext (fun t h1 h2 => congrFun (h t h1 h2) i) (hp i)
  glue := by
    intro a b c p hab hbc h₁ h₂ i
    exact (L i).glue hab hbc (h₁ i) (h₂ i)
  mono := by
    intro a b a' b' p h1 h2 h3 hp i
    exact (L i).mono h1 h2 h3 (hp i)

/-- The joint law of the members `L` with the interval connector `J`: members admissible and the
connector holds on the whole behaviour over the closed interval. -/
def ILaw.joint (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j)) : ILaw T (∀ j, S j) :=
  ILaw.inf (ILaw.pi L) J

/-- **Joint admissibility unfolding** (the analogue, for `ILaw` connectors, of R06 `wholeAdm_iff`; definitional). -/
theorem joint_adm_iff (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j)) (a b : T)
    (p : T → ∀ j, S j) :
    (ILaw.joint L J).Adm a b p ↔ (∀ i, (L i).Adm a b (memberBeh i p)) ∧ J.Adm a b p :=
  Iff.rfl

/-- The same for member behaviours packed into one joint behaviour (R06 `pack_adm_iff`). -/
theorem joint_adm_pack (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j)) (a b : T)
    (q : ∀ i, T → S i) :
    (ILaw.joint L J).Adm a b (packBeh q) ↔ (∀ i, (L i).Adm a b (q i)) ∧ J.Adm a b (packBeh q) :=
  Iff.rfl

/-- **Whole-first is sound for relational assembly**, for every connector (R06 `adm_proj`). -/
theorem joint_adm_member {L : ∀ i, ILaw T (S i)} {J : ILaw T (∀ j, S j)} {a b : T}
    {p : T → ∀ j, S j} (h : (ILaw.joint L J).Adm a b p) (i : M) :
    (L i).Adm a b (memberBeh i p) :=
  h.1 i

/-- Under the free connector the joint law is the independent product (R06 `wholeAdm_free_iff`). -/
theorem joint_top_iff (L : ∀ i, ILaw T (S i)) (a b : T) (p : T → ∀ j, S j) :
    (ILaw.joint L (ILaw.top T _)).Adm a b p ↔ ∀ i, (L i).Adm a b (memberBeh i p) :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- **The missing hypothesis, named.**  Relational assembly of admissible members is the joint
behaviour exactly when the connector holds (R06 `whole_iff_relational_and_J`).  This is true by the
definition of `ILaw.joint` and for every connector: with an unrestricted connector every whole law is
the joint of free members and itself.  Content arises only from a restricted connector class (links,
shape, locality), which is not stated here.  The `joint_*` statements in this file are therefore
definitional unfoldings, not characterizations. -/
theorem joint_iff_free_and_connector (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j)) (a b : T)
    (p : T → ∀ j, S j) :
    (ILaw.joint L J).Adm a b p ↔ (ILaw.joint L (ILaw.top T _)).Adm a b p ∧ J.Adm a b p :=
  ⟨fun h => ⟨⟨h.1, trivial⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem memberBeh_join (i : M) (p q : T → ∀ j, S j) (c : T) :
    memberBeh i (join p q c) = join (memberBeh i p) (memberBeh i q) c := by
  funext t
  by_cases h : t ≤ c
  · show join p q c t i = join (memberBeh i p) (memberBeh i q) c t
    rw [join_le h, join_le h]
    rfl
  · show join p q c t i = join (memberBeh i p) (memberBeh i q) c t
    rw [join_gt h, join_gt h]
    rfl

/-- **Gluing of joint behaviours** at a shared cut: under the interface condition `p c = q c` the join
is jointly admissible iff each piece is (the shared present at the cut is the shared witness).  Stated
through members and the connector. -/
theorem joint_join_adm_iff (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j)) {a c b : T}
    {p q : T → ∀ j, S j} (hac : a ≤ c) (hcb : c ≤ b) (hfit : p c = q c) :
    (ILaw.joint L J).Adm a b (join p q c) ↔
      ((∀ i, (L i).Adm a c (memberBeh i p)) ∧ J.Adm a c p) ∧
      ((∀ i, (L i).Adm c b (memberBeh i q)) ∧ J.Adm c b q) :=
  ILaw.join_adm_iff (ILaw.joint L J) hac hcb hfit

end Product

/-! ## Runs of a joint dynamics restrict to member runs -/

section MemberRun
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {M : Type w} {S : M → Type v}

/-- Dynamics of a joint account built from its ingredients: segments are the joint law of the
members with a connector, formation and events are supplied. -/
def Dyn.joint (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j)) (Φ : (∀ j, S j) → Prop)
    (E : (∀ j, S j) → (∀ j, S j) → Prop)
    (hF : ∀ {a b : T} {p : T → ∀ j, S j}, (ILaw.joint L J).Adm a b p →
      ∀ t, a ≤ t → t ≤ b → Φ (p t))
    (hU : ∀ (a : T) (x : ∀ j, S j), Φ x → (ILaw.joint L J).Adm a a (fun _ => x))
    (hE : ∀ {x y}, E x y → Φ x ∧ Φ y) : Dyn T (∀ j, S j) where
  L := ILaw.joint L J
  Φ := Φ
  E := E
  formed := hF
  unit := hU
  ev_valid := hE

/-- **Restriction of a run to a member.**  A run of a joint dynamics `Dj` is a run of the member
dynamics `Di`, provided (i) the joint segment law implies the member law on the member's behaviour,
(ii) formation of a joint present gives formation of the member present, and (iii) every joint event
is a member event or leaves the member present unchanged.  The shared intermediate presents of the
joint run are the intermediate presents of the member run. -/
theorem run_member (i : M) {Dj : Dyn T (∀ j, S j)} {Di : Dyn T (S i)}
    (hL : ∀ {a b : T} {p : T → ∀ j, S j}, Dj.L.Adm a b p → Di.L.Adm a b (memberBeh i p))
    (hΦ : ∀ x, Dj.Φ x → Di.Φ (x i))
    (hE : ∀ x y, Dj.E x y → Di.E (x i) (y i) ∨ x i = y i)
    {a c : T} {x y : ∀ j, S j} (r : Run Dj a c x y) : Run Di a c (x i) (y i) := by
  induction r with
  | @seg a b p hab h => exact Run.seg hab (hL h)
  | @ev a x y h =>
    rcases hE x y h with h' | h'
    · exact Run.ev h'
    · rw [← h']
      exact Run.unit_of_valid (hΦ x (Dj.ev_valid h).1) a
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- For a `Dyn.joint` the segment hypothesis of `run_member` holds automatically. -/
theorem run_member_joint (i : M) (L : ∀ i, ILaw T (S i)) (J : ILaw T (∀ j, S j))
    {Φ : (∀ j, S j) → Prop} {E : (∀ j, S j) → (∀ j, S j) → Prop} {hF hU hE} {Di : Dyn T (S i)}
    (hLi : Di.L = L i)
    (hΦ : ∀ x, Φ x → Di.Φ (x i))
    (hEv : ∀ x y, E x y → Di.E (x i) (y i) ∨ x i = y i)
    {a c : T} {x y : ∀ j, S j} (r : Run (Dyn.joint L J Φ E hF hU hE) a c x y) :
    Run Di a c (x i) (y i) :=
  run_member i (Dj := Dyn.joint L J Φ E hF hU hE)
    (fun {a b p} h => by rw [hLi]; exact joint_adm_member h i) hΦ hEv r

end MemberRun

/-! ## Derived members: a coordinate defined by evaluation, admitted throughout the interval -/

section Derived
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {W : Type w}

/-- Lift a law on `V` to `V × W` by ignoring the extra coordinate. -/
def ILaw.lift (L : ILaw T V) (W : Type w) : ILaw T (V × W) where
  Adm a b p := L.Adm a b (fun t => (p t).1)
  ext := fun h hp => L.ext (fun t h1 h2 => congrArg Prod.fst (h t h1 h2)) hp
  glue := fun hab hbc h₁ h₂ => L.glue hab hbc h₁ h₂
  mono := fun h1 h2 h3 hp => L.mono h1 h2 h3 hp

/-- The graph connector of an evaluation `ev`: the derived coordinate equals `ev` of the physical
part **at every instant** of the interval (endpoints included). -/
def ILaw.graph (ev : V → W) : ILaw T (V × W) :=
  Throughout (fun q => q.2 = ev q.1)

/-- **Derived member = physical law with the graph connector** (R08 `ext_adm_iff`, throughout form). -/
theorem derived_adm_iff (L : ILaw T V) (ev : V → W) (a b : T) (p : T → V × W) :
    (ILaw.inf (L.lift W) (ILaw.graph ev)).Adm a b p ↔
      L.Adm a b (fun t => (p t).1) ∧ ∀ t, a ≤ t → t ≤ b → (p t).2 = ev (p t).1 :=
  Iff.rfl

/-- **Zero-length intervals.**  On a zero-length interval the derived coordinate is still constrained:
formation of the extended present at one instant is the physical present's law together with the
defining equation.  (A cell-local connector, R08 `zero_length_adm_iff`, leaves the derived coordinate
free there; the throughout form is the stated repair.) -/
theorem derived_zero_length (L : ILaw T V) (ev : V → W) (a : T) (p : T → V × W) :
    (ILaw.inf (L.lift W) (ILaw.graph ev)).Adm a a p ↔
      L.Adm a a (fun t => (p t).1) ∧ (p a).2 = ev (p a).1 := by
  rw [derived_adm_iff]
  exact and_congr Iff.rfl ⟨fun h => h a (tle_refl a) (tle_refl a), fun h t h1 h2 => by
    have : t = a := tle_antisymm h2 h1
    subst this
    exact h⟩

/-- **No extra independent choices.**  Two admissible extended behaviours with the same physical part
on `[a,b]` agree on `[a,b]`. -/
theorem derived_unique (L : ILaw T V) (ev : V → W) {a b : T} {p q : T → V × W}
    (hp : (ILaw.inf (L.lift W) (ILaw.graph ev)).Adm a b p)
    (hq : (ILaw.inf (L.lift W) (ILaw.graph ev)).Adm a b q)
    (h : ∀ t, a ≤ t → t ≤ b → (p t).1 = (q t).1) : Agree a b p q := by
  intro t h1 h2
  refine Prod.ext (h t h1 h2) ?_
  rw [hp.2 t h1 h2, hq.2 t h1 h2, h t h1 h2]

/-- **Conservative extension.**  A physical behaviour extends to an admissible extended behaviour
(its graph) iff it is admissible: the derived member neither adds nor removes physical behaviours. -/
theorem derived_conservative (L : ILaw T V) (ev : V → W) (a b : T) (p : T → V) :
    (ILaw.inf (L.lift W) (ILaw.graph ev)).Adm a b (fun t => (p t, ev (p t))) ↔ L.Adm a b p :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => rfl⟩⟩

end Derived

/-! ## Outer contexts that read a segment trace, and exact replacement -/

section Trace
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {K : Type w}

/-- The *trace image* of a law on `[a,b]` through a readout `ρ` of whole behaviours: the values `ρ`
takes on admissible behaviours.  (`ρ` is meant to depend only on the behaviour on `[a,b]`.) -/
def TraceImg (L : ILaw T V) (a b : T) (ρ : (T → V) → K) (k : K) : Prop :=
  ∃ p, L.Adm a b p ∧ ρ p = k

/-- **Exact replacement for outer contexts reading a segment trace.**  Two laws are exchangeable in
every outer context (an outer family `Y` with boundary `c : Y → K` and requirement `Q`) that reads
the inner account only through the readout `ρ` of an admissible segment trace, exactly when their
trace images agree.  (The class of contexts is the stated one; this is the segment analogue of
`replace_exact_iff_image_eq`, of which it is an instance.) -/
theorem trace_replace_iff {V' : Type v} (L : ILaw T V) (L' : ILaw T V') (a b : T)
    (ρ : (T → V) → K) (ρ' : (T → V') → K) :
    (∀ (Y : Type) (c : Y → K) (Q : Y → K → Prop),
        Assembled c Q (fun p : {p : T → V // L.Adm a b p} => ρ p.1) ↔
        Assembled c Q (fun p : {p : T → V' // L'.Adm a b p} => ρ' p.1)) ↔
      ∀ k, TraceImg L a b ρ k ↔ TraceImg L' a b ρ' k := by
  rw [replace_exact_iff_image_eq]
  have e₁ : ∀ k, Img (fun p : {p : T → V // L.Adm a b p} => ρ p.1) k ↔ TraceImg L a b ρ k :=
    fun k => ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
  have e₂ : ∀ k, Img (fun p : {p : T → V' // L'.Adm a b p} => ρ' p.1) k ↔ TraceImg L' a b ρ' k :=
    fun k => ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
  exact forall_congr' fun k => by rw [e₁, e₂]

/-- The cut readout: boundary values at the two ends of the segment. -/
def cutRead {X : Type v} (b : X → K) (a c : T) (p : T → X) : K × K := (b (p a), b (p c))

/-- A cut readout's trace image is realized by a boundary run, once the segment is a run segment. -/
theorem bRun_of_trace {D : Dyn T V} {b : V → K} {a c : T} (hac : a ≤ c) {k l : K}
    (h : TraceImg D.L a c (cutRead b a c) (k, l)) : BRun D b a c k l := by
  obtain ⟨p, hp, e⟩ := h
  have e' : b (p a) = k ∧ b (p c) = l := Prod.mk.inj e
  exact ⟨p a, p c, e'.1, e'.2, Run.seg hac hp⟩

end Trace

/-! ### Adverse: a boundary-cut reading is blind to a hidden coordinate that a trace readout sees

Presents `Bool × Bool` (boundary = first coordinate, hidden = second), time `Nat`.  `constLaw` keeps
both coordinates constant; `constFalse` additionally keeps the hidden coordinate `false`.  Their
boundary-cut images agree on every interval; the readout of the hidden coordinate separates them,
and an outer context that constrains the hidden coordinate (not exposed at any cut) tells them
apart. -/

section Hidden

/-- Both coordinates constant on a segment. -/
def constLaw : ILaw Nat (Bool × Bool) :=
  ConstOn (fun x : Bool × Bool => x)

/-- Both coordinates constant and the hidden coordinate `false`. -/
def constFalse : ILaw Nat (Bool × Bool) :=
  ILaw.inf constLaw (Throughout (fun x : Bool × Bool => x.2 = false))

/-- The boundary: the first coordinate. -/
def hidBoundary : Bool × Bool → Bool := fun x => x.1

/-- The hidden readout: the second coordinate at the start of the segment. -/
def hiddenRead (a : Nat) (p : Nat → Bool × Bool) : Bool := (p a).2

/-- **Same boundary-cut image, different trace image** (on every non-reversed interval). -/
theorem cut_blind_to_hidden {a c : Nat} (hac : a ≤ c) :
    (∀ kl : Bool × Bool, TraceImg constLaw a c (cutRead hidBoundary a c) kl ↔
        TraceImg constFalse a c (cutRead hidBoundary a c) kl) ∧
    ¬ (∀ k : Bool, TraceImg constLaw a c (hiddenRead a) k ↔
        TraceImg constFalse a c (hiddenRead a) k) := by
  constructor
  · rintro ⟨k, l⟩
    constructor
    · rintro ⟨p, hp, e⟩
      have hpc : p c = p a := hp c hac (Nat.le_refl _)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine ⟨fun _ => ((p a).1, false), ⟨fun t _ _ => rfl, fun t _ _ => rfl⟩, ?_⟩
      have e2' : (p a).1 = l := by
        have : (p c).1 = l := e2
        rw [hpc] at this
        exact this
      exact Prod.ext e1 e2'
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp.1, e⟩
  · intro h
    have h1 : TraceImg constLaw a c (hiddenRead a) true :=
      ⟨fun _ => (false, true), fun t _ _ => rfl, rfl⟩
    obtain ⟨p, hp, e⟩ := (h true).1 h1
    have h0 : (p a).2 = false := hp.2 a (Nat.le_refl _) hac
    have e' : (p a).2 = true := e
    exact absurd (e'.symm.trans h0) (by decide)

end Hidden


/-! ## Outer interval constraints: restricting a dynamics, and when a boundary stays sufficient

An outer context may constrain the inner account over whole intervals (the connector `J` above), not
only at exposed cuts.  Adding such a constraint to the segment law gives the restricted dynamics
`D.restrict J`.  Its runs are runs of `D` (`run_of_restrict`).  Whether a boundary `b` that is
continuation-sufficient for `D` stays so for `D.restrict J` depends on how `J` reads the segment:

* if `J` reads a segment only through its `b`-trace (`ReadsThrough`), and `D`'s segments and events
  lift *trace-faithfully* from every formed present with the same boundary (`TraceLift`,
  `EventLift`), then `D.restrict J` is continuation-sufficient for `b` (`contSufficient_restrict`);
* if `J` constrains a hidden coordinate in the interior, sufficiency can fail
  (`restrict_not_contSufficient`).

This is a bounded connection toward interaction with an outer constraint on *additional inner
conditions*: it is not a general construction of continuously interacting dynamics.  The adverse case
breaks `ReadsThrough`; no example is given that `TraceLift` or `EventLift` cannot be dropped, and their
independence from `ContSufficient D b` with `ReadsThrough J` is unproved.  A `ReadsThrough` constraint
may also be a zero-length-only law, which removes all positive-duration behaviour; the theorem covers
that degenerate case without comment. -/

section Restrict
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {K : Type w}

/-- The dynamics `D` with every segment additionally required to satisfy the interval constraint `J`
(which must hold at a formed present at a zero-length interval). -/
def Dyn.restrict (D : Dyn T V) (J : ILaw T V)
    (hJ : ∀ (a : T) (x : V), D.Φ x → J.Adm a a (fun _ => x)) : Dyn T V where
  L := ILaw.inf D.L J
  Φ := D.Φ
  E := D.E
  formed := fun h t h1 h2 => D.formed h.1 t h1 h2
  unit := fun a x hx => ⟨D.unit a x hx, hJ a x hx⟩
  ev_valid := D.ev_valid

/-- Runs of the restricted dynamics are runs of `D`. -/
theorem run_of_restrict {D : Dyn T V} {J : ILaw T V} {hJ} {a c : T} {x y : V}
    (r : Run (D.restrict J hJ) a c x y) : Run D a c x y := by
  induction r with
  | seg hab h => exact Run.seg hab h.1
  | ev h => exact Run.ev h
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- `J` reads a segment only through its `b`-trace. -/
def ReadsThrough (b : V → K) (J : ILaw T V) : Prop :=
  ∀ {a c : T} {p q : T → V}, (∀ t, a ≤ t → t ≤ c → b (p t) = b (q t)) → J.Adm a c p → J.Adm a c q

/-- **Trace-faithful segment lifting.**  Every admissible segment lifts to a segment from any formed
present with the same starting boundary, with the *same boundary trace*. -/
def TraceLift (D : Dyn T V) (b : V → K) : Prop :=
  ∀ {a c : T} {p : T → V} {x' : V}, a ≤ c → D.L.Adm a c p → D.Φ x' → b x' = b (p a) →
    ∃ q : T → V, D.L.Adm a c q ∧ q a = x' ∧ ∀ t, a ≤ t → t ≤ c → b (q t) = b (p t)

/-- **Event lifting along the boundary** (the event-level transfer premise). -/
def EventLift (D : Dyn T V) (b : V → K) : Prop :=
  ∀ {x y x' : V}, D.E x y → D.Φ x' → b x' = b x → ∃ y', D.E x' y' ∧ b y' = b y

/-- **A boundary stays continuation-sufficient under an outer interval constraint that reads only
through it**, given trace-faithful segment lifting and event lifting. -/
theorem contSufficient_restrict {D : Dyn T V} {b : V → K} {J : ILaw T V} {hJ}
    (hr : ReadsThrough b J) (ht : TraceLift D b) (he : EventLift D b) :
    ContSufficient (D.restrict J hJ) b := by
  intro a c x x' y hΦ hb r
  induction r generalizing x' with
  | @seg a e p hae h =>
    obtain ⟨q, hq, hqa, hbq⟩ := ht hae h.1 hΦ hb.symm
    have hqJ : J.Adm a e q := hr (fun t h1 h2 => (hbq t h1 h2).symm) h.2
    have hrun : Run (D.restrict J hJ) a e (q a) (q e) := Run.seg hae ⟨hq, hqJ⟩
    rw [hqa] at hrun
    exact ⟨q e, hrun, hbq e hae (tle_refl e)⟩
  | @ev a x y h =>
    obtain ⟨y', hy', hby⟩ := he h hΦ hb.symm
    exact ⟨y', Run.ev hy', hby⟩
  | @seq a e c x y z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨y', r₁, hy'⟩ := ih₁ x' hΦ hb
    obtain ⟨z', r₂, hz'⟩ := ih₂ y' (Run.valid r₁).2 hy'.symm
    exact ⟨z', Run.seq r₁ r₂, hz'⟩

end Restrict

section RestrictAdverse

/-- An outer interval constraint on a *hidden* coordinate in the interior: on every sub-interval of
positive length the hidden coordinate is `false` except possibly at its right end.  It is silent on
zero-length intervals. -/
def hiddenInterior : ILaw Nat (Bool × Bool) where
  Adm a c p := ∀ s t, a ≤ s → s < t → t ≤ c → (p s).2 = false
  ext := by
    intro a b p q h hp s t h1 h2 h3
    rw [← h s h1 (by omega)]
    exact hp s t h1 h2 h3
  glue := by
    intro a b c p hab hbc h₁ h₂ s t h1 h2 h3
    by_cases ht : t ≤ b
    · exact h₁ s t h1 h2 ht
    · by_cases hs : s < b
      · exact h₁ s b h1 hs (Nat.le_refl b)
      · exact h₂ s t (by omega) h2 h3
  mono := by
    intro a b a' b' p h1 h2 h3 hp s t hs ht hc
    exact hp s t (by omega) ht (by omega)

/-- Constant segments over `Bool × Bool`, no events, every present formed. -/
def constDyn : Dyn Nat (Bool × Bool) where
  L := constLaw
  Φ := fun _ => True
  E := fun _ _ => False
  formed := fun _ _ _ _ => trivial
  unit := fun a x _ => constOn_unit (fun x : Bool × Bool => x) a x
  ev_valid := fun h => h.elim

/-- The hidden-interior constraint holds at a zero-length interval. -/
theorem hiddenInterior_unit (a : Nat) (x : Bool × Bool) (_ : constDyn.Φ x) :
    hiddenInterior.Adm a a (fun _ => x) :=
  fun s t h1 h2 h3 => absurd (Nat.lt_of_lt_of_le h2 h3) (by omega)

/-- Facts about runs of the restricted dynamics: a run of positive length starts at a present whose
hidden coordinate is `false`; a zero-length run is the identity. -/
theorem restrict_run_facts {a c : Nat} {x y : Bool × Bool}
    (r : Run (constDyn.restrict hiddenInterior hiddenInterior_unit) a c x y) :
    (a < c → x.2 = false) ∧ (a = c → y = x) := by
  induction r with
  | @seg a e p hae h =>
    refine ⟨fun hlt => h.2 a e (Nat.le_refl a) hlt (Nat.le_refl e), fun heq => ?_⟩
    subst heq
    rfl
  | ev h => exact h.elim
  | @seq a e c x y z h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · by_cases hae : a < e
      · exact ih₁.1 hae
      · have hae' : a = e := by have := h₁.le; omega
        have hy : y = x := ih₁.2 hae'
        have hlt' : e < c := by omega
        rw [← hy]
        exact ih₂.1 hlt'
    · have h1 : a = e := by have := h₁.le; have := h₂.le; omega
      have h2 : e = c := by have := h₁.le; have := h₂.le; omega
      rw [ih₂.2 h2, ih₁.2 h1]

/-- **The boundary stays sufficient only when the outer constraint reads through it.**  `constDyn`
is continuation-sufficient for the visible coordinate, but constraining the hidden coordinate in the
interior destroys sufficiency: `(false,false)` continues over `[0,1]`, `(false,true)` — same boundary,
formed — does not. -/
theorem restrict_not_contSufficient :
    ContSufficient constDyn hidBoundary ∧
      ¬ ContSufficient (constDyn.restrict hiddenInterior hiddenInterior_unit) hidBoundary := by
  constructor
  · have runId : ∀ {a c : Nat} {x y : Bool × Bool}, Run constDyn a c x y → y = x := by
      intro a c x y r
      induction r with
      | @seg a e p hae h => exact h e hae (Nat.le_refl e)
      | ev h => exact h.elim
      | seq _ _ ih₁ ih₂ => rw [ih₂, ih₁]
    intro a c x x' y _ hb r
    have hy : y = x := runId r
    have hac : a ≤ c := r.le
    refine ⟨x', Run.seg (p := fun _ => x') hac (fun t _ _ => rfl), ?_⟩
    rw [hy]
    exact hb.symm
  · intro h
    have r : Run (constDyn.restrict hiddenInterior hiddenInterior_unit) 0 1
        ((false, false) : Bool × Bool) (false, false) :=
      Run.seg (p := fun _ => ((false, false) : Bool × Bool)) (by omega)
        ⟨fun t _ _ => rfl, fun s t _ _ _ => rfl⟩
    obtain ⟨y', r', _⟩ := h 0 1 (false, false) (false, true) (false, false) trivial rfl r
    have := (restrict_run_facts r').1 (by omega)
    cases this

end RestrictAdverse

end ASIMath
