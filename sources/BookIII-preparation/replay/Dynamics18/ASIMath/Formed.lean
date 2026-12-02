import Cascade
import ASIMath.Organized
import ASIMath.Interface
import ASIMath.CascadeLink

/-!
# ASIMath.Formed — formed continuation interfaces, anchored lifting, outer composition at cuts

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
MathDev-03 construction.  The read-only `Cascade` 3.0.0 reference (which imports Mathlib).

## What this file connects

`ASIMath.Interface` defines the formed-relative `ContSufficient` and (in `CascadeLink`) relates the
*unrestricted* form to Cascade's `StepsLift`.  This file supplies the missing exact connection for the
repaired (formed-relative) form, and uses it for a larger-account consequence.

1. **`contSufficient_iff_backAtTargets`.**  On timed presents, the formed-relative `ContSufficient`
   is *exactly* `Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets` for the timed boundary map and the
   run relation.  The two ingredients that make this work are the actual properties of `Run`:
   every present reached by a run is formed (`Run.valid`), and every formed present is the target of
   a zero-duration run (`Run.unit_of_valid`).  Nothing is assumed beyond those.
2. **Anchored route lifting** (`contSufficient_iff_anchoredLifting`).  `ContSufficient` holds iff
   every boundary-level route that starts at the boundary of a *formed* present `x` lifts to a route
   of actual runs that starts at `x` itself, consecutive runs sharing their intermediate presents.
   This is a characterization (both directions), not only a sufficient condition; the lifting
   direction is Cascade's `stepsLiftAtTargets_lift_cons`.  No surjectivity is needed because the route is
   anchored at an actual formed present.
3. **Outer composition at declared cuts** (`CutJoint`, `cutJoint_of_contracts`, `cutJoint_replace`).  An outer
   context supplies outer presents at cuts, an outer relation between consecutive cuts, and the
   boundary value each outer present exposes at its cut.  The *joint* condition asks for ONE route of
   actual runs through jointly formed presents whose boundaries are exactly the exposed values.
   Coupling is required **only at the declared cuts**; the inner account runs by its own dynamics
   between consecutive cuts and the outer one by its own relation (`Ro`), and nothing is claimed
   about outer influence inside an interval.  The outer part of `CutJoint` is an independent conjunct:
   an outer relation `Ro` on outer presents (which may depend on the boundary value each exposes), and
   no constraint of the outer context on the inner *interior*.  The substance of the notion is the
   shared-witness realization of the cut list by one run.  `ContSufficient b` is a Markov property
   only for `b`-valued continuations.  Under `ContSufficient` the local boundary
   contracts (one `BRun` per consecutive pair) already give the joint condition (for at least one
   step); the hypothesis cannot simply be dropped (`not_cutJoint_of_contracts`, from
   `ASIMath.not_bRun_comp`), but it is sufficient, NOT necessary, for composition of boundary runs
   (`ASIInterp.ThermalR.B3_bRun_comp`: a boundary that composes yet is not continuation-sufficient).
4. **Organized wholes** (`orgDyn_contSufficient_bearer`, `contSufficient_of_injOn`).  For an
   organized whole, the *bearer* (organization with installed data) is a continuation-sufficient
   interface under two stated premises about the segment law and the events (rest is permitted;
   events are transferable along the bearer).  The retained part is the subject; the forgotten part
   is the formed completion (shared assignment and responses), which is re-formed at each present.
   A faithful interface (injective on formed presents, e.g. the bearer together with the exogenous
   reference when the completion is unique) is continuation-sufficient for every dynamics.

Scope.  Everything is conditional on the supplied dynamics; no physical claim is made here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v w

open Cascade.Coarsening ASIMath.Move

/-! ## 1. Exact connection: `ContSufficient` is `StepsLiftAtTargets` on timed presents -/

section Connection
variable {T : Type u} {V : Type u} {K : Type u} [LE T] [Std.IsLinearOrder T]

/-- **The formed-relative continuation condition is Cascade's `StepsLiftAtTargets`** for the timed
boundary and the run relation on timed presents.  (Targets of runs are exactly the formed timed
presents: `Run.valid` one way, `Run.unit_of_valid` the other.) -/
theorem contSufficient_iff_backAtTargets (D : Dyn T V) (b : V → K) :
    ContSufficient D b ↔
      RestrictedStepsLift.StepsLiftAtTargets (timedBoundary b) (RunRel D) := by
  constructor
  · intro h w x y' hwx hp
    obtain ⟨⟨a₀, x₀⟩, ⟨c₀, y₀⟩, r, h1, h2⟩ := hp
    simp only [timedBoundary, Prod.mk.injEq] at h1
    obtain ⟨rfl, hx⟩ := h1
    obtain ⟨y, ry, hy⟩ := h x.1 c₀ x₀ x.2 y₀ (Run.valid hwx).2 hx r
    refine ⟨(c₀, y), ry, ?_⟩
    rw [← h2]
    simp [timedBoundary, hy]
  · intro h a c x x' y hΦ hb r
    have hwx : RunRel D (a, x') (a, x') := Run.unit_of_valid hΦ a
    have hp : Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b)
        (timedBoundary b (a, x')) (c, b y) :=
      ⟨(a, x), (c, y), r, by simp [timedBoundary, hb], rfl⟩
    obtain ⟨⟨c', y'⟩, ry, ey⟩ := h (a, x') (a, x') (c, b y) hwx hp
    simp only [timedBoundary, Prod.mk.injEq] at ey
    obtain ⟨rfl, hy⟩ := ey
    exact ⟨y', ry, hy⟩

/-- A boundary route: consecutive pairs of timed boundary values are joined by boundary runs. -/
abbrev BRoute (D : Dyn T V) (b : V → K) : List (T × K) → Prop :=
  List.IsChain (Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b))

/-- **Anchored lifting.**  Every boundary route that starts at the boundary of a formed present `x`
at time `t` is the image of a route of actual runs that starts at `x` itself. -/
def AnchoredLifting (D : Dyn T V) (b : V → K) : Prop :=
  ∀ (t : T) (x : V), D.Φ x → ∀ ks : List (T × K), BRoute D b ((t, b x) :: ks) →
    ∃ ps : List (T × V), List.IsChain (RunRel D) ((t, x) :: ps) ∧
      ((t, x) :: ps).map (timedBoundary b) = (t, b x) :: ks

/-- **Continuation sufficiency is exactly anchored route lifting from formed presents.**
(→) is Cascade's `stepsLiftAtTargets_lift_cons`; (←) uses one-step routes. -/
theorem contSufficient_iff_anchoredLifting (D : Dyn T V) (b : V → K) :
    ContSufficient D b ↔ AnchoredLifting D b := by
  constructor
  · intro h t x hx ks hr
    have hC := (contSufficient_iff_backAtTargets D b).1 h
    have hr' : List.IsChain (Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b))
        (timedBoundary b (t, x) :: ks) := hr
    obtain ⟨xs, hmap, hroute⟩ :=
      RestrictedStepsLift.stepsLiftAtTargets_lift_cons hC ks (t, x) ⟨(t, x), Run.unit_of_valid hx t⟩ hr'
    exact ⟨xs, hroute, hmap⟩
  · intro h a c x x' y hΦ hb r
    have hstep : Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b) (a, b x') (c, b y) :=
      ⟨(a, x), (c, y), r, by simp [timedBoundary, hb], rfl⟩
    obtain ⟨ps, hroute, hmap⟩ := h a x' hΦ [(c, b y)] (.cons_cons hstep (.singleton _))
    rcases ps with _ | ⟨⟨c', y'⟩, _ | ⟨q, qs⟩⟩
    · simp at hmap
    · have h2 := (List.cons.inj hmap).2
      simp only [List.map, timedBoundary, List.cons.injEq, Prod.mk.injEq, and_true] at h2
      obtain ⟨rfl, hy⟩ := h2
      exact ⟨y', (List.isChain_cons_cons.1 hroute).1, hy⟩
    · simp at hmap

/-- **The unanchored form, with its premise stated.**  Under `ContSufficient`, if every timed boundary
value has some preimage (a surjectivity premise on the *codomain of the map*, the preimage possibly
unformed), every boundary route lifts to *some* route of runs.  This says nothing about starting from a
chosen formed present; `contSufficient_iff_anchoredLifting` is the anchored statement, which needs no
surjectivity.  For the unrestricted `ContSufficientAll` see `routeLifting_of_contSufficient`. -/
theorem routeLifting_of_contSufficient_surj {D : Dyn T V} {b : V → K} (hs : ContSufficient D b)
    (hsurj : Function.Surjective (timedBoundary (T := T) b)) :
    RoutesLift (timedBoundary b) (RunRel D) :=
  RestrictedStepsLift.routesLift_of_stepsLiftAtTargets_of_surj
    ((contSufficient_iff_backAtTargets D b).1 hs) hsurj

/-- The last element of a nonempty list (`lastOf p ps` for the list `p :: ps`). -/
def lastOf {α : Type u} (p : α) : List α → α
  | [] => p
  | q :: qs => lastOf q qs

/-- A route of runs with at least one step is a single actual run, the composite of its steps
through their shared intermediate presents. -/
theorem route_run {D : Dyn T V} :
    ∀ (ps : List (T × V)) (p q : T × V), List.IsChain (RunRel D) (p :: q :: ps) →
      Run D p.1 (lastOf q ps).1 p.2 (lastOf q ps).2
  | [], _, _, h => (List.isChain_cons_cons.1 h).1
  | r :: rs, _, q, h =>
      Run.seq (List.isChain_cons_cons.1 h).1 (route_run rs q r (List.isChain_cons_cons.1 h).2)

/-- **Realization of a contract from a formed start.**  Under `ContSufficient`, a boundary contract
(a route of boundary runs at declared cuts) that starts at the boundary of the formed present `x`
is realized by ONE actual run from `x` through jointly formed presents at every cut; the end
boundary is the contract's last value. -/
theorem contract_realized {D : Dyn T V} {b : V → K} (hs : ContSufficient D b) {t : T} {x : V}
    (hx : D.Φ x) {k : T × K} {ks : List (T × K)} (hr : BRoute D b ((t, b x) :: k :: ks)) :
    ∃ y, Run D t (lastOf k ks).1 x y ∧ b y = (lastOf k ks).2 := by
  obtain ⟨ps, hroute, hmap⟩ := (contSufficient_iff_anchoredLifting D b).1 hs t x hx (k :: ks) hr
  rcases ps with _ | ⟨q, qs⟩
  · simp at hmap
  · have hrun := route_run qs (t, x) q hroute
    have hmap' : (q :: qs).map (timedBoundary b) = k :: ks := (List.cons.inj hmap).2
    have key : ∀ (qs : List (T × V)) (q : T × V) (ks : List (T × K)) (k : T × K),
        (q :: qs).map (timedBoundary b) = k :: ks →
          timedBoundary b (lastOf q qs) = lastOf k ks := by
      intro qs
      induction qs with
      | nil =>
        intro q ks k h
        have h1 := (List.cons.inj h).1
        have h2 := (List.cons.inj h).2
        have : ks = [] := by simpa using h2.symm
        subst this
        simpa [lastOf] using h1
      | cons r rs ih =>
        intro q ks k h
        have h2 := (List.cons.inj h).2
        match ks, h2 with
        | k' :: ks', h2 => exact ih r ks' k' h2
    have hlast := key qs q ks k hmap'
    have h1 := congrArg Prod.fst hlast
    have h2 := congrArg Prod.snd hlast
    simp only [timedBoundary] at h1 h2
    refine ⟨(lastOf q qs).2, ?_, h2⟩
    rw [← h1]
    exact hrun

/-- **Without an anchor, a route with at least one step lifts when `ContSufficient`**: the first step
supplies its own witnesses and every later step is anchored at the preceding formed present. -/
theorem contract_lifts_free {D : Dyn T V} {b : V → K} (hs : ContSufficient D b)
    (c₀ c₁ : T × K) (cs : List (T × K)) (hr : BRoute D b (c₀ :: c₁ :: cs)) :
    ∃ ps : List (T × V), List.IsChain (RunRel D) ps ∧ ps.map (timedBoundary b) = c₀ :: c₁ :: cs := by
  obtain ⟨u, v, huv, hu, hv⟩ := (List.isChain_cons_cons.1 hr).1
  have hvΦ : D.Φ v.2 := (Run.valid huv).2
  have hr2 : BRoute D b ((v.1, b v.2) :: cs) := by
    have : List.IsChain (Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b)) (c₁ :: cs) :=
      (List.isChain_cons_cons.1 hr).2
    rw [← hv] at this
    exact this
  obtain ⟨ps, hroute, hmap⟩ := (contSufficient_iff_anchoredLifting D b).1 hs v.1 v.2 hvΦ cs hr2
  refine ⟨u :: (v.1, v.2) :: ps, .cons_cons huv hroute, ?_⟩
  have hm := (List.cons.inj hmap).2
  show timedBoundary b u :: timedBoundary b (v.1, v.2) :: ps.map (timedBoundary b) = _
  rw [hu, hm]
  exact congrArg (c₀ :: ·) (congrArg (· :: cs) hv)

end Connection

/-! ## 2. Outer composition at declared cuts -/

section Outer
variable {T : Type u} {V : Type u} {K : Type u} [LE T] [Std.IsLinearOrder T]

/-- `isRoute` maps through the pushforward `Relation.Map`: a route of runs gives a route of boundary
runs. -/
theorem isRoute_push_map {X Y : Type u} {r : X → Y} {R : X → X → Prop} :
    ∀ xs : List X, List.IsChain R xs → List.IsChain (Relation.Map R r r) (xs.map r)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: t, h =>
      .cons_cons ⟨a, b, (List.isChain_cons_cons.1 h).1, rfl, rfl⟩
        (isRoute_push_map (b :: t) (List.isChain_cons_cons.1 h).2)

/-- **Cut-joint condition (realization at declared cuts only).**  (Renamed from `Joint` in MathDev-04: it couples at cuts, not over intervals; interval connectors are `ASIMath.ILaw.joint`/`ASIMath.Dyn.joint` in `ASIMath.Connected`.)  An outer context is a carrier `Y` of outer presents, a relation
`Ro` between consecutive outer presents, and the timed boundary value `at y` that each outer present
exposes at its cut.  The cuts `os` are *jointly realized* by the inner account `D` when the outer
presents form an `Ro`-route and ONE route of actual inner runs passes through presents whose timed
boundaries are exactly the exposed values.  The inner account is coupled to the outer one only at
these cuts.  The outer relation `Ro` is an independent conjunct: it may depend on the boundary values
through the outer presents `y` (which determine `at' y`) but does not constrain the inner interior;
inner and outer interact only through the exposed boundary list. -/
def CutJoint (D : Dyn T V) (b : V → K) {Y : Type u} (Ro : Y → Y → Prop) (at' : Y → T × K)
    (os : List Y) : Prop :=
  List.IsChain Ro os ∧ ∃ ps : List (T × V), List.IsChain (RunRel D) ps ∧
    ps.map (timedBoundary b) = os.map at'

/-- **Local contracts are necessary** (no hypothesis): a joint realization gives the outer route and
one boundary run between each pair of consecutive cuts. -/
theorem cutJoint_contracts {D : Dyn T V} {b : V → K} {Y : Type u} {Ro : Y → Y → Prop}
    {at' : Y → T × K} {os : List Y} (h : CutJoint D b Ro at' os) :
    List.IsChain Ro os ∧ BRoute D b (os.map at') := by
  obtain ⟨hr, ps, hps, hmap⟩ := h
  refine ⟨hr, ?_⟩
  rw [← hmap]
  exact isRoute_push_map ps hps

/-- **Local contracts suffice under continuation sufficiency** (for at least one step): the outer
route together with a boundary contract between consecutive cuts gives a joint realization.  The
shared witnesses at the cuts are actual formed presents. -/
theorem cutJoint_of_contracts {D : Dyn T V} {b : V → K} (hs : ContSufficient D b) {Y : Type u}
    {Ro : Y → Y → Prop} {at' : Y → T × K} {o₀ o₁ : Y} {os : List Y}
    (hro : List.IsChain Ro (o₀ :: o₁ :: os)) (hc : BRoute D b ((o₀ :: o₁ :: os).map at')) :
    CutJoint D b Ro at' (o₀ :: o₁ :: os) := by
  obtain ⟨ps, hps, hmap⟩ := contract_lifts_free hs (at' o₀) (at' o₁) (os.map at') hc
  exact ⟨hro, ps, hps, by simpa using hmap⟩

/-- For one step the local contract and the joint condition coincide with no hypothesis. -/
theorem cutJoint_pair_iff {D : Dyn T V} {b : V → K} {Y : Type u} {Ro : Y → Y → Prop}
    {at' : Y → T × K} (o₀ o₁ : Y) :
    CutJoint D b Ro at' [o₀, o₁] ↔
      Ro o₀ o₁ ∧ Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b) (at' o₀) (at' o₁) := by
  constructor
  · intro h
    obtain ⟨hr, hc⟩ := cutJoint_contracts h
    exact ⟨(List.isChain_cons_cons.1 hr).1, (List.isChain_cons_cons.1 hc).1⟩
  · rintro ⟨hr, u, v, huv, hu, hv⟩
    exact ⟨.cons_cons hr (.singleton _), [u, v], .cons_cons huv (.singleton _), by simp [hu, hv]⟩

/-- **Replacement at cuts.**  Two continuation-sufficient accounts with the same step-level boundary
run relation are exchangeable inside every outer context with at least one step, however many cuts
there are: the outer requirement is satisfied by one iff by the other. -/
theorem cutJoint_replace {V' : Type u} {D : Dyn T V} {b : V → K} {D' : Dyn T V'} {b' : V' → K}
    (hs : ContSufficient D b) (hs' : ContSufficient D' b')
    (hsame : ∀ a c k l, BRun D b a c k l ↔ BRun D' b' a c k l)
    {Y : Type u} (Ro : Y → Y → Prop) (at' : Y → T × K) (o₀ o₁ : Y) (os : List Y) :
    CutJoint D b Ro at' (o₀ :: o₁ :: os) ↔ CutJoint D' b' Ro at' (o₀ :: o₁ :: os) := by
  have hpush : ∀ c₀ c₁ : T × K,
      Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b) c₀ c₁ ↔
        Relation.Map (RunRel D') (timedBoundary b') (timedBoundary b') c₀ c₁ := by
    rintro ⟨a, k⟩ ⟨c, l⟩
    rw [← bRun_iff_push, ← bRun_iff_push]
    exact hsame a c k l
  have hroute : ∀ cs : List (T × K), BRoute D b cs ↔ BRoute D' b' cs := by
    intro cs
    induction cs with
    | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
    | cons c cs ih =>
      cases cs with
      | nil => exact ⟨fun _ => .singleton _, fun _ => .singleton _⟩
      | cons c' cs' =>
        simpa only [List.isChain_cons_cons] using and_congr (hpush c c') ih
  constructor
  · intro h
    obtain ⟨hro, hc⟩ := cutJoint_contracts h
    exact cutJoint_of_contracts hs' hro ((hroute _).1 hc)
  · intro h
    obtain ⟨hro, hc⟩ := cutJoint_contracts h
    exact cutJoint_of_contracts hs hro ((hroute _).2 hc)

end Outer

/-! ### Adverse: boundary contracts at cuts do not compose without continuation sufficiency -/

section OuterAdverse

/-- **Contracts at three cuts without a joint realization.**  In `ASIMath.hidDyn` the boundary
contracts `0 ⇝ 1` and `1 ⇝ 2` both hold (at the cuts `0, 0, 0`), so the *local* contracts of the outer
route `[0,1,2]` are met, yet no joint realization exists: composing them would give a run `0 ⇝ 2`
(`route_run`), which `not_bRun_comp` refutes.  `cutJoint_of_contracts` therefore cannot drop
`ContSufficient`. -/
theorem not_cutJoint_of_contracts :
    BRoute hidDyn hidB [((0 : Nat), (0 : Fin 3)), (0, 1), (0, 2)] ∧
      ¬ CutJoint hidDyn hidB (fun _ _ : Fin 3 => True) (fun y => ((0 : Nat), y)) [0, 1, 2] := by
  refine ⟨.cons_cons ((bRun_iff_push hidDyn hidB 0 0 0 1).1 not_bRun_comp.1)
    (.cons_cons ((bRun_iff_push hidDyn hidB 0 0 1 2).1 not_bRun_comp.2.1) (.singleton _)), ?_⟩
  rintro ⟨_, ps, hps, hmap⟩
  rcases ps with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, ps⟩⟩⟩⟩
  · simp at hmap
  · simp at hmap
  · simp at hmap
  · have hr := route_run [p₂] p₀ p₁ hps
    have e0 := (List.cons.inj hmap).1
    have e2 := (List.cons.inj (List.cons.inj (List.cons.inj hmap).2).2).1
    simp only [timedBoundary, Prod.mk.injEq] at e0 e2
    obtain ⟨h0t, h0b⟩ := e0
    obtain ⟨h2t, h2b⟩ := e2
    refine not_bRun_comp.2.2 ⟨p₀.2, p₂.2, h0b, h2b, ?_⟩
    simpa [lastOf, h0t, h2t] using hr
  · simp at hmap

end OuterAdverse

/-! ## 3. Faithful interfaces, and the bearer of an organized whole -/

section Faithful
variable {T : Type u} {V : Type v} {K : Type w} [LE T] [Std.IsLinearOrder T]

/-- A boundary that is injective on formed presents is continuation-sufficient for every dynamics
over those presents.  This is a *faithful* interface: it forgets nothing that distinguishes two formed
presents.  A reparameterization that drops derived coordinates is of this kind when the formation law
determines them. -/
theorem contSufficient_of_injOn (D : Dyn T V) (b : V → K)
    (hinj : ∀ x x' : V, D.Φ x → D.Φ x' → b x = b x' → x = x') : ContSufficient D b := by
  intro a c x x' y hΦ hb r
  have e : x = x' := hinj x x' (Run.valid r).1 hΦ hb
  subst e
  exact ⟨y, r, rfl⟩

end Faithful

section Org
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- **The bearer is a continuation-sufficient interface of an organized whole**, under two
premises that are the physical content of the claim:

* `hrest`: a formed present may rest — the constant behaviour is a permitted segment (the
  regularity law does not forbid standing still);
* `hxfer`: events are *transferable along the bearer* — if an event takes a present `p` to `q`, every
  formed present `p'` with the same bearer as `p` has an event to some present with the bearer of `q`.
  Its proof in an instance is the member/whole step: from the retained organization and installed
  data a *jointly formed* successor (one shared assignment satisfying every member's law and the
  balance) exists at the new organization; independent member possibilities would not give it.

The interface retains organization and installed data and forgets the exogenous reference, shared
assignment and responses.

Proof structure, stated plainly: the segment case is bookkeeping (the bearer is constant on a segment
and rest is permitted); all the content of the result is `hxfer`, which is the conclusion at the level
of one event.  What the theorem adds is that this event-level transfer lifts to arbitrary runs (induction
through `Run.seq`).  The conclusion is a Markov property only for bearer-valued continuations. -/
theorem orgDyn_contSufficient_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (hxfer : ∀ p q p' : OPres W, OEvent al p q → p'.Valid → p'.bearer = p.bearer →
      ∃ q' : OPres W, OEvent al p' q' ∧ q'.bearer = q.bearer) :
    ContSufficient (orgDyn al Lreg hunit) OPres.bearer := by
  intro a c x x' y hΦ hb r
  induction r generalizing x' with
  | @seg a b p hab h =>
    have hc : (p b).bearer = (p a).bearer := h.2.1 b hab (tle_refl b)
    have hadm : (orgDyn al Lreg hunit).L.Adm a b (fun _ => x') :=
      ⟨fun t _ _ => hΦ, ⟨fun t _ _ => rfl, hrest a b x' hΦ hab⟩⟩
    refine ⟨x', Run.seg hab hadm, ?_⟩
    exact hb.symm.trans hc.symm
  | @ev a x y h =>
    obtain ⟨q', hq', hqb⟩ := hxfer x y x' h hΦ hb.symm
    exact ⟨q', Run.ev hq', hqb⟩
  | @seq a b c x y z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨y', r₁, hy'⟩ := ih₁ x' hΦ hb
    obtain ⟨z', r₂, hz'⟩ := ih₂ y' (Run.valid r₁).2 hy'.symm
    exact ⟨z', Run.seq r₁ r₂, hz'⟩

/-- **Unique completion** of a whole: valid presents with the same bearer and exogenous reference
have the same shared assignment and responses.  The formed completion is then a *derived* part of
the present, reconstructible from the subject and the reference. -/
def CompletionUnique (W : OWhole) : Prop :=
  ∀ p p' : OPres W, p.Valid → p'.Valid → p.bearer = p'.bearer → p.x = p'.x → p = p'

/-- The faithful retention map: subject (bearer) and exogenous reference. -/
def OPres.retain {W : OWhole} (p : OPres W) : (Σ G : W.O, Asg W.St (W.mem G)) × W.X :=
  (p.bearer, p.x)

/-- With unique completion the retention map is injective on valid presents. -/
theorem retain_injOn (hU : CompletionUnique W) {p p' : OPres W} (hp : p.Valid) (hp' : p'.Valid)
    (h : p.retain = p'.retain) : p = p' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact hU p p' hp hp' h1 h2

/-- **The faithful retention is continuation-sufficient for every dynamics over valid presents.** -/
theorem contSufficient_retain (hU : CompletionUnique W) (D : Dyn T (OPres W))
    (hΦ : ∀ x, D.Φ x → x.Valid) : ContSufficient D OPres.retain :=
  contSufficient_of_injOn D OPres.retain (fun x x' hx hx' h => retain_injOn hU (hΦ x hx) (hΦ x' hx') h)

end Org


/-! ## 4. The bearer-level reorganization machine and exact replacement -/

section Machine
variable {T : Type} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- The bearer of a present: organization together with installed data. -/
abbrev Bearer (W : OWhole) : Type := Σ G : W.O, Asg W.St (W.mem G)

/-- A bearer is *formed* when some valid present has it (formation is realizable there). -/
def Bearer.Formed (W : OWhole) (β : Bearer W) : Prop := ∃ p : OPres W, p.Valid ∧ p.bearer = β

/-- Bearer-level event: some event of the whole relates presents with these bearers. -/
def bearerEv (al : Allowed W) (β β' : Bearer W) : Prop :=
  ∃ p q : OPres W, OEvent al p q ∧ p.bearer = β ∧ q.bearer = β'

/-- **The bearer-level reorganization machine.**  Its presents are the formed bearers; segments hold
the bearer fixed; events are the bearer-level events.  It forgets the exogenous reference, shared
assignment and responses altogether. -/
def bearerDyn (al : Allowed W) : Dyn T (Bearer W) :=
  Dyn.ofFormation (T := T) (Bearer.Formed W) (ConstOn (T := T) (fun β : Bearer W => β))
    (bearerEv al) (fun a x _ => constOn_unit (fun β : Bearer W => β) a x)
    (fun {_ _} h => by
      obtain ⟨p, q, hpq, hp, hq⟩ := h
      exact ⟨⟨p, hpq.1, hp⟩, ⟨q, hpq.2.1, hq⟩⟩)

/-- Every run of the whole projects to a run of the bearer-level machine. -/
theorem run_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)) {a c : T}
    {x y : OPres W} (r : Run (orgDyn al Lreg hunit) a c x y) :
    Run (bearerDyn (T := T) al) a c x.bearer y.bearer := by
  induction r with
  | @seg a b p hab h =>
    have hadm : (bearerDyn (T := T) al).L.Adm a b (fun t => (p t).bearer) :=
      ⟨fun t h1 h2 => ⟨p t, h.1 t h1 h2, rfl⟩, fun t h1 h2 => h.2.1 t h1 h2⟩
    exact Run.seg hab hadm
  | @ev a x y h => exact Run.ev ⟨x, y, h, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- Under `ContSufficient` of the bearer interface and permitted rest, a run of the bearer-level
machine is realized by a run of the whole between presents with those bearers. -/
theorem bearer_run_realized (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (hs : ContSufficient (orgDyn al Lreg hunit) OPres.bearer) {a c : T} {β β' : Bearer W}
    (r : Run (bearerDyn (T := T) al) a c β β') :
    ∃ x y : OPres W, x.bearer = β ∧ y.bearer = β' ∧ Run (orgDyn al Lreg hunit) a c x y := by
  induction r with
  | @seg a b p hab h =>
    obtain ⟨x, hxv, hxb⟩ := h.1 a (tle_refl a) hab
    have hc : p b = p a := h.2 b hab (tle_refl b)
    have hadm : (orgDyn al Lreg hunit).L.Adm a b (fun _ => x) :=
      ⟨fun t _ _ => hxv, ⟨fun t _ _ => rfl, hrest a b x hxv hab⟩⟩
    exact ⟨x, x, hxb, hc ▸ hxb, Run.seg hab hadm⟩
  | @ev a x y h =>
    obtain ⟨p, q, hpq, hp, hq⟩ := h
    exact ⟨p, q, hp, hq, Run.ev hpq⟩
  | @seq a b c x y z _ _ ih₁ ih₂ =>
    obtain ⟨x₁, y₁, hx₁, hy₁, r₁⟩ := ih₁
    obtain ⟨x₂, z₂, hx₂, hz₂, r₂⟩ := ih₂
    obtain ⟨z', r₃, hz'⟩ := hs b c x₂ y₁ z₂ (Run.valid r₁).2 (hx₂.trans hy₁.symm) r₂
    exact ⟨x₁, z', hx₁, hz'.trans hz₂, Run.seq r₁ r₃⟩

/-- **The bearer-level boundary run relation of the whole is exactly the run relation of the
reorganization machine.** -/
theorem bearer_bRun_iff (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (hs : ContSufficient (orgDyn al Lreg hunit) OPres.bearer) (a c : T) (β β' : Bearer W) :
    BRun (orgDyn al Lreg hunit) OPres.bearer a c β β' ↔
      BRun (bearerDyn (T := T) al) (fun β => β) a c β β' := by
  constructor
  · rintro ⟨x, y, hx, hy, r⟩
    exact ⟨β, β', rfl, rfl, hx ▸ hy ▸ run_bearer al Lreg hunit r⟩
  · rintro ⟨_, _, rfl, rfl, r⟩
    obtain ⟨x, y, hx, hy, r'⟩ := bearer_run_realized al Lreg hunit hrest hs r
    exact ⟨x, y, hx, hy, r'⟩

/-- **Exact replacement at cuts by the bearer-level machine.**  For every outer context with at
least one step and any number of cuts, the declared cuts are jointly realized by the organized whole
(through jointly formed presents) iff they are jointly realized by the bearer-level machine.  Given
the premises, the outer context needs only the bearer at each cut; the exogenous reference, shared
assignment and responses may be forgotten without changing any cut-level joint answer. -/
theorem cutJoint_replace_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (hs : ContSufficient (orgDyn al Lreg hunit) OPres.bearer)
    {Y : Type} (Ro : Y → Y → Prop) (at' : Y → T × Bearer W) (o₀ o₁ : Y) (os : List Y) :
    CutJoint (orgDyn al Lreg hunit) OPres.bearer Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint (bearerDyn (T := T) al) (fun β => β) Ro at' (o₀ :: o₁ :: os) :=
  cutJoint_replace hs (contSufficient_of_injOn _ _ (fun _ _ _ _ h => h))
    (bearer_bRun_iff al Lreg hunit hrest hs) Ro at' o₀ o₁ os

end Machine

end ASIMath
