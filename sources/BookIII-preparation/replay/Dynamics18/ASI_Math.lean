import ASIMath.Interval
import ASIMath.Context
import ASIMath.Rate
import ASIMath.Run
import ASIMath.Assembly
import ASIMath.Move
import ASIMath.Whole
import ASIMath.Interface
import ASIMath.Organized
import ASIMath.Optional
import ASIMath.RealRate
import ASIMath.CascadeLink
import ASIMath.Formed
import ASIMath.Components
import ASIMath.OrganizedComponents
import ASIMath.Connected
import ASIMath.OuterCoupling
import ASIMath.Shape
import ASIMath.MemberAssembly
import ASIMath.Contextual
import ASIMath.WitnessCoordination
import ASIMath.OptionalAssembly
import ASIMath.ChannelAssembly
import ASIMath.MonotoneBalance
import ASIMath.Corridor
import ASIMath.ChannelFit
import ASIMath.ChannelSeg
import ASIMath.Trace
import ASIMath.Feedback
import ASIMath.Realization
import ASIMath.OptionalRealization
import ASIMath.FeedbackRun
import ASIMath.RMoore
import ASIMath.PresentConfig
import ASIMath.CoupledFormation
import ASIMath.InputHistory

/-!
# ASI_Math — central entry of the ASI abstract Cascade extension (candidate; MathDev-08 surface)

An isolated, declared extension that sits beside the read-only `Cascade.lean` and `ASI_Cascade_Domain.lean`.
It is a body of *interpreted, qualitative* mathematics for dynamic systems (a house is the intended
application) whose Boolean questions are answered through readings, connected parts and events.
Keep three things apart throughout: what is **true of a physical system**, what a **representation**
(these structures) says, and what is **known**.  A model's laws are *supplied* by an interpretation, never
derived here; nothing here claims an actual-house warrant.  All declarations are candidate source: their verification and review status is only what the
build and review recorded in the MathDev-08 account (inherited modules keep their earlier scope); a successful build is not scientific acceptance.  There is no
canonical promotion and no change to Cascade.

## 1. The account in one paragraph

A **formed present** is a condition that satisfies its constitutive laws *at one instant* (formation is
point-wise and never contingent on represented change).  An **organized whole** forms a present from an
organization (which fixes the membership), installed member data, an exogenous reference, and a
*completion* — a shared assignment and the members' responses — such that every member's law holds at
the same assignment and the responses balance.  The completion is *re-formed* at every present; whether it
is unique is a separate property (`CompletionUnique`), not assumed.  Time enters as **segments** (formation
throughout a closed interval, with the organization and installed data — the **bearer** — fixed) joined by
**events** (membership change, admission, removal, transport of the borne condition), composed into
**runs** only through shared intermediate presents.  What may be **retained or exposed** of a formed present
is a *boundary* map; the account gives sufficient conditions (necessity is not claimed) under which a boundary suffices for answers,
for continuation, and for composition with an outer context, together with examples where it does not.

## 2. Reading order and what each layer supplies

1. **Generic time structure (no physics).**  `Interval` (`ILaw`: a local interval law, `Throughout`,
   `join`, gluing `ILaw.join_adm_iff`; `cellOnly_pt` contrasts a cell-only law, silent at zero length, with
   point-wise formation `throughout_pt`), `Context` (`ConstOn`), `Rate` (`RBoundLaw`: rate bounds,
   maintenance, order-only exit/entry bounds), `Run` (`Dyn`, `Run`, `Run.cut` restriction through a witness,
   `Run.unit_of_valid` valid unit presents, `Run.maintains`).
2. **Assembly and hiding at one instant.**  `Assembly`: `Reconstructs` (every matching pair of readings is
   the pair of readings of ONE larger present), `reconstructs_iff_mixingClosed`, `coarse_not_reconstructs`
   (pairwise possibility is not a shared witness), `reconstructs_sigmaPair` (pooling behind a *carried*
   key is automatic), derived-condition extension `Ext`, and `Img`/`Assembled` with
   `replace_exact_iff_image_eq` (static replacement exact iff boundary images agree).
3. **Link-induced sharing (new in MathDev-04).**  `Components`: members partitioned into components with
   one shared assignment each; `exists_valid_iff` (a formed present exists iff every component admits its
   own completion — C19), `member_possible_not_component_formed` (members possible alone, tied together,
   need not be jointly formed), and hiding-before-pooling (C28): `sepObs_iff_reconstructs`,
   `pinned_not_joint`, `pinned_sum_not_joint`.  `OrganizedComponents`: organized-whole formation at an
   organization is the one-component case (`OPres.valid_iff_compAt`).
4. **Membership, organization and events.**  `Move` (organization/move kernel, `Pres`, `PStep`,
   `seq_pstep_iff`), `Whole` (the all-active static whole), `Organized` (`OWhole`, `OPres`, `OPres.Valid`,
   `OPres.bearer`, `OEvent`, `orgDyn`, `oevent_iff_pstep`, `oevent_seq_iff`, `Run.org_changed`,
   `Whole.toOWhole_valid_iff`), `Optional` (`Opt3Spec`, `attach_event_iff`: exactly when an admission
   event holds).
5. **Temporal interfaces.**  `Interface` and `Formed` keep FOUR claims apart for a boundary `b`:
   (i) *present-question* sufficiency — `b` determines a Boolean answer (`Img`, `Assembled`);
   (ii) *endpoint* reachability — `BRun`; static image equality does not give run equality
   (`static_image_not_run_image`); (iii) *continuation from a specified formed start* —
   `ContSufficient`, exactly Cascade's `RestrictedStepsLift.StepsLiftAtTargets`
   (`contSufficient_iff_backAtTargets`) and exactly anchored route lifting
   (`contSufficient_iff_anchoredLifting`); (iv) *outer-class* sufficiency — `bRun_comp_of_sufficient`,
   `cutJoint_of_contracts`, `cutJoint_replace`.  (iii) is sufficient, not necessary, for composition of boundary
   runs (`ThermalR.B3_bRun_comp`) and cannot be dropped (`hid_not_sufficient`, `not_bRun_comp`,
   `not_cutJoint_of_contracts`).  The unrestricted `ContSufficientAll` saturates formation by the boundary
   (`ContSufficientAll.sat`) and is exactly Cascade's `StepsLift` (`contSufficientAll_iff_back`).
   For an organized whole the **bearer** is a continuation-sufficient, *information-losing* interface under
   two premises that carry the physical content (rest permitted; events transferable along the bearer):
   `orgDyn_contSufficient_bearer`, then exact replacement at cuts by the bearer-level machine
   (`bearerDyn`, `bearer_bRun_iff`, `cutJoint_replace_bearer`).  A **faithful** interface (bearer plus
   exogenous reference under unique completion) is sufficient for every dynamics (`contSufficient_retain`).
   `CutJoint` couples an outer relation to the inner account at declared cuts only; predicates on exposed
   cut values are expressible, nothing constrains hidden inner values or an interval's interior.
6. **Coupling beyond the cut list (new in MathDev-04, bounded).**  `Connected`: the joint law of members
   with an interval connector (`ILaw.joint`, `joint_adm_iff`, `joint_adm_pack`, `joint_iff_free_and_connector`;
   R06 `wholeAdm_iff`/`pack_adm_iff` in order-only form; these are definitional unfoldings true for every
   connector, with no restricted connector class stated), restriction of a joint run to a member
   (`run_member`; assembling independently supplied member runs needs a common shape and is NOT claimed),
   derived members with throughout-graph connector (`derived_adm_iff`, `derived_zero_length`,
   `derived_unique`, `derived_conservative`; R08), trace-readout replacement (`trace_replace_iff`,
   `cut_blind_to_hidden`) and restricted dynamics (`Dyn.restrict`, `contSufficient_restrict`,
   `restrict_not_contSufficient`).  `OuterCoupling`: the bearer of an organized whole stays
   continuation-sufficient under an outer interval constraint that reads only through the bearer
   (`orgDyn_restrict_contSufficient_bearer`, `bearerGate`, `orgDyn_gate_contSufficient_bearer`); since the
   bearer is constant on segments this is a modest statement about start-bearer conditions; an
   interval constraint on hidden interior values need not preserve sufficiency.  `OuterThermal` consumes
   `OuterCoupling` with a gate that removes pre-admission duration (so it does not test the inherited run).
   `Components`/`OrganizedComponents` have no interpreted consumer; `Connected`'s `ILaw.joint` is not what
   the member-history construction below uses (it uses the shared channel and balance of `OPres.Valid`);
   its `Dyn.restrict` is the `κ = True` case of the contextual dynamics below.
6a. **Member histories on a common shape (MathDev-05).**  `Shape`: a finite list of pieces (segment over a closed
   interval, event at an instant) and `ShapeRun`, with the normal form `run_iff_shapeRun` (every run has a finite
   shape) and `shapeRun_append` (concatenation through ONE shared present).  `MemberAssembly`: a formed present of
   an organized whole is exactly a **shared channel** `OChan` (exogenous reference, shared assignment) with
   **member conditions** `Conds` indexed by membership — a member absent from the organization has no installed
   datum or response, so none is invented (`OPres.assemble`/`chan`/`conds` are mutually inverse; the whole carries
   no state above its channel and compatible members).  `SegHist` assembles independently supplied member
   histories; `orgDyn_seg_iff_assembly` identifies admissibility with the member laws at the shared channel, the
   joint balance at every instant, fixed installed data and the regularity law; `orgDyn_seg_restrict` returns
   member histories; `seg_ref_ext` (unique completion determines a segment from bearer and reference trace);
   `MPiece`/`AsmRun` with `asmRun_iff_shapeRun`/`run_iff_asm`/`asm_seg_evt_seg` (a run over a shape = member data
   chained through shared cut presents); `oevent_members` (an event member by member: lawful change for members on
   both sides, an admission premise for entering members, nothing for leaving ones); `cellOnly_not_glue` (an
   all-pairs condition need not glue).  **Honest scope:** `law`, `bal` and `Lreg` are supplied and unrestricted, so
   `orgDyn_seg_iff_assembly`/`oevent_members`/the round trip are definitional unfoldings, not a characterization of
   a restricted connector class (no structured balance class is stated); the connector content is the shared
   channel plus balance supplied by the interpretation, and the instantaneous connector does not express R06's
   cell connectors.  **Witness compatibility:** `exists_seg_iff_selection` is itself an unfolding; what is
   demonstrated is `ASIMath.WitnessCoordination` (with non-unique completion the segment is not determined by
   bearer and reference and pointwise-valid selections need not be regular; an instance forcing an early choice
   is not built), whereas in both interpreted wholes completion is
   unique, so no consumer has a genuine choice and `ASIInterp.ThermalR.pointwise_not_segment` shows only that formed
   presents at every instant do not give a regular history.  Only a supplied finite shape is assembled;
   arbitrary asynchronous refinement of two shapes is not built.
6b. **Contexts that read changing inner values (MathDev-05; interior readings of `σ` and the reference by the context, with rest-based bearer sufficiency — NOT the retained-trace machinery of 6c).**  `Contextual`: `Dyn.within D κ J` is `D` in a
   context — a point condition `κ` and an interval law `J`; formation is `D.Φ ∧ κ` (still point-wise), a segment
   keeps `κ` throughout, an event keeps `κ` on both sides.  This replaces `Dyn.restrict`'s unit premise (a
   value condition may exclude formed presents; `hJ` is asked only of context-formed ones).  Four distinct claims:
   lossy sufficiency (a sufficient condition only) of an interface under rest and event-transfer within the context
   (`contSufficient_within_of_rest`, `orgDyn_within_contSufficient_bearer`); exact replacement at declared cuts by
   the interface machine under those premises (`Dyn.bmach`, `cutJoint_replace_bmach`,
   `cutJoint_replace_within_bearer`; only soundness `run_bmach` without them); faithful retention under unique
   completion (`contSufficient_within_retain`), a baseline and not evidence for a smaller interface; and
   supported non-fit, of two kinds: zero-duration event-transfer non-fits (`thermal_lower_not_bearer`,
   `bearing_engaged_not_bearer`) and a positive-duration non-fit where a forcing interval law forbids rest
   (`thermal_forced_not_bearer`).  Scope: the sufficiency theorem never reads a segment's interior (it continues by
   resting); the interior enters through which segments exist in the context (`*_interior_bite`) and through the
   forcing non-fit; the class is rest-admitting, event-transfer-safe contexts.  The exact replacement quantifies
   over outer relations on *bearer cuts*; outer relations reading `σ` or the reference are not covered by the
   machine (only by the faithful `retain`).  The inherited runs are runs in slack contexts (nonemptiness at
   positive duration with a later admission event, not the context shaping the run).  Interpreted consumers:
   `ASIInterp.ThermalContext`, `ASIInterp.BearingContext`.
7. **Real analysis (needs Mathlib at the pinned commit).**  `RealRate`: over ℝ a rate bound *is*
   Lipschitz regularity (`rbound_iff_lipschitzOnWith`), hence continuity and an exact first crossing time
   (`RBoundLaw.exists_first_crossing`); the same statement is false over ℚ (`rat_crossing_fails`).  A
   scalar Lipschitz extension (`lipschitz_extend`) extends only a readout, not a jointly formed behaviour
   (`ASIInterp.ThermalR.scalar_extension_not_joint`).
8. **Links to Cascade (read-only).**  `CascadeLink`: `mixingClosed_iff_keyedMixingClosed` and `img_iff_hide`
   are identifications with Cascade's `Reconstruction.KeyedMixingClosed` and the image `b '' Set.univ`
   (V2 `Grain.Hide`); `bRun_iff_push` (boundary runs are the pushforward `Relation.Map`, V2 `Push`),
   `contSufficientAll_iff_back` (Cascade `StepsLift`), and the
   route-lifting consequences.  The organization/membership layer (`Move`, `Whole`, `Organized`, `Optional`,
   `Components`, `Connected`) imports no Cascade; the physical link to Cascade is the thermal shared
   assignment (`ASIInterp.LinkR`).

## 3. Which Boolean queries these support

* *Is a boundary reading realizable / answerable?*  `Img`, `Assembled` (static).
* *Can a part be replaced without changing an outer answer?*  Statically: image equality.  Over time:
  boundary-run equality (`bRun_replace_iff`); at cuts for a bearer: `cutJoint_replace_bearer`; for outer
  contexts reading a segment trace: `trace_replace_iff`.
* *Is a condition maintained across segments **and events**?*  `Run.maintains` with a segment lemma and an
  event lemma (instances: `thermal_maintains`, `bearing_maintains`).
* *When does a threshold test first fail?*  `exit_lower_bound` (order-only, one-sided) and the exact
  `exists_first_crossing` (ℝ, two-sided, attained).
* *Does an outer condition on an inner value over an interval leave the interface enough?*
  `orgDyn_within_contSufficient_bearer` under rest and event transfer within the context
  (`thermal_le_contSufficient`, `bearing_le_contSufficient`: upper bounds on the interface temperature /
  settlement); not for every context (`thermal_lower_not_bearer`, `bearing_engaged_not_bearer`), where the
  faithful `retain` still works (`thermal_lower_retain`, `bearing_engaged_retain`).
* *Does the inherited nonconstant run with a later admission survive the context?*  `thermal_run_ctx`,
  `bearing_run_ctx`; the context reads the interior (`thermal_interior_bite`, `bearing_interior_bite`).
* *Did membership change, and did the answer change with it?*  `OEvent`, `attach_event_iff`;
  `ASIInterp.BearingR.engaged_flips`.
* *Can independently possible members be formed together?*  Not in general: members possible alone,
  when tied to one shared assignment, need not be jointly formed
  (`member_possible_not_component_formed`).  Members in different components need no common
  assignment or balance, only the common installed data and exogenous reference, and then a formed
  present exists iff each component admits its own completion (`exists_valid_iff`,
  `separate_components_formed`).

## 4. What is proved, supplied, restricted, open

* **Proved at stated hypotheses** (generic): all theorems named above, each at its own hypotheses; no
  missing proof is an axiom.
* **Supplied by an interpretation**: member laws, balance, regularity/rate laws, admission conditions,
  allowed moves, outer relations, outer interval constraints.  Rest-permitted and event-transferable are
  premises of `orgDyn_contSufficient_bearer`, not consequences of formation.
* **Restricted**: `CutJoint` is cut-only; `run_member` is restriction, not reconstruction of an independently
  supplied whole; `Components.κ` is supplied, not derived from links; `OuterCoupling` covers constraints
  that read through the bearer; no theorem composes several organized wholes, arbitrary wiring or continuous
  outer feedback; C19's gating/floating branches and the cluster laws are not ported.
* **Open**: assembly of member histories without a supplied common shape (asynchronous refinement);
  per-member event locality (the interpretation supplies `Allowed`); necessity of the context premises
  (rest, event transfer within the context are sufficient, not shown necessary); contexts whose point
  condition is not respected by admission need a refined or faithful interface (shown only as non-fit
  examples); an interpreted consumer of `Components`/`OrganizedComponents`; zero-cell/interior conditions
  for organizations whose membership changes inside an interval; modes, ambient and geometric structure
  (C23/C33/C35 originals were not supplied to this candidate).

## 5. Interpretations (downstream; navigation only, never imports)

`ASI_Interpretations` imports this file.  `ASIInterp.ThermalR`/`BearingR` (real nonconstant joint behaviours
with an admission event), `LinkR` (the thermal shared assignment is Cascade's `SeriesDivider.interfaceValue`),
`FormedThermal`/`FormedBearing` (formed interfaces; the Boolean answer is not a continuation interface),
`BearingSolve` (the bearing admission transfers along the bearer, by the intermediate value theorem),
`ThermalContext`/`BearingContext` (value-reading contexts; non-fit; faithful retention),
`AssemblyConsumers` (inherited runs as assembled member data; segments determined by bearer and reference;
`pointwise_not_segment`), `OuterThermal` (the thermal whole under an outer bearer gate), and the earlier ℚ
instances `Thermal`, `Bearing`, `Link` (history/cross-check).

6c. **Functional members, a pooled balance, and composition through a changing retained trace (MathDev-06).**
   `ChannelAssembly`: for a *functional* organized whole (`Functional`: the member law determines the response from
   the member's own datum and the shared channel) a formed present is the assembly of its bearer and its channel
   (`eq_assemble`), formation is ONE channel-level condition `ChanOk` (`valid_assemble_iff`), a segment is a bearer
   and a channel history (`orgDyn_fnSeg_iff`, `agree_fnSeg`), and unique completion is uniqueness of the shared
   assignment (`completionUnique_iff_sigma`).  `MonotoneBalance`: `SlopeAgg` (a pooled response, continuous, slope
   at least `m > 0`) gives existence (`exists_solve`, intermediate value theorem), uniqueness, and the derivation of
   a drift bound on the shared assignment from a drift bound on the reference (`lip_rate'`).  `ChannelFit`:
   `Functional.Fits` (the per-bearer pooled structure, discharged by an interpretation from its member laws) and
   `segFit_pooled`.  `ChannelSeg`: `exists_seg_pooled` builds a joint segment from a bearer's member data and a
   reference profile, `seg_unique_pooled` shows it is unique in the class.  `Trace`: `SegFit`/`EvFit`
   (specified-trace fitting, realization hypotheses), the trace machine `Dyn.tmach` (its segments are exactly the
   traces of `D`-segments, glued by `SegFit`), `krun_lift` (a run of supplied retained pieces — segment profiles
   and event readouts — is realized from EVERY formed start with the right retained value, the supplied traces
   kept exactly), `segFit_of_rest` (the constant-boundary-and-rest mechanism of `Contextual` is the special case in
   which the transferred segment is rest), `segFit_within`/`evFit_within`, `cutJoint_replace_trace`.  `Corridor`:
   a two-sided rate law that forbids rest.  `OptionalAssembly`: the admission event between arbitrary presents.
   These supply a restricted compatibility class (functional members, pooled slope bound) and a retained trace
   that *changes*; they are conditional on `Fits`, the class and the context premises, which the interpretations
   `ASIInterp.BearingTrace` and `ASIInterp.ThermalTrace` discharge for their supplied laws.  Contexts that read
   `σ` or installed data are not covered by the lossy trace; the faithful `retain` baseline and the non-fits of
   `ThermalContext`/`BearingContext` remain.  `Dyn.restrict`'s universal unit premise is not reintroduced
   (`Dyn.within` is used).  **Scope of "changing"**: in both consumers the retained trace that changes is the
   exogenous reference (load, hot end) together with the organization; the contexts of 6c read only that.  No result
   of 6c reads the changing shared assignment, reactions or installed data (those are what 6b's contexts read).
   `KRun`/`Realizes` are profile-level predicates; `KChain` and `realizes_run` turn a realization of time-chained
   pieces into a `Run`.  `Dyn.tmach`, `traceFit_contSufficient`, `bRun_tmach_iff` are exercised by the consumers
   (`bearing_contSufficient`, `bearing_bRun_iff_tmach`, thermal likewise); `segFit_within`, `evFit_within` and
   `cutJoint_replace_trace` are generic results not exercised by an interpretation.

6d. **A response-sensitive connection and joint continuous realization (MathDev-07).**
   `Feedback`: the external participant has its own state `u` (the **drive**, exogenous) and the connection is the
   restricted affine negative-feedback relation `ex x + h · es σ = u` (`h > 0`, supplied): the inner reference
   `x` is *endogenous* (`x = u − hσ`) and is jointly determined with the shared assignment `σ`.  The coupled pooled
   equation `pool s = tgt (u − h s)` is not assumed solvable: `feed_solve`/`feed_unique`/`feed_lip_rate` derive
   existence (intermediate value theorem; the coupled balance keeps slope `≥ m` because the target is monotone),
   uniqueness and a rate bound `m |s − s'| ≤ Λ |u − u'|` from the pooled slope structure `SlopeAgg`, a monotone
   Lipschitz target and a bracket on the admissible drives.  `ConnFits` packages the per-bearer hypotheses a
   consumer discharges; `exists_conn_seg`/`conn_unique` give, from a bearer and a drive profile, a joint history
   whose reference, assignment and member responses are derived (with the rate bound derived), unique in the class.
   `connDyn` has the segments of `orgDyn`; its event `CEvent` keeps the **drive** (not the reference), so the inner
   reference may jump across an event while the outer drive does not.  `connClass` is a class condition on the bearer
   and the drive (carried by the context, not by validity).  `connSegFit` is the profile-preserving fitting for the
   retained value `(organization, drive)` — the connected analogue of `segFit_pooled` — in a context whose law reads
   only the drive trace.  `FeedbackRun`: `Opt3Spec.attach_cevent_iff'`, `exists_conn_attach`/`exists_conn_attach'`
   (the admitted entrant keeps the drive; compatibility `hent` is an explicit hypothesis), `connEvFit`, `extDyn` and
   `conn_run_external` (every run of the connected context projects, through the drive, to a run of the external
   participant's own account), and `conn_drive_separates` (a generic arithmetic lemma: same `(organization, reference)`, different `σ` gives
   different drives when `h ≠ 0`; the interpreted discriminator computes its pair directly).  `krun_lift` (6c) then realizes a
   supplied retained run of the *drive* from every formed start of the class.  What this adds to 6c: the retained
   trace is `(organization, drive)` and the **external law reads the response** — the drive is the inner reference plus
   `h` times the shared assignment — and thereby constrains which reference is possible.  Scope: the connection is a
   restricted family (affine, one shared channel, monotone target); the drive set and class are supplied class-level
   conditions; no necessity of the class or of the retained interface is claimed; `KeyCompat`-style recombination of
   keys alone is not offered (R07's `KeyCompat` and R08's conserved-family obstruction, §7, show key-only recombination
   needs a family-level hypothesis); the account is quasi-static.  **Limits of the maps and tests:** `extDyn` is the supplied drive corridor/set restated as the external participant's account, and `conn_run_external` is a one-way soundness projection (no converse that every external run lifts); the member-history `Agree` is the generic `agree_fnSeg` fact; no event changes the external readout (`CEvent` forces equal drive); `Connected`'s derived-member joint interval laws are not used — the connection is built on `orgDyn`/`Contextual.within`/`Trace`, because its coupling is the pooled channel of `Functional`, not a cut-history connector, and no map to `Connected` is built; the discriminator is point-level (two presents), not an interval-level failure of the old interface.  Interpreted consumers: `ASIInterp.BearingFeedback`
   (a spring loading device of stiffness `1/2`: load `u − σ/2`) and `ASIInterp.ThermalFeedback` (a proportional droop controller: hot
   end `u − σ`).

6e. **One realization principle for both driving conventions (MathDev-08).**  `Realization` proves once what the
   reference-driven pooled solver (`ChannelFit`/`ChannelSeg`, retained value `(organization, ex x)`) and the
   affine-feedback solver (`Feedback`, retained value `(organization, ex x + h·es σ)`) both needed.  The two differ
   in exactly two places: the **driver readout** `rd` (reference, or reference plus gain times response) and the
   **pointwise solver** that produces a formed channel at a driver value.  `Functional.ChanRealizer rd sg Dr m Λ b`
   packages that per-bearer pointwise content (a formed channel at each admissible driver, determination of a formed
   channel by its driver, and the rate bound `m|Δsg| ≤ Λ|Δd|`); `Functional.Driven` asks it of every bearer of a class.
   From `Driven` alone: `Driven.exists_seg` (a history with a prescribed driver profile is constructed), `Driven.unique`,
   `Driven.segFit`, and `Driven.evFit` (event lifting along an allowed transport that is `TransportClosed` for the
   class: an entrant/class closure supplied by the consumer; `Opt3Spec.transportClosed` proves it for admission from
   the explicit entrant datum and compatibility `hent`).  `CEvent al u` is the driver-preserving event; the reference
   account's `OEvent` is `CEvent` at readout `ex ∘ x` (`oevent_iff_cevent`, `run_within_oevent_iff_cevent`), so the
   inner reference is kept by `OEvent` and the drive by the feedback event, as a difference of readout only.
   `Fits.toDriven` and `ConnFits.toDriven` discharge `Driven` for the two consumers; `ConnFits.toFits` records that
   the feedback hypotheses refine the pooled ones (the gain-0 coincidence is of readouts, `driveOf_zero`, not a claim
   about `ConnFits` at `h = 0`).  `segFit_pooled`, `exists_seg_pooled`, `seg_unique_pooled`, `exists_conn_seg`,
   `conn_unique`, `connSegFit`, `connEvFit` and `refEvFit` are now corollaries of the generic theorems.  Cascade link:
   `driven_backAtTargets` / `driven_anchoredLifting` state the consequence as Cascade's formed-relative
   `RestrictedStepsLift.StepsLiftAtTargets` and anchored lifting for the keyed trace; `SegEvtSeg` exposes the shared presents of
   segment ; event ; segment.  `Driven` is a hypothesis on the member laws: no claim that a driver exists, is
   intrinsic state, or that `Driven` is necessary; the class conditions on the context are supplied (`hK3` makes the point condition of the context depend only on class membership and driver value).  Interpreted
   uses: the same-witness admission Runs `ASIInterp.BearingFeedback.bearing_conn_admission_run` /
   `bearing_conn_standard_admission_run` and the thermal analogues, and `*_backAtTargets`.

## 6. Old-to-new names (MathDev-04)

`Joint` → `CutJoint`; `joint_contracts`, `joint_of_contracts`, `joint_pair_iff`, `joint_replace`,
`joint_replace_bearer`, `not_joint_of_contracts` → the same with `cutJoint_`; `thermal_joint_replace` →
`thermal_cutJoint_replace`; `thermal_cuts_joint` → `thermal_cutJoint`.  The earlier header name
`contSufficient_iff_back` never existed: the unrestricted statement is `contSufficientAll_iff_back`, the
formed-relative one `contSufficient_iff_backAtTargets`.  MathDev-05 changes no established generic public name;
it adds the declarations above and corrects stale cross-references in headers (`seg_unique_of_completionUnique`
never existed: `seg_ref_ext`; `pointwise_not_segment` is `ASIInterp.ThermalR.pointwise_not_segment`).

MathDev-06 changes no established generic public name.  New relationships: `SegFit` generalizes the rest-based
transfer (`segFit_of_rest`); `ContSufficient` follows from `SegFit ∧ EvFit` (`traceFit_contSufficient`; the converse
is not claimed); `Functional.assemble`/`fnSeg` refine `MemberAssembly`'s `SegHist.beh` for functional wholes
(member histories become derived, `eq_assemble`).

MathDev-07 changes no established generic public name and adds `Feedback`/`FeedbackRun`.  New relationships:
`connSegFit`/`connEvFit` are the connected analogues of `segFit_pooled`/the 6c event fitting, with the drive
`ex x + h · es σ` in place of the reference `x` as the retained value; `ConnFits` is a separate definition with the same pooled fields as `Functional.Fits`
plus a monotone target and a drive-set bracket (no formal map `ConnFits → Fits` is stated); `connDyn` has the same segments as
`orgDyn` and a different event (`CEvent` keeps the drive).  The old retained value `(organization, reference)`
of 6c is not determined by `(organization, drive)` and conversely not the drive by it (without the shared assignment)
(`ASIInterp.BearingFeedback.bearing_old_interface_insufficient`).

MathDev-08 changes no established generic public name except that `exists_conn_attach`/`exists_conn_attach'` now also return the attached bearer (extra conjuncts; clients destructure one more component) and `bEvFit`/`tEvFit` are stated via `refEvFit`; it adds `Realization`/`OptionalRealization`.  Relationships:
`segFit_pooled`, `exists_seg_pooled`, `seg_unique_pooled` (reference convention) and `exists_conn_seg`, `conn_unique`,
`connSegFit` (feedback convention) are corollaries of `Driven.segFit`/`Driven.exists_seg`/`Driven.unique`; `connEvFit`
of `Driven.evFit`; the bearing/thermal `bEvFit`/`tEvFit` of `refEvFit`; `CEvent`/`connDyn` moved from `Feedback` to
`Realization`, `Opt3Spec.extend` from `FeedbackRun` to `OptionalRealization`, `chanOk_of_valid` from `ChannelFit` to
`Realization`; `bhent` is proved from `bent`.  This supersedes the MathDev-07 remark that no formal map `ConnFits → Fits` is stated
(`ConnFits.toFits`).

## 7. Relations to selected sources (related constructions, not equivalences)

* **R07** `IfaceDet`/`fits_transfer`/`ifaceDet_iff` (source-level, uncompiled): a key is
  sufficient for *same-suffix fit transfer* (every suffix that fits one member of a fibre fits every other) exactly
  when it pins the terminal interface of the prefix — this is not `ContSufficient` (existential continuation), which
  holds for the bearing/thermal traces although they do not pin the interface (`bearing_data_changes_settlement`).  `SegFit` is a related interval-level
  hypothesis for a key that does NOT pin the interface (`π` forgets installed data): fitting is *realized* by
  re-assembling from the start's own data inside a class.  No theorem equates it with `IfaceDet`.
* **C28** `PoolAt` (members sharing a node potential, outflows add): the pooled equation of `Fits` is its real-valued
  analogue at a shared potential, with a slope hypothesis supplying existence/uniqueness; related, not a port.

* **C28/C19 (MathDev-07 re-inspection of the originals):** `PoolAt` and `pool_iff_exists_poolAt` pool members at one
  node potential before any hiding, and `exists_ojoint_iff` chooses one witness per coupling class; the connected
  channel of `Feedback` likewise solves ONE pooled equation per bearer (`conn_unique`) and the outer drive is read
  from the unhidden `(x, σ)`, whereas the retained value `(organization, reference)` kept `x` and hid `σ`.  Related patterns
  only; no port and no equivalence.
* **C19** (`exists_ojoint_iff`): derives coupling from incidence (`Tie`/`Coupled`) and completes components
  independently through a class representative.  `Components` is the component-completion pattern with a
  *supplied* partition; no map recovers C19's complete theorem.
* **R06** (`wholeAdm_iff`, `pack_adm_iff`, `SameShape`, connector): a connector on cut histories of a specified
  shape, needing cell extensionality; R06's start-of-cell/end-of-cell cell connectors are outside the
  instantaneous connector of `MemberAssembly` (no bridge is built).  `Connected.ILaw.joint` also needs interval restriction and gluing; no
  carrier map shows the two history accounts agree.  `MemberAssembly` places member data on a supplied shape of
  `Shape`; it is not R06's packing.
* **R07** (`bestOp`, `RealizesOn`, `JoinKey`, `KeyCompat`, `joinRel_exact`): Push/Back reasoning shares a
  relational pattern with `Formed`.  `KeyCompat` is a family-level hypothesis (every key-matching pair of pieces
  in the two families fits) and `joinRel_exact` then realizes the composition by the *specified* pieces' join,
  whereas `ContSufficient` gives *some* continuation with the same boundary; related sufficient constructions,
  not a theorem equivalence.  R07 remains source-level/uncompiled.
* **R07/R08 (MathDev-07 use; R07 and R08 remain source-level/uncompiled, and R08's conserved-family result is a post-attack unreviewed repair in an integer model):** the R07 reading of `KeyCompat` (a family-level key hypothesis) and the R08
  record that key-only recombination fails on coupled (conserved) families motivated the class-plus-drive
  criterion of `connSegFit` (a fitting hypothesis on a class and a drive set, not on keys alone); no equivalence
  with either is claimed.
* **R08** (`ext_adm_iff`, `zero_length_adm_iff`, `DerivedCuts`, `Gx`): R08 already records the zero-length limit
  of its cell-law account and adds `DerivedCuts`; `Connected`'s throughout graph is a different, sound formation
  convention, not a port.

* **MathDev-12 (C30/C31 ports and shared formation; old → new names).**  `ASIMath.RMoore` ports the C30 relational Moore
  account `Acc` as `RMoore` (`SimD/BackSim/BisimD/IsoD` → `RMoore.Sim/Back/Bisim/Iso`, `couple`, `couple3`);
  update-order schedules, refinement, parameter promotion and Determination ties are NOT recovered (see header).
  `ASIMath.PresentConfig` ports the generic C31 equipment (`Realizable/AtMostOne/Multiple`, `Spatial/Read/Poss/Coherent`,
  `CommonWitness`) and adds the formation-derived `Formed`/`FConfig`; the C31 Changeover/Staged example is NOT recovered.
  `ASIMath.CoupledFormation` is new: `valid_iff` equates a valid present of the coupled whole with an admissible
  couple edge (shared assignment = readout pair), with unique σ (not unique response), possible non-existence of a
  formed present (a deadlock is not the absence of every admissible state), input-indexed change that is not an `OEvent`
  whenever the inputs differ, and Cascade `RoutesLift` on the *unlabelled* admissible step relation for bisimulation
  hiding (it forgets inputs).  `ASIMath.InputHistory` (MathDev-14) adds finite discrete input histories that keep the
  selected inputs and matching intermediate states: composition/cut through one shared intermediate state,
  `Sim` projection and chosen-start `Back` lifting along histories, the labelwise condition `LabelBack` for a prescribed
  source word (restricted to a state-independent translation), a finite counterexample that `Bisim` alone does not give it,
  and the correspondence of histories of `RMoore.couple` with chains of valid presents; no duration, interval profile
  or `Run`/`Trace` adapter is claimed.  Downstream consumers (not imported
  here): `ASIInterp.ValveCoupling`, `ASIInterp.ValveFormation`, `ASIInterp.ValveHistory`, `ASIInterp.ThermalFormation`.
-/
