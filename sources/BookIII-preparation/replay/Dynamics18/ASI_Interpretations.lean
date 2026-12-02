import ASI_Math
import ASIInterp.Thermal
import ASIInterp.Bearing
import ASIInterp.Link
import ASIInterp.ThermalR
import ASIInterp.BearingR
import ASIInterp.LinkR
import ASIInterp.FormedThermal
import ASIInterp.FormedBearing
import ASIInterp.OuterThermal
import ASIInterp.BearingSolve
import ASIInterp.ThermalContext
import ASIInterp.BearingContext
import ASIInterp.AssemblyConsumers
import ASIInterp.BearingTrace
import ASIInterp.ThermalTrace
import ASIInterp.BearingFeedback
import ASIInterp.ThermalFeedback
import ASIInterp.ValveCoupling
import ASIInterp.ValveFormation
import ASIInterp.ValveHistory
import ASIInterp.ThermalFormation

/-!
# ASI_Interpretations — declared interpretation entry (candidate; MathDev-08 surface)

Two layers, kept separate.

**Real joint interpretations (the substantive validation).**  Each is an instance of the *same*
abstract account (`ASIMath.Opt3Spec` / `OWhole` / `orgDyn` / `Run`), over ℝ (Mathlib):

* `ASIInterp.ThermalR` — series interface with a parallel path *admitted by an event*: a nonconstant,
  jointly constrained family before and after, a genuine membership change, a shared-assignment jump
  across the event, an exact irrational crossing time for `σ < 3`, event monotonicity and maintenance
  proved for every run (admission of a cold path, premise `ini`), and a one-point instance of a scalar
  Lipschitz extension that is not a joint trace.
* `ASIInterp.BearingR` — unilateral (contact) bearings sharing a load with an *optional* bearing
  admitted by an event: a kinked response, a Boolean query ("strictly engaged") that is false exactly at the
  admission instant and true again afterwards, an exact engagement time, event monotonicity and maintenance.
* `ASIInterp.LinkR` — the thermal shared assignment is Cascade's `SeriesDivider.interfaceValue`
  (pooled across parallel members), and admission strictly lowers it by Cascade's own monotonicity.

**Formed-interface consumers (MathDev-03).**  `ASIInterp.FormedThermal`: the thermal admission whole's
bearer is a continuation-sufficient (information-losing) interface and its bearer-and-hot-end
retention a faithful one; the Boolean answer `σ < 3` is *not* a continuation interface (positive
duration, although its boundary runs do compose: `ContSufficient` is sufficient, not necessary); the
existing segment ; admission ; segment run is exercised at bearer cuts, and every formed present at
that bearer starts a run with the same cuts (a modest consequence of the admission transfer lemma).  `ASIInterp.FormedBearing`: the Boolean answer
"engaged" is likewise not a continuation interface.  (Sufficiency of the bearing bearer, left open there, is
proved in `BearingSolve`; see below.)

**Member histories and value-reading contexts (MathDev-05).**
* `ASIInterp.BearingSolve` — `bearing_xfer`: admission of the optional bearing transfers along the bearer (the
  jointly formed successor's settlement solves a kinked piecewise-linear balance; existence by the intermediate
  value theorem), hence `bearing_bearer_contSufficient`.
* `ASIInterp.ThermalContext`, `ASIInterp.BearingContext` — the two whole in contexts that read the interface
  temperature / settlement and the exogenous reference **throughout** an interval (`ASIMath.Dyn.within`):
  the inherited nonconstant run with the later admission is a run in the context (`thermal_run_ctx`,
  `bearing_run_ctx`); the context reads the interior (`thermal_interior_bite`, `bearing_interior_bite`); the
  bearer remains continuation-sufficient in upper-bound contexts (`thermal_le_contSufficient`,
  `bearing_le_contSufficient`), with exact replacement at cuts; it is NOT in the lower-bound / engaged
  contexts (`thermal_lower_not_bearer`, `bearing_engaged_not_bearer`: zero-duration event-transfer non-fits)
  where the faithful retention is (`thermal_lower_retain`, `bearing_engaged_retain`; `bearing_completionUnique`);
  at positive duration a rest-forbidding forcing law defeats the thermal bearer (`thermal_forced_not_bearer`).
  The contexts of the inherited runs are slack; see the module headers for the exact scope.
* `ASIInterp.AssemblyConsumers` — the inherited runs as member data chained on the shape
  `[seg 0 2, evt 2, seg 2 3]` (`thermal_run_members`, `bearing_run_members`, which expose the member data), segments
  determined by bearer and reference trace, and `pointwise_not_segment` (formed presents at every instant need not
  give a regular history; non-unique completion, where pointwise-valid selections need not form a segment, is the abstract example `ASIMath.WitnessCoordination`; neither consumer has genuine witness choice).

**Composition through a changing retained trace (MathDev-06).**  `ASIInterp.BearingTrace` and
`ASIInterp.ThermalTrace` discharge `ASIMath.Functional.Fits` for the supplied bearing and thermal laws on explicit
classes of installed data (bearing: member-0 stiffness at least `1`, positive stiffnesses, nonnegative gaps;
thermal: conductance of path 0 in `(0,1]`, `g0 + g1 ≥ 2`, nonnegative far ends), prove `SegFit`/`EvFit` for the
interface trace `(organization, load)` / `(organization, hot end)` in a rest-forbidding forcing context, and realize
the retained run *rising reference on a segment ; admission event ; rising reference on a segment* (an actual `Run`:
`bearing_trace_run`, `thermal_trace_run`) from every formed start of the class in organization `false` at load `0`
(bearing) / hot end `5` (thermal) (`bearing_trace_realization`, `thermal_trace_realization`), with the member histories exposed
(`bearing_member_histories`, `thermal_member_histories`).  Bearing also constructs joint segments from member data and
a load profile (`bearing_segment_from_member_data`, `bearing_segment_unique`), shows that different installed data give
different settlements along the same retained profile (`bearing_data_changes_settlement`; thermal likewise), and gives
two load profiles with the same endpoints, both formed behaviours without the context, only one admitted in it
(`bearing_profile_discriminates`; `bearing_rest_forbidden`), and shows the class is needed (`bearing_segfit_fails_outside_class`:
`SegFit` for the lossy trace fails when member-0 stiffness is `1/4`).  The classes and contexts are supplied; contexts that read
`σ` or installed data are not covered.

**A response-sensitive connection (MathDev-07).**  `ASIInterp.BearingFeedback` and `ASIInterp.ThermalFeedback`
instantiate `ASIMath.Feedback`/`FeedbackRun`.  *Bearing*: the unilateral-contact bearings are loaded through a
linear-spring loading device (stiffness `bh = 1/2`) — load `x = u − σ/2` for drive `u` and settlement `σ`; *thermal*: the
series interface is driven by a proportional droop controller — hot end `x = u − σ` (`th = 1`) with set point `u`
(class: far ends at most `5`, set points `≥ 5`; runs start in organization `false` at drive `0` (bearing) / set point `5` (thermal)).  Each discharges `ConnFits` (the coupled solvability and uniqueness are
derived, not supplied), proves `SegFit`/`EvFit` for the retained `(organization, drive)` in a drive-corridor
context, and realizes the retained run *drive rising on a segment ; admission event ; drive rising on a segment* (an actual `Run` of the connected context, positive duration) from every formed
start of the class at the stated start condition (`bearing_conn_run`/`bearing_conn_realization`, `thermal_conn_run`/`thermal_conn_realization`),
with member histories exposed (`*_conn_member_histories`) and a map of every run to the external drive account
(`*_conn_external`).  Explicit histories from the standard data (`bearing_conn_first_segment`, `thermal_conn_first_segment`: any
segment of the context with the standard bearer and the prescribed drive is the explicit family), the connected
event (`*_conn_event`: the shared assignment drops and the inner reference jumps up, the drive is kept) and the
changing shared response (`bearing_conn_response_changes`, `thermal_conn_response_changes`) are computed **for the standard data** (a general class start is not shown to have a strictly changing response; no single theorem states the conjunction).  **Supported
old-interface discriminator** (bearing): `bearing_old_interface_insufficient` — two formed presents of the class with
the same MathDev-06 description `(organization, load)` and different settlement have different drives, and a drive law
(`u ≤ 11/8`) accepts one and rejects the other, so no function of `(organization, load)` determines the quantity this
connection reads (`bearing_no_function_of_old_interface`; a point-level test, not an interval-level failure).  The external account is the drive corridor restated and the projection is soundness only.  All parameters are supplied; quasi-static; the spring
device and the proportional controller are illustrative physical readings of the supplied laws, with no
actual-house warrant.

**Same-witness admission Runs under the common realization principle (MathDev-08).**  `bearing_conn_admission_run` /
`thermal_conn_admission_run` realize *drive rising ; admission ; drive rising* from every formed class start as one
`SegEvtSeg` (its realization, with the shared presents exposed), using `ASIMath.Realization`; the
`*_conn_standard_admission_run` theorems state, for the standard data and in ONE `SegEvtSeg` (whose `run` is the Run),
the changing shared response (entrant datum `(1,0)`) together with the explicit pieces (first segment `bpres1`/`tpres1`, intermediate present the admitted present, second
segment `bpres2`/`tpres2`).  `bearing_backAtTargets`/`thermal_backAtTargets` and `*_conn_backAtTargets` give Cascade's
formed-relative `StepsLiftAtTargets` for the retained keys via `driven_backAtTargets`.  Event lifting `bEvFit`/`tEvFit` is
`refEvFit`.  Standing limits as before: the class, entrant compatibility and contexts are supplied; the general-class
admission Run does not itself assert the strict change of response, which is computed for the standard data only.

**Outer interval constraint (MathDev-04).**  `ASIInterp.OuterThermal`: the thermal admission whole under an
outer *bearer gate* (positive-duration persistence only in the organization with the admitted path) keeps the
bearer a continuation-sufficient interface (`thermal_gated_contSufficient`, an instance of
`ASIMath.orgDyn_gate_contSufficient_bearer`).  Only the thermal interpretation is supplied here (the bearing bearer's sufficiency, proved later in
`BearingSolve`, has no instance of this gate theorem).  Generic adverse evidence for constraints that read hidden interior values:
`ASIMath.restrict_not_contSufficient`.

**Earlier ℚ interpretations (retained, qualified).**  `Thermal`, `Bearing`, `Link` are the first
candidate's rational instances (stiffness-increase attachment, relocated R13 `Whole`); they predate the
organized-membership account and use order-only arithmetic.  Retained as history and cross-check.

All premises (conductances, gaps, drift `x(t) = 4 + t²`, `P(t) = t`, rate bounds) are *supplied*;
quasi-static; no transient, inertia, duration of admission or actual-house applicability is claimed.

MathDev-12 consumers of generic `ASIMath.RMoore` / `ASIMath.CoupledFormation` / `ASIMath.PresentConfig`:
`ASIInterp.ValveCoupling` (the frozen C30 valve as an `RMoore` coupling, `valve_bisim`), `ASIInterp.ValveFormation`
(the valve through coupled formation; supplied toy premises), `ASIInterp.ThermalFormation` (formation as
admissible-response existence for the thermal interface under supplied laws; readout-forced vs balance-determined shared
assignment).

MathDev-14 consumer of `ASIMath.InputHistory`: `ASIInterp.ValveHistory` (the actual `valve_bisim` through finite input
histories: forward projection, chosen-start lifting with chosen external inputs, the prescribed-word guarantee
`valve_hist_fixed` which holds for the valve shape because the joint step reads only `(cmd, dropV)`, the fact that the
target word does not determine the source word, histories as chains of valid presents, and the `Kopen` zero-step/one-step
contrast).  Supplied toy premises throughout; discrete input words, not duration.
-/
