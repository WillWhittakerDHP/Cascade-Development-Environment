import ASIDyn.Dynamics13.Math.Guide
import ASIDyn.Dynamics14.Math.Observe
import ASIDyn.Dynamics15.Math.Schedule
import ASIDyn.Dynamics15.Math.Attach
import ASIDyn.Dynamics17.Math.TimeAttach
import ASIDyn.Dynamics17.Math.Joint
import ASIDyn.Dynamics18.Math.Pair

/-!
# ASIDyn.Dynamics18.Math.Entry — one route through the checked Dynamics mathematics

STATUS: Private candidate of the isolated ASI extension (Dynamics18; not accepted, not promoted; Cascade unchanged).
Generic.  This module is the public entry of the private `ASI_Dynamics18` target.  It imports the selected checked
leaves (the accepted Dynamics17 closure: Dynamics10–17 mathematics over the V3Migration01 base) and the one additive
Dynamics18 leaf `Pair`.  It declares nothing: every name below is an inherited declaration, found where it was
checked, under its original name.  Importing `ASI_Dynamics18` brings all of them.

Namespaces: `ASIMath` (laws, runs), `ASIMath.TimedInput` (`pairDyn`), `ASIMath.Inquiry` (histories, questions,
transport, durations on histories, joint time, Dynamics18 `Pair`), `ASIMath.Duration` (`Dur`, `AtLeast`),
`ASIMath.Dynamics` (receiver lift/projection), `ASIMath.Dynamics.Flat3` (regroup), `ASIMath.Dynamics.Schedule`
(finite schedules), `ASIMath.Dynamics.Readings` (`Step`, retained words).  Open
`ASIMath ASIMath.Inquiry ASIMath.Duration ASIMath.TimedInput` for most of the route (`TimedInput` for `pairDyn`).
A name marked *(interpreted, outside this entry)* lives in an interpretation module; a consumer must import that
module to use it.

## 1. Form and change: which law supplies what

| role | declaration (module) | supplies |
|---|---|---|
| interval law | `ILaw` (`ASIMath.Interval`): `Adm a b p` with `ext`, `glue`, `mono` | admissible segments `p : T → V` on `[a, b]` |
| dynamics | `Dyn` (`ASIMath.Run`): `L`, `Φ`, `E`, `formed`, `unit`, `ev_valid` | `Φ` the formed **present**; `L` the **segment** law (formed throughout by `formed`); `E` the untyped **event** relation (both ends formed by `ev_valid`); `unit` makes every formed present a zero-length segment |
| building a dynamics | `Dyn.ofFormation Φ Lreg E` (`ASIMath.Run`), `Throughout`, `ILaw.inf` | segments formed throughout and regular |
| typed events | a relation `Ev : O → V → V → Prop` beside `D.E`; histories carry `Ev`, and `Hist.run` needs `∀ o x y, Ev o x y → D.E x y` | the shared typed event relation; formed endpoints of a step come from `hΦ : ∀ o x z, Ev o x z → D.Φ x ∧ D.Φ z` where a result asks for it |
| runs | `Run D a c x y`, `Run.cut`, `Run.cut_witness`, `Run.maintains` | bare existence of a connection; not data |

A **formed present** is `D.Φ x`.  A history's visited presents are formed when the typed steps relate formed presents
(`Hist.visits_formed hΦ`); its start is formed (`Hist.start_formed`).

## 2. Compose an actual history

* `Hist D Ev a c x y` (`ASIDyn.Dynamics13.Math.History`): `done a x hx`, `seg p hab hp hx rest`, `evt o h rest`.
  Data in `Type`: profiles, junction presents and operations are retained.  `HistCase D Ev a c`, `histModel`,
  `histModelFrom`, `SegCase`, `SegCase.toHist`, `endpointModel`.
* **Shared-present append**: `Hist.append h₁ h₂` needs `h₁ : Hist D Ev a b x y` and `h₂ : Hist D Ev b c y z` — the
  SAME present `y` at the SAME time `b`.  `append_ops`, `append_stepList`, `append_word` (Dynamics15
  `Schedule`); `Hist.visits_append_iff`, `Hist.timeIn_append`, `timeIn_append_split` (Dynamics16).
* **Finite schedule at named junctions**: `schedJoin_hist` (Dynamics15 `Schedule`): a realized Dynamics10 `SchedJoin`
  over stages and named witness presents gives an actual history; `block_hist` for one block.  The adverse unshared
  junction stays a separate result: Dynamics15 `unshared_no_history` *(interpreted, outside this entry:
  `ASIDyn.Dynamics15.Interp.Schedule`; Dynamics10 `ThermalUnshared`)*.  Recut: Dynamics15 `recut_sites`,
  `nonstrict_sites` *(interpreted, outside this entry)*; Dynamics04 `Recut`.
  Same-time order: several typed steps at one stamp are kept in log order (`Hist.ops`, `stepList`); Dynamics14
  `Instants` says where several presents share a stamp (`visits_unique_of_no_step`, `visits_side_of_step`).
* **From component profiles with a connector** (Dynamics18 `Pair`): `pairHist`, its projections `pairFst`, `pairSnd`
  (`pairFst_pairHist`, `pairSnd_pairHist` by `rfl`), the connector at every joint visit `pair_visit_conn`, and the
  adverse `no_joint_of_conn_fail`, `not_pair_adm_of_conn_fail`.  `pairFst`/`pairSnd` cannot infer the other
  component's dynamics, keys and connector from `hstep`; give them by name (`pairFst (D₂ := …) (π₁ := …) (π₂ := …)
  (C := …) hstep`) or by an expected `HistMap` type.  The joint law is the inherited `pairDyn`/`pairL`
  (`ASIMath.TimedInput.Joint`).

## 3. Transport, read and forget

* **History maps**: `HistMap D Ev D' Ev'` (`f`, `formed`, `seg`, `step`) and `HistMap.hist` (Dynamics15
  `Transport`): same times, same operations (`ops_hist`), images of visits (`visits_hist`), `comp`, `hist_comp`.
* **Nested/flat**: `Flat3.toFlatMap`, `toNestedMap`, `toNested_toFlat`, `toFlat_toNested`, `caseEquiv`
  (Dynamics15 `Regroup`); time sets `Flat3.toFlat_timeIn`, `nested_timeIn_recover` (Dynamics17).
* **Receiver, one way**: `recvProj` (projection; every outer history, no premise), `recvLift κ out N β` (lift on
  a chosen bearer `β`; premise `N : Rc.Total`), `proj_lift`.  Recovery `visit_eq_completion`, `recover_reading`
  (Dynamics15 `Attach`) and `recover_timeIn` (Dynamics17 `TimeAttach`) need `N : Rc.Total`, `Rc.F.Det Rc.D.Φ` and
  `BearerKept Rc`, and use the bearer of the START present; `recover_reading` also needs the channel to read the
  receiver only through `(bearer, ref)` (its `ψ` premise).  Durations: `proj_timeIn` (unconditional), `lift_timeIn`
  (`N` only), `timeIn_of_visit_law` (agreement at actual visits in the open window), `visit_law_of_det` (`N`, `Det`,
  `BearerKept`).  Limit:
  `two_lifts_same_projection` gives two lifts on bearers `β₁`, `β₂` the same projection; that the lifts differ
  when `β₁ ≠ β₂` comes from the field `Recv.Total.bearer` and is not a separate theorem here.
* **Visits to retained words and selectors**: `Hist.word π`, `Hist.retained π`, `Retained.Sees`, `Window`,
  `Channels`, `Selector`, `HistCase.Reading`, `HistCase.reports`, `HistCase.occupies`, `HistCase.logComplete` (Dynamics13/14); `reads_word_iff`,
  `sees_retained_iff`, `reading_iff_sees`.  The **empty history** `Hist.done` visits one present at one instant
  (`visits_done_self`) and its word is empty (`readsFrom_done_iff`, `done_reads_ne_visits`: reading and visiting
  differ there).  **Actual event sides**: `Step`, `Hist.stepList`, `Readings.firstVal`, `Readings.lastVal`, `visits_side_of_step`,
  `start_is_pre`, `stop_is_post` (Dynamics14 `Sides`, `Instants`).
* **Limit on whole-word recovery**: equal readings do not make equal words; a realized word is the retained word of
  an actual history exactly when it is in range of the key (`word_iff_inRange`, `not_word_of_offRange`,
  `exists_realized_not_word`; Dynamics14 `Supplied`).  At a general key `histFutures_subset_attain` can be strict
  (Dynamics13 `History`); equality holds at `id` or a surjective key (`histFutures_eq_attain_of_surjective`).

## 4. Ask a question; accumulate duration

* **Status on the record fiber** (Dynamics13 `Inquiry`): `Model`, `Obs`, `Model.fiber`; `Impossible`,
  `DeterminedTrue`, `DeterminedFalse`, `Mixed` are Cascade's `QuestionStatus.Inconsistent`, `Entailed`, `Excluded`,
  `MixedAnswers` on `M.fiber o`; rules `DeterminedTrue.intro`, `DeterminedFalse.intro`, `Mixed.intro`,
  `Impossible.intro`, `Mixed.not_determines` (to Cascade `Determination`), the routine in `Guide`.
* **Duration** (Dynamics16 `Duration`): `Dur S s e d` — certificate class: finitely many pieces, each held throughout
  or nowhere on its open interior (`dur_iff_ivUnion`); `Dur.unique`, `Dur.congr` (open window only), `Dur.cat`,
  `Dur.split`, `Dur.mono`, `Dur.Icc`, `Dur.of_eq` (rewrite the value), `Dur.modify_list`, `Dur.compl`,
  `Dur.diff_of_sub` (Dynamics17).
  `AtLeast S s e τ` is the inner bound, defined for every set; `Dur.atLeast_iff` turns it into `τ ≤ d` ONLY with a
  certificate.  No Lebesgue correspondence is proved.
* **On a history** (Dynamics16 `HistDuration`): `Hist.timesAny`, `timesAll`, `TimeIn h P s e d` (any-side, with
  occupancy at event stamps), `timeIn_all_iff` (coverage premise), `timeIn_scan`, `timeIn_of_log` (premises:
  `SegConstB`, a step law `hg`, the start value), `timeIn_iff_seen` (from retained at-time readings).
* **Transport of duration** (Dynamics17 `TimeTransport`): `HistMap.timesAny_hist`, `timeIn_hist_iff`,
  `timeIn_hist_of_agree` (agreement at actual visits in the open window), `atLeast_hist_iff`, `hist_append`,
  `timeIn_hist_append_split`.
* **Joint time** (Dynamics17 `Joint`): on one history `Hist.timeIn_joint_iff_overlap`, `joint_sub_overlap`,
  `overlap_at_step`; on two separate histories `jointTimes` (common clock), `jointTime_le_left/right`,
  `jointTimes_congr_seen`; through a shared witness `proj_jointTimes`, `proj_overlap_iff_joint`,
  **`timeIn_proj_overlap_iff_joint`**.  Product-state log scan `Hist.timeIn_of_logS`.
  Dynamics18 `pairHist_joint_dur` applies the shared-witness theorem to `pairHist`.

## Where a consumer learns which witness and which record

A conclusion about a joint duration needs ONE of: a shared actual history (`timeIn_proj_overlap_iff_joint`, with
the history as an argument), or a common-clock at-time record of both histories (`jointTimes_congr_seen`, with the
at-time agreement as a premise).  Separate durations alone do not decide it (Dynamics17 `separate_same_joint_differs`
*(interpreted, outside this entry: `ASIDyn.Dynamics17.Interp.Basin`)*, on its uncoupled family).  A finding's record is the `Obs` of its `DeterminedTrue`/`Mixed` statement; its family is
the `Model`.  Read both from the statement, not from the name.

## Map to the existing arrangement

`ASI_Math` and `ASI_Interpretations` (V3Migration01) are unchanged and do not import this entry.  The `ASIMath.*`
modules named above are members of `ASI_Math`'s glob; the `ASIDyn.*` modules are the private Dynamics targets.
Downstream (not imported here): `ASI_Interpretations_Dynamics18` with consumer checks `ASIDyn.Dynamics18.Interp.*`.
-/
