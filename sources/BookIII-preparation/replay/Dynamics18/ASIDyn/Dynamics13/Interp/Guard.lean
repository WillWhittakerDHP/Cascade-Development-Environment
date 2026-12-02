import ASIDyn.Dynamics07.Interp.ThermalRecord
import ASIDyn.Dynamics13.Math.History

/-!
# ASIDyn.Dynamics13.Interp.Guard — hard guard: one compressed interface, two availabilities of one operation

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 interpretation.  The declared model and numbers of `Dynamics01.Interp.ThermalJunction` and
`ThermalWitness`, unchanged; nothing here describes an installed junction.

## Declared model (inherited)

Two quasi-static junctions joined one way: the initiator's temperature is the passive junction's hot-side
reference.  The typed shared operation is `op = addCold 1` (install one unit cold branch on the initiator); the
passive junction takes part by re-forming on its kept bearer at the newly supplied temperature.  Each junction
carries an installed allowed range `[lo, hi]` for its reference.

The cases of this file are **joint presents** `Junction × Junction`.  They are presents, not histories: a case
holds no time, no segment and no event.  The question asks whether one operation has a step from the present.

## Same entry points as every case

| | |
|---|---|
| model | `joint` (formed joint presents, `thermal.conn.Φ`); `atRecord` (`joint.restrict record₀`) |
| observations | `record₀` (`coarseProbe`: the coarse joint key `pairKey ckey ckey`, which drops both installed ranges); `guardIn`, `guardOut` (`guardProbe 4`: one bit, whether `4` lies in the passive installed range); `rangeProbe.reports r` (the passive installed range itself); `fullProbe.reports k` (the full joint key) |
| question | `available x`: some shared event of `op` starts at `x`; `replays x`: some shared event of `op` from `x` ends at the coarse key of `pA₂ 1` with guard reading "in" |

Stamps.  Every probe is stamped `Stamp.at 1`.  The case data hold no time, so the stamp is a label and no theorem
reads it (`stamp_is_a_label`).  It is kept for two reasons: the compressed-interface reading and the guard reading
are readings of one present, so they carry one instant; and `1` is the instant at which the inherited history has
its event, so the present read is the one from which the operation is asked.

## Results

| record | finding for `available` | controlling declaration |
|---|---|---|
| `record₀` | mixed | interface `Mixed.intro`; witnesses `pA₁ 1` (inherited `evA`) and `xX` (inherited `blocked_reformation`) |
| `record₀` and `guardIn` | determined true | `guardIn_determinedTrue`: interface `DeterminedTrue.intro`, premise `available_iff_guardIn` |
| `record₀` and `guardOut` | determined false | `guardOut_determinedFalse`: interface `DeterminedFalse.intro`, premise `not_available_iff_guardOut` |
| `guardIn` and `guardOut` | impossible (two reports of one probe) | interface `impossible_of_conflicting_reports` |
| `record₀` and range reading `(7, 100)` | impossible (formation law) | `range_vs_formation_impossible`: interface `Impossible.intro`, premise `lower_end_le_six` |
| `record₀` and range reading `(0, 100)` / `(5, 100)` | determined true / false | interface `DeterminedTrue.refine` / `DeterminedFalse.refine` |
| coarse key of `xR 5` and `guardOut` | mixed | `guardOut_elsewhere_mixed`: interface `Mixed.intro`, witnesses `xR 5`, `xR 10` |
| full joint key of `pA₁ 1` | determined true | `liftPending` closed by inherited `thermal_opFitAt` |
| refined key of `pA₁ 1` | determined true | `refined_determinedTrue` (exact guard); `refinedLift` closed by `refined_opFitAt` |

For the second question `replays` (some shared event of `op` from the present ends at the coarse key of `pA₂ 1`
with guard reading "in"): `record₀` and `guardIn` determine it true (`minimal_replay_determinedTrue`).

## Feasible and impossible records

The model is not vacant (`joint_feasible`, `joint_not_vacant`) and the starting record is feasible
(`record₀_feasible`).  The two impossible findings are of different kinds.

* `guard_conflict_impossible`: two different reports of one probe.  Such a record is compatible with no case in
  any model; no law of this model is used.  Each report alone is feasible with the starting record
  (`guardIn_feasible`, `guardOut_feasible`).
* `range_vs_formation_impossible`: one report of each of two probes, each feasible alone (`record₀_feasible`,
  `range_7_feasible`).  Together they are impossible because of a law of the model: formation puts the passive
  reference, which the starting record fixes at `6`, inside the installed range (`lower_end_le_six`).

## The exact guard

`available_iff_solv` (by the inherited `OneWay.sev_exists_iff`, `op_det`, `op_intro`): on a formed joint present
`x`, `available x` holds exactly when the passive junction's own formation law is solvable at its kept bearer for
`newSupply x`, the temperature the initiator has after `addCold 1`.  `available_iff_range` (by the inherited
`thermal_domKey`): that is `x.2.b.lo ≤ newSupply x ≤ x.2.b.hi`.  On the cases compatible with `record₀` the newly
supplied value is `4` (`newSupply_of_record`), so the guard is the one bit read by `guardProbe 4`
(`available_iff_guardIn`).

Which reading is minimal.  On the cases compatible with `record₀` the bit is equivalent to the answer
(`available_iff_guardIn`, `not_available_iff_guardOut`), so no coarser reading of the passive range settles the
question there.  The upper range end adds nothing there (`upper_end_holds`, `available_iff_lo`).  The pair
`(lo, hi)` is finer than needed: it determines the bit (`guardIn_of_range`, `guardOut_of_range`) and the bit does
not determine it (`guard_conflates_range`, witness `xW`).

## Records across cases

* `coarse_conflates` (interface `Mixed.conflates`) and `coarse_not_determines` (interface
  `determines_iff_no_mixed`): the coarse key does not determine `available` on formed joint presents.
* Relation to Dynamics07 `feasible_conflated`: the family and the question are the same by definition
  (`joint_family_eq`, `available_eq_opFeasible`), so the two `Conflates` statements are one proposition
  (`coarse_conflates_iff_inherited`).  The inherited statement gives a mixed fiber at some unnamed key value
  (`inherited_gives_some_mixed`, classical); `record₀_mixed` names the value and the two cases.
* `guard_determines_at_record`: on formed joint presents compatible with `record₀`, the guard bit determines
  `available`.
* `refinedKey_determines`: on all formed joint presents, the coarse key together with the passive installed range
  `(lo, hi)` determines `available`.  This record is a function of the full key (`refinedKey_factors`); it restores
  the passive range only.
* `minimalKey_conflates`, `minimalKey_not_determines`: on all formed joint presents, the coarse key together with
  the one bit at the fixed value `4` does not determine `available`.  At the coarse key of `xR 5` the newly
  supplied value is `8`, and the bit about `4` reads "out" both where the operation is available (`xR 5`) and where
  it is not (`xR 10`).

## What each record warrants

`liftPending π` is the lifting rule as a pending application at a key `π`: its missing premise is
`OpFitAt thermal.conn.dyn thermal.conn.SEv π op` and its goal is that `available` is determined true on the formed
joint presents with the key of `pA₁ 1`.

* **Coarse key.**  The premise is refuted (`coarseLift_refuted`, inherited `not_opFitAt_coarse`), so the rule
  cannot fire.  The goal is also false, by the surviving blocked case and not by the refuted premise
  (`coarseLift_goal_refuted`).  `coarse_opFitAt_refuted_by_finding` re-derives the inherited refutation from the
  mixed finding through `Pending.close`.
* **Minimal record: the coarse key of `pA₁ 1` and the one guard bit.**  These statements are at this value of the
  record: availability of the operation is determined (`guardIn_determinedTrue`, `guardOut_determinedFalse`); and
  with the bit "in", every shared event of the operation from a compatible formed present ends at the coarse key
  of `pA₂ 1` with the bit still "in" (`minimal_succ`, `guard_kept`), so such an event exists
  (`minimal_replay_determinedTrue`).  As a record map on all formed joint presents it warrants neither:
  `minimalKey_not_determines`, and the operation does not replay at it (`minimal_not_opFitAt`).
* **Refined record: the coarse key and the passive installed range.**  On all formed joint presents:
  availability is determined (`refinedKey_determines`), and the operation replays with the same refined successor
  key (`refined_opFitAt`; `sev_coarse_succ`, `sev_passive_range`).  So the rule closes (`refinedLift_closes`,
  `refinedLift_closed`); `refinedKey_lift` is the instance at the inherited event and `refinedKey_stepsLift` the
  Cascade form.  This is replay of the one operation.  Segment fitting at the refined key is not proved here, so
  no replay of a history with segments is derived at it.
* **Full key.**  The premise is the inherited `thermal_opFitAt op`; `fullKey_determinedTrue`, `fullKey_lift`
  (the event witnessed at `pA₁ 1` is answered from every formed joint present with the same full key by a shared
  event of `op` with the full key of `pA₂ 1`), `fullKey_stepsLift` (inherited `thermal_stepsLift`).  Replay of
  histories at the full key is Dynamics07's `thermal_determines` and is not restated here.

## The attainable set of Dynamics07 at the coarse key

`evHist` is the one-event actual history at `pA₁ 1`: the inherited event `evA` at time `1`.  Its retained word at
the coarse key is Dynamics07's one-event word `wE` (`evHist_word`).  By the interface's `Hist.mem_attain`,
`evHist_attained`: the pair (`wE`, coarse key of `pA₂ 1`) belongs to
`attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) (pA₁ 1)`.  Dynamics07's
`wE_attained` is the same statement, obtained there from `evt_mem_attain_iff`.

Direction.  The retained word of an actual history is attainable from its start: a projection, sound in this
direction.  Read the other way it excludes histories: the attainable set of this class at `xX` is empty
(`xX_attain_empty`), so no actual history from `xX` over `[1, 1]` has a retained word in the class
(`no_one_event_history_from_xX`).  With Dynamics07's `wE_not_attained_at_xX` the two formed presents `pA₁ 1` and
`xX`, which have one coarse key, have different attainable sets (`coarse_attain_differs`).  So the coarse record
determines neither the attainable set (`coarse_attain_conflated`, `coarse_attain_not_determined`; the same
proposition as Dynamics07's `event_question_conflated`) nor availability (`coarse_not_determines`).  No equality
between the attainable set and the retained futures of actual histories is claimed at this key.

Scope.  One declared model, one operation, formed joint presents.  The hidden condition is the installed range of
the passive junction as declared in `ThermalJunction`.  Nothing says an instrument has the declared resolution.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics13.Guard

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Inquiry
  ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## Model, compressed-interface record, question -/

/-- **The model**: formed joint presents of the inherited one-way pair.  A case is a present, not a history. -/
def joint : Model (Junction × Junction) := ⟨thermal.conn.Φ⟩

/-- Admissibility, unfolded: both junctions formed and the passive reference is the initiator's temperature. -/
theorem joint_adm_iff (x : Junction × Junction) :
    joint.Adm x ↔ x.1.Formed ∧ x.2.Formed ∧ x.2.ref = x.1.T :=
  thermal_Φ_iff x

/-- The type of the coarse joint key: for each junction, hot conductance, total cold conductance, reference and
temperature.  Neither installed range is kept. -/
abbrev CKey : Type := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

/-- **The compressed-interface probe**: the coarse joint key of the present, at full resolution on that key. -/
def coarseProbe : Probe (Junction × Junction) String ℝ CKey CKey :=
  Probe.exact "joint compressed interface" (Stamp.at (1 : ℝ)) (pairKey ckey ckey)

/-- **The starting record**: the compressed interface reads the coarse joint key of the inherited present
`pA₁ 1`. -/
def record₀ : Obs (Junction × Junction) := coarseProbe.reports (pairKey ckey ckey (pA₁ 1))

/-- **The question**: the shared operation `addCold 1` has a shared event from the present `x`. -/
def available (x : Junction × Junction) : Prop := ∃ y, thermal.conn.SEv op x y

/-- The compressed-interface probe reads the coarse joint key. -/
theorem coarseProbe_value : coarseProbe.value = pairKey ckey ckey := rfl

/-- The starting record is the reading "coarse joint key = coarse joint key of `pA₁ 1`". -/
theorem record₀_eq_reading :
    record₀ = Obs.reading (pairKey ckey ckey) (pairKey ckey ckey (pA₁ 1)) := rfl

/-- The stamp is a label: the same probe with no stamp gives the same record. -/
theorem stamp_is_a_label :
    (Probe.exact "joint compressed interface" (Stamp.untimed : Stamp ℝ) (pairKey ckey ckey)).reports
      (pairKey ckey ckey (pA₁ 1)) = record₀ := rfl

/-! ## The two inherited witnesses -/

/-- The inherited present `pA₁ 1` is a formed joint present. -/
theorem pA₁_one_adm : joint.Adm (pA₁ 1) := evA.pre

/-- It is compatible with the starting record. -/
theorem pA₁_one_record : record₀ (pA₁ 1) := rfl

/-- The operation is available at it (inherited `evA`). -/
theorem pA₁_one_available : available (pA₁ 1) := ⟨pA₂ 1, evA⟩

/-- The inherited range-limited present `xX` is a formed joint present. -/
theorem xX_adm : joint.Adm xX := blocked_reformation.1

/-- It is compatible with the starting record (inherited equality of coarse keys). -/
theorem xX_record : record₀ xX := coarse_key_hidden_guard.2.2.1

/-- The operation is not available at it (inherited `blocked_reformation`). -/
theorem xX_not_available : ¬ available xX := blocked_reformation.2.2

/-! ## Starting finding: mixed -/

/-- **Mixed.**  Among formed joint presents with the coarse joint key of `pA₁ 1`, the operation is available at
`pA₁ 1` and not available at `xX`. -/
theorem record₀_mixed : Mixed joint record₀ available :=
  Mixed.intro (pA₁ 1) xX pA₁_one_adm pA₁_one_record pA₁_one_available xX_adm xX_record xX_not_available

/-- With the starting record alone the question is not determined true: `xX` survives. -/
theorem record₀_not_determinedTrue : ¬ DeterminedTrue joint record₀ available :=
  not_determinedTrue_of_counter xX xX_adm xX_record xX_not_available

/-- With the starting record alone the question is not determined false: `pA₁ 1` survives. -/
theorem record₀_not_determinedFalse : ¬ DeterminedFalse joint record₀ available :=
  not_determinedFalse_of_counter (pA₁ 1) pA₁_one_adm pA₁_one_record pA₁_one_available

/-! ## The coarse key across cases, and the relation to Dynamics07 -/

/-- **The coarse joint key conflates two formed joint presents on availability** (interface `Mixed.conflates`
applied to `record₀_mixed`). -/
theorem coarse_conflates :
    Cascade.Determination.Conflates joint.family (pairKey ckey ckey) available :=
  Mixed.conflates (ρ := pairKey ckey ckey) (b := pairKey ckey ckey (pA₁ 1)) record₀_mixed

/-- **The coarse joint key does not determine availability on formed joint presents** (interface
`determines_iff_no_mixed`: the fiber of `record₀` is mixed). -/
theorem coarse_not_determines :
    ¬ Cascade.Determination.Determines joint.family (pairKey ckey ckey) available :=
  fun h =>
    (determines_iff_no_mixed joint available (pairKey ckey ckey)).1 h (pairKey ckey ckey (pA₁ 1)) record₀_mixed

/-- The family of this model is Dynamics07's family of formed starts of the joint dynamics, by definition. -/
theorem joint_family_eq : joint.family = formedStarts thermal.conn.dyn := rfl

/-- The question is Dynamics07's feasibility of the operation, by definition. -/
theorem available_eq_opFeasible : available = opFeasible thermal.conn.SEv op := rfl

/-- **Relation to Dynamics07 `feasible_conflated`**: the two conflation statements are the same proposition. -/
theorem coarse_conflates_iff_inherited :
    Cascade.Determination.Conflates joint.family (pairKey ckey ckey) available ↔
      Cascade.Determination.Conflates (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
        (opFeasible thermal.conn.SEv op) :=
  Iff.rfl

/-- So the inherited `feasible_conflated` is a second proof of `coarse_conflates`. -/
theorem inherited_feasible_conflated :
    Cascade.Determination.Conflates joint.family (pairKey ckey ckey) available :=
  ASIInterp.Dynamics.Thermal.Record.feasible_conflated

/-- Read back through the interface (`mixed_of_conflates`, classical), the inherited conflation gives a mixed
fiber at some value of the coarse key.  It does not name the value; `record₀_mixed` does. -/
theorem inherited_gives_some_mixed :
    ∃ b, Mixed joint (Obs.reading (pairKey ckey ckey) b) available :=
  mixed_of_conflates inherited_feasible_conflated

/-! ## The exact guard on formed joint presents -/

/-- **The newly supplied value**: the temperature of the initiator after `addCold 1` at its kept reference. -/
def newSupply (x : Junction × Junction) : ℝ := (solve (x.1.b.add 1) x.1.ref).T

/-- From a formed initiator the local operation `addCold 1` has exactly one successor. -/
theorem op_iff {x₁ y₁ : Junction} (hx : x₁.Formed) :
    OpRel op x₁ y₁ ↔ y₁ = solve (x₁.b.add 1) x₁.ref := by
  constructor
  · exact op_det
  · intro e
    rw [e]
    exact op_intro one_pos hx

/-- Necessity (inherited `OneWay.sev_exists_iff`, `op_det`): if the operation is available at `x`, the passive
law is solvable at the passive junction's kept bearer for the newly supplied value. -/
theorem solv_of_available {x : Junction × Junction} (h : available x) :
    thermal.F.Solv thermal.D₂.Φ (thermal.F.bearer x.2) (newSupply x) := by
  obtain ⟨⟨y₁, y₂⟩, hs⟩ := h
  obtain ⟨hop, -, -, hsolv⟩ := (thermal.sev_exists_iff (y₁ := y₁)).1 ⟨y₂, hs⟩
  rw [op_det hop] at hsolv
  exact hsolv

/-- Sufficiency (inherited `OneWay.sev_exists_iff`, `op_intro`): on a formed joint present, that solvability
gives a shared event of the operation. -/
theorem available_of_solv {x : Junction × Junction} (hx : joint.Adm x)
    (hsolv : thermal.F.Solv thermal.D₂.Φ (thermal.F.bearer x.2) (newSupply x)) : available x := by
  obtain ⟨h1, h2, h3⟩ := (thermal_Φ_iff x).1 hx
  obtain ⟨y₂, hs⟩ :=
    (thermal.sev_exists_iff (o := op) (x := x) (y₁ := solve (x.1.b.add 1) x.1.ref)).2
      ⟨op_intro one_pos h1, h2, h3, hsolv⟩
  exact ⟨_, hs⟩

/-- **The exact guard.**  On a formed joint present the operation is available exactly when the passive
junction's own formation law is solvable at its kept bearer for the newly supplied value. -/
theorem available_iff_solv {x : Junction × Junction} (hx : joint.Adm x) :
    available x ↔ thermal.F.Solv thermal.D₂.Φ (thermal.F.bearer x.2) (newSupply x) :=
  ⟨solv_of_available, available_of_solv hx⟩

/-- Solvability of a formed junction's bearer at `r` is membership of `r` in its installed range (inherited
`thermal_domKey`). -/
theorem solv_iff_range {x₂ : Junction} (hx₂ : x₂.Formed) (r : ℝ) :
    thermal.F.Solv thermal.D₂.Φ (thermal.F.bearer x₂) r ↔ x₂.b.lo ≤ r ∧ r ≤ x₂.b.hi :=
  thermal_domKey x₂ hx₂ r

/-- **The exact guard as a range test.**  On a formed joint present the operation is available exactly when the
newly supplied value lies in the passive junction's installed range. -/
theorem available_iff_range {x : Junction × Junction} (hx : joint.Adm x) :
    available x ↔ x.2.b.lo ≤ newSupply x ∧ newSupply x ≤ x.2.b.hi :=
  (available_iff_solv hx).trans (solv_iff_range ((thermal_Φ_iff x).1 hx).2.1 (newSupply x))

/-! ## What the starting record fixes -/

/-- The starting record, with the inherited values of `pA₁ 1` written out. -/
theorem record₀_iff (x : Junction × Junction) :
    record₀ x ↔ pairKey ckey ckey x = pairKey ckey ckey (solve βi 12, solve βA 6) := by
  rw [← pA₁_one]
  exact Iff.rfl

/-- The starting record fixes the initiator's hot conductance. -/
theorem record₀_gh {x : Junction × Junction} (hr : record₀ x) : x.1.b.gh = 1 :=
  congrArg (fun k : CKey => k.1.1) ((record₀_iff x).1 hr)

/-- The starting record fixes the initiator's total cold conductance. -/
theorem record₀_G {x : Junction × Junction} (hr : record₀ x) : x.1.b.G = 1 :=
  (congrArg (fun k : CKey => k.1.2.1) ((record₀_iff x).1 hr)).trans βi_G

/-- The starting record fixes the initiator's reference. -/
theorem record₀_ref {x : Junction × Junction} (hr : record₀ x) : x.1.ref = 12 :=
  congrArg (fun k : CKey => k.1.2.2.1) ((record₀_iff x).1 hr)

/-- The starting record fixes the passive junction's reference. -/
theorem record₀_passive_ref {x : Junction × Junction} (hr : record₀ x) : x.2.ref = 6 :=
  congrArg (fun k : CKey => k.2.2.2.1) ((record₀_iff x).1 hr)

/-- The newly supplied value in terms of what the coarse key of the initiator keeps. -/
theorem newSupply_formula (x : Junction × Junction) :
    newSupply x = x.1.b.gh * x.1.ref / (x.1.b.gh + (1 + x.1.b.G)) :=
  congrArg (fun G : ℝ => x.1.b.gh * x.1.ref / (x.1.b.gh + G)) (Bearer.add_G x.1.b 1)

/-- **On every case compatible with the starting record the newly supplied value is `4`.** -/
theorem newSupply_of_record {x : Junction × Junction} (hr : record₀ x) : newSupply x = 4 := by
  rw [newSupply_formula, record₀_gh hr, record₀_G hr, record₀_ref hr]
  norm_num

/-- The exact guard on the cases compatible with the starting record: `4` lies in the passive installed range. -/
theorem available_iff_range_at_record {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) :
    available x ↔ x.2.b.lo ≤ 4 ∧ 4 ≤ x.2.b.hi := by
  have h := available_iff_range hx
  rw [newSupply_of_record hr] at h
  exact h

/-! ## The guard reading -/

/-- **The passive-range probe at full resolution**: the installed range `(lo, hi)` of the passive junction. -/
def rangeProbe : Probe (Junction × Junction) String ℝ (ℝ × ℝ) (ℝ × ℝ) :=
  Probe.exact "passive installed range" (Stamp.at (1 : ℝ)) (fun x => (x.2.b.lo, x.2.b.hi))

/-- The one-bit resolution: whether `v` lies in the closed range `r`. -/
def inRange (v : ℝ) (r : ℝ × ℝ) : Bool := decide (r.1 ≤ v ∧ v ≤ r.2)

/-- The bit is `true` exactly when `v` lies in the range. -/
theorem inRange_true_iff (v : ℝ) (r : ℝ × ℝ) : inRange v r = true ↔ r.1 ≤ v ∧ v ≤ r.2 := by
  unfold inRange
  exact decide_eq_true_iff

/-- The bit is `false` exactly when `v` does not lie in the range. -/
theorem inRange_false_iff (v : ℝ) (r : ℝ × ℝ) : inRange v r = false ↔ ¬ (r.1 ≤ v ∧ v ≤ r.2) := by
  unfold inRange
  exact decide_eq_false_iff_not

/-- **The guard probe**: the passive-range probe read at one bit, whether `v` lies in the installed range. -/
def guardProbe (v : ℝ) : Probe (Junction × Junction) String ℝ (ℝ × ℝ) Bool :=
  rangeProbe.coarsen (inRange v)

/-- **The guard reading "in"**: the value `4` lies in the passive junction's installed range. -/
def guardIn : Obs (Junction × Junction) := (guardProbe 4).reports true

/-- **The guard reading "out"**: the value `4` does not lie in the passive junction's installed range. -/
def guardOut : Obs (Junction × Junction) := (guardProbe 4).reports false

/-- The guard reading "in", unfolded. -/
theorem guardIn_iff (x : Junction × Junction) : guardIn x ↔ x.2.b.lo ≤ 4 ∧ 4 ≤ x.2.b.hi :=
  inRange_true_iff 4 (x.2.b.lo, x.2.b.hi)

/-- The guard reading "out", unfolded. -/
theorem guardOut_iff (x : Junction × Junction) : guardOut x ↔ ¬ (x.2.b.lo ≤ 4 ∧ 4 ≤ x.2.b.hi) :=
  inRange_false_iff 4 (x.2.b.lo, x.2.b.hi)

/-- **On the cases compatible with the starting record the guard reading "in" is the answer "yes".** -/
theorem available_iff_guardIn {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) :
    available x ↔ guardIn x :=
  (available_iff_range_at_record hx hr).trans (guardIn_iff x).symm

/-- **On the cases compatible with the starting record the guard reading "out" is the answer "no".** -/
theorem not_available_iff_guardOut {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) :
    ¬ available x ↔ guardOut x :=
  (not_congr (available_iff_range_at_record hx hr)).trans (guardOut_iff x).symm

/-- The guard reading of `pA₁ 1` is "in": its passive range is `[0, 100]`. -/
theorem pA₁_one_guardIn : guardIn (pA₁ 1) :=
  (guardIn_iff (pA₁ 1)).2 (by
    show (0 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 100
    norm_num)

/-- The guard reading of `xX` is "out": its passive range is `[5, 100]`. -/
theorem xX_guardOut : guardOut xX :=
  (guardOut_iff xX).2 (by
    show ¬ ((5 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 100)
    norm_num)

/-! ## Changed input: the guard reading restored -/

/-- **Determined true.**  On formed joint presents with the coarse joint key of `pA₁ 1` and guard reading "in",
the operation is available.  Surviving case: `pA₁ 1`. -/
theorem guardIn_determinedTrue : DeterminedTrue joint (record₀.and guardIn) available :=
  DeterminedTrue.intro (pA₁ 1) pA₁_one_adm ⟨pA₁_one_record, pA₁_one_guardIn⟩
    fun _ hc ho => (available_iff_guardIn hc ho.1).2 ho.2

/-- **Determined false.**  On formed joint presents with the coarse joint key of `pA₁ 1` and guard reading
"out", the operation is not available.  Surviving case: `xX`. -/
theorem guardOut_determinedFalse : DeterminedFalse joint (record₀.and guardOut) available :=
  DeterminedFalse.intro xX xX_adm ⟨xX_record, xX_guardOut⟩
    fun _ hc ho => (not_available_iff_guardOut hc ho.1).2 ho.2

/-- **The model is not vacant**: `pA₁ 1` is a formed joint present. -/
theorem joint_feasible : Feasible joint Obs.none := Feasible.intro (pA₁ 1) pA₁_one_adm trivial

/-- The same in the interface's terms. -/
theorem joint_not_vacant : ¬ joint.Vacant := fun h => h (pA₁ 1) pA₁_one_adm

/-- **The starting record is feasible.** -/
theorem record₀_feasible : Feasible joint record₀ := record₀_mixed.feasible

/-- The starting record with the guard reading "in" is feasible. -/
theorem guardIn_feasible : Feasible joint (record₀.and guardIn) := guardIn_determinedTrue.feasible

/-- The starting record with the guard reading "out" is feasible. -/
theorem guardOut_feasible : Feasible joint (record₀.and guardOut) := guardOut_determinedFalse.feasible

/-- **Impossible, by conflicting reports.**  The two guard readings are two different reports of one probe; they
are compatible with no case, in any model.  The model is not vacant (`joint_feasible`) and each reading alone is
feasible with the starting record (`guardIn_feasible`, `guardOut_feasible`). -/
theorem guard_conflict_impossible : Impossible joint (guardIn.and guardOut) :=
  impossible_of_conflicting_reports joint (guardProbe 4) (by decide)

/-- The four findings with their tags. -/
theorem tagged_findings :
    Finding joint record₀ available Verdict.mixed ∧
      Finding joint (record₀.and guardIn) available Verdict.yes ∧
      Finding joint (record₀.and guardOut) available Verdict.no ∧
      Finding joint (guardIn.and guardOut) available Verdict.impossible :=
  ⟨Finding.mixed record₀_mixed, Finding.yes guardIn_determinedTrue, Finding.no guardOut_determinedFalse,
    Finding.impossible guard_conflict_impossible⟩

/-! ## Which resolution is needed -/

/-- On the cases compatible with the starting record the upper range end is not in question: the passive
reference `6` already lies in the range. -/
theorem upper_end_holds {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) : 4 ≤ x.2.b.hi := by
  have h6 : x.2.ref ≤ x.2.b.hi := ((thermal_Φ_iff x).1 hx).2.1.range.2
  rw [record₀_passive_ref hr] at h6
  linarith

/-- So there the guard is the lower range end alone. -/
theorem available_iff_lo {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) :
    available x ↔ x.2.b.lo ≤ 4 :=
  (available_iff_range_at_record hx hr).trans ⟨fun h => h.1, fun h => ⟨h, upper_end_holds hx hr⟩⟩

/-- The guard probe is the range probe at a coarser resolution (interface `Probe.reports_coarsen`). -/
theorem guard_of_range (r : ℝ × ℝ) (x : Junction × Junction) (h : rangeProbe.reports r x) :
    (guardProbe 4).reports (inRange 4 r) x :=
  rangeProbe.reports_coarsen (inRange 4) r x h

/-- A range reading that contains `4` gives the guard reading "in". -/
theorem guardIn_of_range {r : ℝ × ℝ} (h4 : r.1 ≤ 4 ∧ 4 ≤ r.2) {x : Junction × Junction}
    (h : rangeProbe.reports r x) : guardIn x :=
  Eq.trans (guard_of_range r x h) ((inRange_true_iff 4 r).2 h4)

/-- A range reading that does not contain `4` gives the guard reading "out". -/
theorem guardOut_of_range {r : ℝ × ℝ} (h4 : ¬ (r.1 ≤ 4 ∧ 4 ≤ r.2)) {x : Junction × Junction}
    (h : rangeProbe.reports r x) : guardOut x :=
  Eq.trans (guard_of_range r x h) ((inRange_false_iff 4 r).2 h4)

/-- The range reading of `pA₁ 1` is `(0, 100)`. -/
theorem pA₁_one_range : rangeProbe.reports (0, 100) (pA₁ 1) := rfl

/-- The range reading of `xX` is `(5, 100)`. -/
theorem xX_range : rangeProbe.reports (5, 100) xX := rfl

/-- **The finer reading keeps the finding** (interface `DeterminedTrue.refine`): with the range reading
`(0, 100)` in place of the guard bit, the operation is available. -/
theorem range_determinedTrue :
    DeterminedTrue joint (record₀.and (rangeProbe.reports (0, 100))) available :=
  DeterminedTrue.refine (M := joint) (o := record₀.and guardIn)
    (fun _ hc ho => ⟨hc, ho.1, guardIn_of_range (r := (0, 100)) (by norm_num) ho.2⟩)
    (pA₁ 1) pA₁_one_adm ⟨pA₁_one_record, pA₁_one_range⟩ guardIn_determinedTrue

/-- With the range reading `(5, 100)` the operation is not available (interface `DeterminedFalse.refine`). -/
theorem range_determinedFalse :
    DeterminedFalse joint (record₀.and (rangeProbe.reports (5, 100))) available :=
  DeterminedFalse.refine (M := joint) (o := record₀.and guardOut)
    (fun _ hc ho => ⟨hc, ho.1, guardOut_of_range (r := (5, 100)) (by norm_num) ho.2⟩)
    xX xX_adm ⟨xX_record, xX_range⟩ guardOut_determinedFalse

/-- A passive junction with cold split `(1, 3)` and allowed reference range `[1, 100]`. -/
def βW : Bearer := ⟨1, [1, 3], 1, 100⟩

/-- A third formed joint present: the initiator of `pA₁ 1`, the passive junction on `βW`. -/
def xW : Junction × Junction := (solve βi 12, solve βW 6)

/-- The bearer `βW` is installed data: positive conductances. -/
theorem βW_inst : βW.Inst := inst_two one_pos one_pos (by norm_num)

/-- `xW` is a formed joint present. -/
theorem xW_adm : joint.Adm xW :=
  pair_formed βi_inst βW_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (1 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num) event_values.1.symm

/-- `xW` is compatible with the starting record. -/
theorem xW_record : record₀ xW := (record₀_iff xW).2 rfl

/-- The guard reading of `xW` is "in": its passive range is `[1, 100]`. -/
theorem xW_guardIn : guardIn xW :=
  (guardIn_iff xW).2 (by
    show (1 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 100
    norm_num)

/-- The range readings of `pA₁ 1` and `xW` differ. -/
theorem range_differs : rangeProbe.value (pA₁ 1) ≠ rangeProbe.value xW := by
  intro h
  have h0 : (0 : ℝ) = 1 := congrArg Prod.fst h
  norm_num at h0

/-! ## A family of formed presents at another coarse key -/

/-- A passive bearer with cold split `(1, 3)` and allowed reference range `[lo, 100]`. -/
def βR (lo : ℝ) : Bearer := ⟨1, [1, 3], lo, 100⟩

/-- The initiator on `βi` at reference `24` (temperature `12`), the passive junction on `βR lo` at reference
`12`. -/
def xR (lo : ℝ) : Junction × Junction := (solve βi 24, solve (βR lo) 12)

/-- The bearer `βR lo` is installed data: positive conductances. -/
theorem βR_inst (lo : ℝ) : (βR lo).Inst := inst_two one_pos one_pos (by norm_num)

/-- `xR lo` is a formed joint present when the passive reference `12` is not below `lo`. -/
theorem xR_adm {lo : ℝ} (h : lo ≤ 12) : joint.Adm (xR lo) :=
  pair_formed βi_inst (βR_inst lo) (by show (0 : ℝ) ≤ 24; norm_num) (by show (24 : ℝ) ≤ 100; norm_num)
    h (by show (12 : ℝ) ≤ 100; norm_num) (by rw [Ti]; norm_num)

/-- The members of the family have one coarse joint key. -/
theorem xR_coarse (lo lo' : ℝ) : pairKey ckey ckey (xR lo') = pairKey ckey ckey (xR lo) := rfl

/-- The range reading of `xR lo` is `(lo, 100)`. -/
theorem xR_range (lo : ℝ) : rangeProbe.reports (lo, 100) (xR lo) := rfl

/-- At every member of the family the newly supplied value is `8`. -/
theorem xR_newSupply (lo : ℝ) : newSupply (xR lo) = 8 := by
  rw [newSupply_formula]
  show (1 : ℝ) * 24 / (1 + (1 + βi.G)) = 8
  rw [βi_G]
  norm_num

/-- The exact guard on the family: the operation is available exactly when `lo ≤ 8`. -/
theorem xR_available_iff {lo : ℝ} (h : lo ≤ 12) : available (xR lo) ↔ lo ≤ 8 := by
  have e := available_iff_range (xR_adm h)
  rw [xR_newSupply] at e
  exact e.trans ⟨fun h8 => h8.1, fun h8 => ⟨h8, by show (8 : ℝ) ≤ 100; norm_num⟩⟩

/-- The guard reading about the value `4` is "out" on the members with `4 < lo`. -/
theorem xR_guardOut {lo : ℝ} (h : 4 < lo) : guardOut (xR lo) :=
  (guardOut_iff (xR lo)).2 fun h4 => absurd h4.1 (not_le.2 h)

/-- The operation is available at `xR 5`. -/
theorem xR_five_available : available (xR 5) := (xR_available_iff (by norm_num)).2 (by norm_num)

/-- The operation is not available at `xR 10`. -/
theorem xR_ten_not_available : ¬ available (xR 10) :=
  fun h => absurd ((xR_available_iff (by norm_num)).1 h) (by norm_num)

/-! ## An impossible record that comes from a law of the model -/

/-- On the cases compatible with the starting record, formation puts the passive lower range end at or below the
passive reference `6`. -/
theorem lower_end_le_six {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) : x.2.b.lo ≤ 6 := by
  have h6 : x.2.b.lo ≤ x.2.ref := ((thermal_Φ_iff x).1 hx).2.1.range.1
  rw [record₀_passive_ref hr] at h6
  exact h6

/-- The range reading `(7, 100)` alone is feasible: `xR 7` is a formed joint present with that range. -/
theorem range_7_feasible : Feasible joint (rangeProbe.reports (7, 100)) :=
  Feasible.intro (xR 7) (xR_adm (by norm_num)) (xR_range 7)

/-- **Impossible, by the formation law.**  The starting record together with the passive range reading
`(7, 100)` is compatible with no formed joint present: the starting record fixes the passive reference at `6`, and
formation puts the reference inside the installed range.  Unlike `guard_conflict_impossible` this is not two
reports of one probe: each of the two reports is feasible alone (`record₀_feasible`, `range_7_feasible`), and the
conflict is with a law of a model that is not vacant (`joint_feasible`). -/
theorem range_vs_formation_impossible :
    Impossible joint (record₀.and (rangeProbe.reports (7, 100))) :=
  Impossible.intro fun x hx ho => by
    have h6 := lower_end_le_six hx ho.1
    have hlo : x.2.b.lo = 7 := congrArg Prod.fst ho.2
    rw [hlo] at h6
    norm_num at h6

/-! ## Family-level determination -/

/-- The model of formed joint presents compatible with the starting record. -/
def atRecord : Model (Junction × Junction) := joint.restrict record₀

/-- On that model the guard reading "in" determines the question true. -/
theorem atRecord_guardIn : DeterminedTrue atRecord guardIn available :=
  DeterminedTrue.refine (M := joint) (o := record₀.and guardIn) (fun _ hc ho => ⟨hc.1, hc.2, ho⟩)
    (pA₁ 1) ⟨pA₁_one_adm, pA₁_one_record⟩ pA₁_one_guardIn guardIn_determinedTrue

/-- On that model the guard reading "out" determines the question false. -/
theorem atRecord_guardOut : DeterminedFalse atRecord guardOut available :=
  DeterminedFalse.refine (M := joint) (o := record₀.and guardOut) (fun _ hc ho => ⟨hc.1, hc.2, ho⟩)
    xX ⟨xX_adm, xX_record⟩ xX_guardOut guardOut_determinedFalse

/-- **On formed joint presents compatible with the starting record, the guard bit determines availability**
(interface `determines_iff_findings`: each of its two values gives a determined finding). -/
theorem guard_determines_at_record :
    Cascade.Determination.Determines atRecord.family (guardProbe 4).value available :=
  (determines_iff_findings atRecord available (guardProbe 4).value).2 fun b => by
    cases b
    · exact Or.inr (Or.inr atRecord_guardOut)
    · exact Or.inr (Or.inl atRecord_guardIn)

/-- **The range pair is finer than the question needs.**  On the same model the guard bit does not determine the
installed range: `pA₁ 1` and `xW` have the same bit and different ranges. -/
theorem guard_conflates_range :
    Cascade.Determination.Conflates atRecord.family (guardProbe 4).value rangeProbe.value :=
  ⟨⟨pA₁ 1, pA₁_one_adm, pA₁_one_record⟩, ⟨xW, xW_adm, xW_record⟩, range_differs,
    Eq.trans pA₁_one_guardIn (Eq.symm xW_guardIn)⟩

/-- **The refined record map**: the coarse joint key together with the passive junction's installed range. -/
def refinedKey (x : Junction × Junction) : CKey × (ℝ × ℝ) := (pairKey ckey ckey x, (x.2.b.lo, x.2.b.hi))

/-- The refined record is a function of the full joint key: it drops the initiator's range and keeps the passive
one (inherited `dropRange`). -/
theorem refinedKey_factors :
    refinedKey = fun x =>
      (ASIInterp.Dynamics.Thermal.Record.dropRange (thermal.conn.key x),
        ((thermal.conn.key x).2.lo, (thermal.conn.key x).2.hi)) := rfl

/-- The refined record as two probe reports: the compressed interface and the passive installed range. -/
theorem refined_reading_iff (k : CKey) (r : ℝ × ℝ) (x : Junction × Junction) :
    ((coarseProbe.reports k).and (rangeProbe.reports r)) x ↔ Obs.reading refinedKey (k, r) x :=
  ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Equal refined records have equal coarse keys of the initiator. -/
theorem refinedKey_init {x x' : Junction × Junction} (h : refinedKey x = refinedKey x') :
    ckey x.1 = ckey x'.1 :=
  congrArg (fun k : CKey × (ℝ × ℝ) => k.1.1) h

/-- Equal refined records have equal passive lower range ends. -/
theorem refinedKey_lo {x x' : Junction × Junction} (h : refinedKey x = refinedKey x') :
    x.2.b.lo = x'.2.b.lo :=
  congrArg (fun k : CKey × (ℝ × ℝ) => k.2.1) h

/-- Equal refined records have equal passive upper range ends. -/
theorem refinedKey_hi {x x' : Junction × Junction} (h : refinedKey x = refinedKey x') :
    x.2.b.hi = x'.2.b.hi :=
  congrArg (fun k : CKey × (ℝ × ℝ) => k.2.2) h

/-- The newly supplied value is fixed by the coarse key of the initiator. -/
theorem newSupply_of_ckey {x x' : Junction × Junction} (h : ckey x.1 = ckey x'.1) :
    newSupply x = newSupply x' := by
  have e1 : x.1.b.gh = x'.1.b.gh := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.1) h
  have e2 : x.1.b.G = x'.1.b.G := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.1) h
  have e3 : x.1.ref = x'.1.ref := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.2.1) h
  rw [newSupply_formula x, newSupply_formula x', e1, e2, e3]

/-- Availability passes between formed joint presents with the same refined record (by the exact guard). -/
theorem available_of_same_refinedKey {x x' : Junction × Junction} (hx : joint.Adm x) (hx' : joint.Adm x')
    (h : refinedKey x = refinedKey x') (ha : available x) : available x' := by
  have hr := (available_iff_range hx).1 ha
  rw [newSupply_of_ckey (refinedKey_init h), refinedKey_lo h, refinedKey_hi h] at hr
  exact (available_iff_range hx').2 hr

/-- No value of the refined record has a mixed fiber. -/
theorem refinedKey_no_mixed (b : CKey × (ℝ × ℝ)) : ¬ Mixed joint (Obs.reading refinedKey b) available := by
  rintro ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩
  exact p₂ (available_of_same_refinedKey h₁.1 h₂.1 (Eq.trans h₁.2 (Eq.symm h₂.2)) p₁)

/-- **On all formed joint presents, the coarse joint key together with the passive installed range determines
availability** (interface `determines_iff_no_mixed`). -/
theorem refinedKey_determines :
    Cascade.Determination.Determines joint.family refinedKey available :=
  (determines_iff_no_mixed joint available refinedKey).2 refinedKey_no_mixed

/-- The finding at the refined record of `pA₁ 1`, from the exact guard. -/
theorem refined_determinedTrue :
    DeterminedTrue joint (Obs.reading refinedKey (refinedKey (pA₁ 1))) available :=
  DeterminedTrue.intro (pA₁ 1) pA₁_one_adm rfl
    fun _ hc ho => available_of_same_refinedKey pA₁_one_adm hc (Eq.symm ho) pA₁_one_available

/-! ## The fixed guard bit away from the starting record -/

/-- **Mixed at another coarse key.**  Among formed joint presents with the coarse joint key of `xR 5` and guard
reading "out", the operation is available at `xR 5` and not available at `xR 10`.  There the newly supplied
value is `8`, and the bit about `4` does not read the guard. -/
theorem guardOut_elsewhere_mixed :
    Mixed joint ((coarseProbe.reports (pairKey ckey ckey (xR 5))).and guardOut) available :=
  Mixed.intro (xR 5) (xR 10) (xR_adm (by norm_num)) ⟨rfl, xR_guardOut (by norm_num)⟩ xR_five_available
    (xR_adm (by norm_num)) ⟨xR_coarse 5 10, xR_guardOut (by norm_num)⟩ xR_ten_not_available

/-- **The minimal record map**: the coarse joint key together with the one guard bit at the fixed value `4`. -/
def minimalKey (x : Junction × Junction) : CKey × Bool := (pairKey ckey ckey x, (guardProbe 4).value x)

/-- `xR 5` and `xR 10` have one value of the minimal record map. -/
theorem minimalKey_xR : minimalKey (xR 10) = minimalKey (xR 5) :=
  Prod.ext (xR_coarse 5 10) (Eq.trans (xR_guardOut (by norm_num)) (Eq.symm (xR_guardOut (by norm_num))))

/-- **The minimal record map conflates two formed joint presents on availability** (interface
`Mixed.conflates_of_record` applied to `guardOut_elsewhere_mixed`). -/
theorem minimalKey_conflates : Cascade.Determination.Conflates joint.family minimalKey available :=
  guardOut_elsewhere_mixed.conflates_of_record minimalKey
    fun _ _ _ ho _ ho' => Prod.ext (Eq.trans ho.1 (Eq.symm ho'.1)) (Eq.trans ho.2 (Eq.symm ho'.2))

/-- **On all formed joint presents the minimal record map does not determine availability.**  Compare
`guard_determines_at_record`, which is on the cases compatible with the starting record. -/
theorem minimalKey_not_determines :
    ¬ Cascade.Determination.Determines joint.family minimalKey available :=
  Cascade.Determination.not_determines_of_conflates minimalKey_conflates

/-! ## Lifting: what each record warrants -/

/-- One application of replay: if the operation replays at the key `π`, a shared event witnessed at `x` gives
availability at every formed joint present with the key of `x`. -/
theorem available_of_opFitAt {B : Type} {π : Junction × Junction → B}
    (hfit : OpFitAt thermal.conn.dyn thermal.conn.SEv π op) {x y x' : Junction × Junction}
    (h : thermal.conn.SEv op x y) (hx' : joint.Adm x') (hπ : π x' = π x) : available x' := by
  obtain ⟨y', hy', -⟩ := hfit x y x' h hx' hπ
  exact ⟨y', hy'⟩

/-- **The lifting rule as a finding.**  If the operation replays at the key `π`, then on the formed joint presents
with the key of a present `x` at which a shared event is witnessed, the operation is available. -/
theorem determinedTrue_of_opFitAt {B : Type} (π : Junction × Junction → B)
    (hfit : OpFitAt thermal.conn.dyn thermal.conn.SEv π op) {x y : Junction × Junction}
    (h : thermal.conn.SEv op x y) : DeterminedTrue joint (Obs.reading π (π x)) available :=
  DeterminedTrue.intro x h.pre rfl fun _ hx' hπ => available_of_opFitAt hfit h hx' hπ

/-- **The lifting rule as a pending application** at the key `π`, for the inherited witnessed event `evA`.  The
missing premise is replay of the operation at `π`. -/
def liftPending {B : Type} (π : Junction × Junction → B) :
    Pending (DeterminedTrue joint (Obs.reading π (π (pA₁ 1))) available) :=
  ⟨OpFitAt thermal.conn.dyn thermal.conn.SEv π op, fun hfit => determinedTrue_of_opFitAt π hfit evA⟩

/-- **At the coarse record the lifting rule is pending.** -/
def coarseLift : Pending (DeterminedTrue joint record₀ available) := liftPending (pairKey ckey ckey)

/-- Its missing premise is replay of the operation at the coarse joint key. -/
theorem coarseLift_missing :
    coarseLift.Missing = OpFitAt thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) op := rfl

/-- **That premise is false** (inherited `not_opFitAt_coarse`), so the rule cannot fire at the coarse record. -/
theorem coarseLift_refuted : ¬ coarseLift.Missing :=
  ASIInterp.Dynamics.Thermal.Record.not_opFitAt_coarse

/-- Its goal is false as well.  This comes from the surviving blocked case `xX`, not from the refuted premise. -/
theorem coarseLift_goal_refuted : ¬ DeterminedTrue joint record₀ available := record₀_not_determinedTrue

/-- The inherited refutation, re-derived from the finding: if the premise held, the pending rule would close
(`Pending.close`) against the surviving blocked case. -/
theorem coarse_opFitAt_refuted_by_finding :
    ¬ OpFitAt thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) op :=
  fun hfit => record₀_not_determinedTrue (coarseLift.close hfit)

/-- **The full-key probe**: the full joint key (summary, installed range, reference and temperature of both). -/
def fullProbe : Probe (Junction × Junction) String ℝ (JKey × JKey) (JKey × JKey) :=
  Probe.exact "joint full key" (Stamp.at (1 : ℝ)) thermal.conn.key

/-- **At the full key the same rule closes**, its premise supplied by the inherited `thermal_opFitAt`. -/
theorem fullKey_determinedTrue :
    DeterminedTrue joint (fullProbe.reports (thermal.conn.key (pA₁ 1))) available :=
  (liftPending thermal.conn.key).close (thermal_opFitAt op)

/-- **The lifting result the full key warrants** (inherited `thermal_opFitAt`, applied to `evA`): from every
formed joint present with the full key of `pA₁ 1` there is a shared event of the operation to a present with the
full key of `pA₂ 1`. -/
theorem fullKey_lift {x' : Junction × Junction} (hx' : joint.Adm x')
    (hk : thermal.conn.key x' = thermal.conn.key (pA₁ 1)) :
    ∃ y', thermal.conn.SEv op x' y' ∧ thermal.conn.key y' = thermal.conn.key (pA₂ 1) :=
  thermal_opFitAt op (pA₁ 1) (pA₂ 1) x' evA hx' hk

/-- The same at Cascade's interface (inherited `thermal_stepsLift`, restated). -/
theorem fullKey_stepsLift :
    Cascade.Coarsening.StepsLift
      (fun x : {x : Junction × Junction // thermal.conn.dyn.Φ x} => thermal.conn.key x.1)
      (fun x y : {x : Junction × Junction // thermal.conn.dyn.Φ x} => thermal.conn.SEv op x.1 y.1) :=
  thermal_stepsLift

/-! ### Replay of the operation at the refined record -/

/-- The coarse key of the initiator after `addCold 1`, in terms of what its coarse key before keeps. -/
theorem ckey_after (z : Junction) :
    ckey (solve (z.b.add 1) z.ref) =
      (z.b.gh, 1 + z.b.G, z.ref, z.b.gh * z.ref / (z.b.gh + (1 + z.b.G))) := by
  show (z.b.gh, (z.b.add 1).G, z.ref, z.b.gh * z.ref / (z.b.gh + (z.b.add 1).G)) = _
  rw [Bearer.add_G]

/-- Initiators with one coarse key have one coarse key after `addCold 1`. -/
theorem ckey_after_congr {z z' : Junction} (h : ckey z' = ckey z) :
    ckey (solve (z'.b.add 1) z'.ref) = ckey (solve (z.b.add 1) z.ref) := by
  have g1 : z'.b.gh = z.b.gh := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.1) h
  have g2 : z'.b.G = z.b.G := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.1) h
  have g3 : z'.ref = z.ref := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.2.1) h
  rw [ckey_after, ckey_after, g1, g2, g3]

/-- Across two shared events of the operation from starts whose initiators have one coarse key, the initiators
after have one coarse key (inherited `op_det`). -/
theorem sev_init_ckey {x y x' y' : Junction × Junction} (h : thermal.conn.SEv op x y)
    (h' : thermal.conn.SEv op x' y') (hk : ckey x'.1 = ckey x.1) : ckey y'.1 = ckey y.1 := by
  have e : y.1 = solve (x.1.b.add 1) x.1.ref := op_det h.left
  have e' : y'.1 = solve (x'.1.b.add 1) x'.1.ref := op_det h'.left
  rw [e, e']
  exact ckey_after_congr hk

/-- After a shared event of the operation the passive junction is the completion of its kept bearer at the
initiator's new temperature (inherited `OneWay.sev_iff`, `Junction.Formed.eq_solve`). -/
theorem sev_passive_eq {x y : Junction × Junction} (h : thermal.conn.SEv op x y) :
    y.2 = solve x.2.b y.1.T := by
  obtain ⟨-, ⟨-, f2, hb⟩, -, hcy⟩ := (thermal.sev_iff op x y).1 h
  have f2' : y.2.Formed := f2
  have hb' : y.2.b = x.2.b := hb
  have hr' : y.2.ref = y.1.T := hcy
  have e := f2'.eq_solve
  rw [hb', hr'] at e
  exact e

/-- The coarse key of a completion depends on the bearer through its hot and total cold conductance only. -/
theorem ckey_solve_congr {β β' : Bearer} (hg : β'.gh = β.gh) (hG : β'.G = β.G) (r : ℝ) :
    ckey (solve β' r) = ckey (solve β r) := by
  show (β'.gh, β'.G, r, β'.gh * r / (β'.gh + β'.G)) = (β.gh, β.G, r, β.gh * r / (β.gh + β.G))
  rw [hg, hG]

/-- Across two shared events of the operation from starts with one coarse joint key, the passive junctions after
have one coarse key. -/
theorem sev_passive_ckey {x y x' y' : Junction × Junction} (h : thermal.conn.SEv op x y)
    (h' : thermal.conn.SEv op x' y') (hk1 : ckey x'.1 = ckey x.1) (hk2 : ckey x'.2 = ckey x.2) :
    ckey y'.2 = ckey y.2 := by
  have t1 : y'.1.T = y.1.T := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.2.2) (sev_init_ckey h h' hk1)
  rw [sev_passive_eq h', sev_passive_eq h, t1]
  exact ckey_solve_congr (congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.1) hk2)
    (congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.1) hk2) y.1.T

/-- **The coarse successor key is fixed by the coarse key of the start.**  Two shared events of the operation
from formed joint presents with one coarse joint key end at one coarse joint key. -/
theorem sev_coarse_succ {x y x' y' : Junction × Junction} (h : thermal.conn.SEv op x y)
    (h' : thermal.conn.SEv op x' y') (hk : pairKey ckey ckey x' = pairKey ckey ckey x) :
    pairKey ckey ckey y' = pairKey ckey ckey y :=
  Prod.ext (sev_init_ckey h h' (congrArg Prod.fst hk))
    (sev_passive_ckey h h' (congrArg Prod.fst hk) (congrArg Prod.snd hk))

/-- **The passive installed range is kept across a shared event** (inherited `OneWay.sev_bearer`). -/
theorem sev_passive_range {x y : Junction × Junction} (h : thermal.conn.SEv op x y) :
    (y.2.b.lo, y.2.b.hi) = (x.2.b.lo, x.2.b.hi) := by
  have hb : y.2.b = x.2.b := thermal.sev_bearer h
  rw [hb]

/-- The refined successor key is fixed by the refined key of the start. -/
theorem sev_refined_succ {x y x' y' : Junction × Junction} (h : thermal.conn.SEv op x y)
    (h' : thermal.conn.SEv op x' y') (hk : refinedKey x' = refinedKey x) : refinedKey y' = refinedKey y :=
  Prod.ext (sev_coarse_succ h h' (congrArg Prod.fst hk))
    (Eq.trans (sev_passive_range h') (Eq.trans (congrArg Prod.snd hk) (Eq.symm (sev_passive_range h))))

/-- **The operation replays at the refined record.**  A shared event of `addCold 1` witnessed at `x` is answered,
from every formed joint present with the refined key of `x`, by a shared event of `addCold 1` with the same refined
successor key.  Existence is the exact guard (`available_of_same_refinedKey`); the successor key is
`sev_refined_succ`. -/
theorem refined_opFitAt : OpFitAt thermal.conn.dyn thermal.conn.SEv refinedKey op := by
  intro x y x' h hx' hπ
  obtain ⟨y', hy'⟩ := available_of_same_refinedKey h.pre hx' (Eq.symm hπ) ⟨y, h⟩
  exact ⟨y', hy', sev_refined_succ h hy' hπ⟩

/-- **The lifting rule at the refined record.**  Its missing premise is replay of the operation at `refinedKey`;
that premise holds (`refinedLift_closes`). -/
def refinedLift : Pending (DeterminedTrue joint (Obs.reading refinedKey (refinedKey (pA₁ 1))) available) :=
  liftPending refinedKey

/-- Its missing premise is replay of the operation at the refined record map. -/
theorem refinedLift_missing :
    refinedLift.Missing = OpFitAt thermal.conn.dyn thermal.conn.SEv refinedKey op := rfl

/-- **The premise holds.** -/
theorem refinedLift_closes : refinedLift.Missing := refined_opFitAt

/-- The finding obtained by closing the rule.  It is the statement of `refined_determinedTrue`, reached there from
the exact guard alone. -/
theorem refinedLift_closed :
    DeterminedTrue joint (Obs.reading refinedKey (refinedKey (pA₁ 1))) available :=
  refinedLift.close refinedLift_closes

/-- **The lifting result the refined record warrants**, at the inherited event `evA`: from every formed joint
present with the refined key of `pA₁ 1` there is a shared event of the operation to a present with the refined key
of `pA₂ 1`. -/
theorem refinedKey_lift {x' : Junction × Junction} (hx' : joint.Adm x')
    (hk : refinedKey x' = refinedKey (pA₁ 1)) :
    ∃ y', thermal.conn.SEv op x' y' ∧ refinedKey y' = refinedKey (pA₂ 1) :=
  refined_opFitAt (pA₁ 1) (pA₂ 1) x' evA hx' hk

/-- The same at Cascade's interface (inherited `opFitAt_iff_stepsLift`). -/
theorem refinedKey_stepsLift :
    Cascade.Coarsening.StepsLift
      (fun x : {x : Junction × Junction // thermal.conn.dyn.Φ x} => refinedKey x.1)
      (fun x y : {x : Junction × Junction // thermal.conn.dyn.Φ x} => thermal.conn.SEv op x.1 y.1) :=
  (opFitAt_iff_stepsLift thermal.conn.dyn thermal.conn.SEv refinedKey op (thermal.conn.sev_formed op)).1
    refined_opFitAt

/-! ### What the minimal record warrants -/

/-- The compressed interface reads the coarse joint key of the inherited present `pA₂ 1`. -/
def record₁ : Obs (Junction × Junction) := coarseProbe.reports (pairKey ckey ckey (pA₂ 1))

/-- Every shared event of the operation from a case compatible with the starting record ends at the coarse joint
key of `pA₂ 1`. -/
theorem minimal_succ {x y : Junction × Junction} (hr : record₀ x) (h : thermal.conn.SEv op x y) : record₁ y :=
  sev_coarse_succ evA h hr

/-- The guard bit is kept across a shared event of the operation. -/
theorem guard_kept {x y : Junction × Junction} (h : thermal.conn.SEv op x y) :
    (guardProbe 4).value y = (guardProbe 4).value x :=
  congrArg (inRange 4) (sev_passive_range h)

/-- **A second question**: some shared event of the operation from `x` ends at the coarse joint key of `pA₂ 1`
with guard reading "in". -/
def replays (x : Junction × Junction) : Prop := ∃ y, thermal.conn.SEv op x y ∧ record₁ y ∧ guardIn y

/-- On a formed joint present compatible with the starting record and the guard reading "in", such an event
exists. -/
theorem replays_of_minimal {x : Junction × Junction} (hx : joint.Adm x) (hr : record₀ x) (hg : guardIn x) :
    replays x := by
  obtain ⟨y, hy⟩ := (available_iff_guardIn hx hr).2 hg
  exact ⟨y, hy, minimal_succ hr hy, Eq.trans (guard_kept hy) hg⟩

/-- **What the minimal record warrants beyond availability.**  On formed joint presents with the coarse joint key
of `pA₁ 1` and guard reading "in", the inherited event is replayed: a shared event of the operation to the coarse
joint key of `pA₂ 1`, guard reading still "in".  Surviving case: `pA₁ 1`.  This is a statement at this one value
of the record. -/
theorem minimal_replay_determinedTrue : DeterminedTrue joint (record₀.and guardIn) replays :=
  DeterminedTrue.intro (pA₁ 1) pA₁_one_adm ⟨pA₁_one_record, pA₁_one_guardIn⟩
    fun _ hc ho => replays_of_minimal hc ho.1 ho.2

/-- **The operation does not replay at the minimal record map** on all formed joint presents: the shared event
from `xR 5` has no answer from `xR 10`, which has the same coarse key and the same bit. -/
theorem minimal_not_opFitAt : ¬ OpFitAt thermal.conn.dyn thermal.conn.SEv minimalKey op := by
  intro hfit
  obtain ⟨y, hy⟩ := xR_five_available
  exact xR_ten_not_available (available_of_opFitAt hfit hy (xR_adm (by norm_num)) minimalKey_xR)

/-! ## The attainable set of Dynamics07 at the coarse key -/

/-- **The one-event actual history at `pA₁ 1`**: the inherited shared event `evA` at time `1`, and nothing
else. -/
def evHist : Hist thermal.conn.dyn thermal.conn.SEv 1 1 (pA₁ 1) (pA₂ 1) :=
  Hist.evt op evA (Hist.done 1 (pA₂ 1) evA.post)

/-- Its timed operations: `addCold 1` at time `1`. -/
theorem evHist_ops : evHist.ops = [(1, op)] := rfl

/-- **Its retained word at the coarse key is Dynamics07's one-event word `wE`.** -/
theorem evHist_word : evHist.word (pairKey ckey ckey) = ASIInterp.Dynamics.Thermal.Record.wE := rfl

/-- **Projection, sound** (interface `Hist.mem_attain`): the retained word and end key of the actual history
`evHist` are an attainable pair from its start `pA₁ 1`, at the coarse key, in the class of one-event words of the
operation at time `1`.  Dynamics07's `wE_attained` is the same statement. -/
theorem evHist_attained :
    (ASIInterp.Dynamics.Thermal.Record.wE, pairKey ckey ckey (pA₂ 1)) ∈
      attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) (pA₁ 1) :=
  evHist.mem_attain (pairKey ckey ckey) (evtClass 1 op) ⟨_, _, rfl⟩

/-- At `xX` the attainable set of that class is empty (Dynamics07 `attain_evtClass_eq`; no shared event of the
operation starts at `xX`). -/
theorem xX_attain_empty (m : List (OpPiece ℝ CKey JOp) × CKey) :
    m ∉ attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) xX := by
  intro hm
  rw [attain_evtClass_eq (D := thermal.conn.dyn) (Ev := thermal.conn.SEv) (π := pairKey ckey ckey) (o := op)
    (fun x y h => (thermal.conn.sev_formed op x y h).2) 1 xX] at hm
  obtain ⟨l, ⟨y, hy, -⟩, -⟩ := hm
  exact xX_not_available ⟨y, hy⟩

/-- **The same projection read the other way**: since nothing in the class is attainable from `xX`, no actual
history from `xX` over `[1, 1]` has a retained word in the class. -/
theorem no_one_event_history_from_xX {y : Junction × Junction}
    (h : Hist thermal.conn.dyn thermal.conn.SEv 1 1 xX y) :
    ¬ evtClass 1 op (h.word (pairKey ckey ckey)) :=
  fun hW => xX_attain_empty _ (h.mem_attain (pairKey ckey ckey) (evtClass 1 op) hW)

/-- **Two formed presents with one coarse key have different attainable sets**: `evHist_attained` at `pA₁ 1`
against Dynamics07's `wE_not_attained_at_xX`. -/
theorem coarse_attain_differs :
    attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) (pA₁ 1) ≠
      attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) xX := by
  intro e
  have hm := evHist_attained
  rw [e] at hm
  exact ASIInterp.Dynamics.Thermal.Record.wE_not_attained_at_xX hm

/-- **The coarse joint key conflates two formed joint presents on the attainable set.**  The same proposition as
Dynamics07's `event_question_conflated`, with the positive membership taken from the actual history `evHist`. -/
theorem coarse_attain_conflated :
    Cascade.Determination.Conflates joint.family (pairKey ckey ckey)
      (attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op)) :=
  ⟨⟨pA₁ 1, pA₁_one_adm⟩, ⟨xX, xX_adm⟩, coarse_attain_differs, Eq.symm xX_record⟩

/-- So the coarse joint key does not determine the attainable set on formed joint presents. -/
theorem coarse_attain_not_determined :
    ¬ Cascade.Determination.Determines joint.family (pairKey ckey ckey)
      (attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op)) :=
  Cascade.Determination.not_determines_of_conflates coarse_attain_conflated

end

end ASIInterp.Dynamics13.Guard
