import ASIDyn.Dynamics13.Math.History
import ASIMath.Context
import ASIMath.RealRate

/-!
# ASIDyn.Dynamics13.Interp.Basin — a declared basin model: level bracket through outlet events

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 interpretation.  Real time (Mathlib `ℝ`, pinned) through the inherited `ASIMath.RealRate`.

## The declared model

* **Presents.**  `Pres := { cap, mode, level }`: `cap` is installed data, `mode : Mode` is `opened` or `closed`
  (the outlet), `level` is a real number.  `Formed x` is `0 ≤ level ∧ level ≤ cap`.
* **Operations.**  `BOp := openOutlet | closeOutlet | dump`.  The typed steps `BEv allowDump` are: `openOutlet`
  takes a closed present to an opened one, `closeOutlet` an opened one to a closed one, both keeping `cap` and
  `level` and both ends formed (`Switch`); `dump`, available only when `allowDump = true`, sets the level to `0`.
  `dump` is in the model to test the event premise of the maintenance rule.
* **Dynamics.**  `basin ρ allowDump : Dyn ℝ Pres`, built by the inherited `Dyn.ofFormation`.  A segment is formed
  throughout, keeps `cap` and keeps `mode` (inherited `ConstOn`), and satisfies the SUPPLIED interval law
  `RBoundLaw (·.level) ρ` (inherited): the level changes by at most `ρ·(t − s)` between instants `s ≤ t`.

**What is not declared.**  No storage law and no discharge law.  The model does not say that the level falls when
the outlet is opened, or that it is constant when the outlet is closed; the rate bound is the same in both modes.
The witnesses below choose a falling level on an opened segment, which the model allows and does not require.
Nothing here is a claim about a physical basin; every statement is about the declared family.

## Model, observations, question (the common entry points)

* Model: `histModel (basin ρ d) (BEv d) 0 4`, the actual labelled histories over `[0, 4]` (`Case ρ d` is the type
  of cases).  For endpoint cases: `endpointModel (basin ρ d) 0 4`.
* Observations: `startLevel r := (levelAtStart ρ d).reports r`, a probe with subject `"basin level"`, stamp
  `Stamp.at 0` and exact resolution (`id`); `stopLevel r` likewise at `Stamp.at 4`; the interface's
  `HistCase.log`, `HistCase.logVia`, `HistCase.never` (no `dump` occurred).
* Questions: `stopAtLeast θ` (about the stop present: an endpoint question), `floorThroughout s θ` (about every
  present visited during `[0, s]`: an interior question), `dumpOccurs` (an event question).

## Findings

| model | record | question | finding | declaration |
|---|---|---|---|---|
| `basin 2 false` | `startLevel 10` | `stopAtLeast 2` | determined true | `stopAtLeast_determined` |
| `basin 2 false` | `startLevel 10` | `floorThroughout 4 2` | determined true | `floor_determined` |
| `basin 2 false` | `startLevel 9` | `stopAtLeast 1` | determined true | `start9_bound` |
| `basin 2 false` | `startLevel 9` | `stopAtLeast 2` | mixed | `start9_mixed` |
| `basin 3 false` | `startLevel 10` | `stopAtLeast 2` | mixed | `rate3_mixed` |
| `basin 3 false` | `startLevel 10` | `stopAtLeast (-2)`, `stopAtLeast 0` | determined true | `rate3_bound`, `rate3_formation_floor` |
| `basin 3 false` | `startLevel 10` | `floorThroughout 2 4` | determined true | `rate3_floor` |
| `basin 2 true` | `startLevel 10` | `stopAtLeast 2` | mixed | `dump_mixed` |
| `basin 2 true` | `startLevel 10` and a dump-free log | `stopAtLeast 2` | determined true | `dump_restored_by_log` |
| `basin 2 true` | `startLevel 10` and `stopLevel 0` | `dumpOccurs` | determined true | `dump_determined_by_levels` |
| `endpointModel (basin 2 false) 0 4` | `endStartLevel 10` | `endStopAtLeast 2` | determined true | `endpoint_determined` |
| `basin 2 false` | endpoint pair `(o10, o10)` | `floorThroughout 4 8` | mixed | `interior_mixed_at_endpoints` |

Unresolved application (a report on a rule application, not a finding): `dump_pending`.  In `basin 2 true` the floor
rule for "`startLevel 10` determines `stopAtLeast 2`" has the missing premise `LevelPreserved true`
(`dump_pending_missing`).  That premise is false (`dump_pending_refuted`), so this application cannot be closed.  The
finding for that model, record and question is the mixed one in the table.

Feasible record at an event instant: `two_levels_at_zero`.  In `basin 2 true` the record "the start probe reported
`10`" together with "a sample at time `0` reads level `0`" is feasible (`dumpAtZero` dumps at time `0`).  The start
probe reads the first present at the start time; a sample at that time is compatible with any present visited then.

## The reasoning the case supplies

* `within_seg`: the segment premise of maintenance, from the supplied rate bound.
* `LevelPreserved d`: the event premise, "every typed step keeps the level".  True for `d = false`
  (`levelPreserved_false`), false for `d = true` (`not_levelPreserved_true`, refuted by `dump`).
* `hist_within` (interface `Hist.maintains`), `hist_within_or_dump` (interface `Hist.visits_inv_or_occurs`),
  `run_within` (inherited `Run.maintains`): the bracket `Within ρ L₀ a₀ t v`, at every visited present, at every
  visited present unless a `dump` occurred, and at the stop of a run.
* `determined_floor`, `determined_floor_of_no_dump`: the two rule applications that give the determined findings.

**The sign of the rate bound.**  `basin ρ d` is declared for every real `ρ`, and `hist_within`, `visit_bracket`,
`maintenance`, `run_within` and `endpoint_bracket` put no sign condition on `ρ`.  For `ρ < 0` the inherited rate law
is satisfied only by zero-length segments (`seg_degenerate_of_neg`), so a history has equal start and stop times
(`hist_span_of_neg`), a run likewise (`run_span_of_neg`), and there is no history over `[0, c]` with `0 < c`
(`no_case_of_neg`): over a positive span those statements are then vacuous.  The findings in the table are at
`ρ = 2` and `ρ = 3` and each has a named surviving case.

Endpoint and interior questions are kept apart.  The two models are connected along the map `HistCase.endpoints`,
in two directions: `stopAtLeast_via_endpoints` pulls the determined finding from endpoint cases back to history
cases (`DeterminedTrue.pull`); `endpoint_start9_mixed` pushes the mixed finding from history cases forward to
endpoint cases (`Mixed.push`).  The interior question is not a function of the endpoint pair
(`endpoints_do_not_determine_interior`).
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics13.Basin

open ASIMath ASIMath.Inquiry

/-! ## Presents, operations and typed steps -/

/-- The outlet mode. -/
inductive Mode : Type
  | opened
  | closed
  deriving DecidableEq

/-- A present of the basin model: installed capacity, outlet mode, level. -/
structure Pres : Type where
  cap : ℝ
  mode : Mode
  level : ℝ

/-- Formation: the level is between `0` and the installed capacity. -/
def Formed (x : Pres) : Prop := 0 ≤ x.level ∧ x.level ≤ x.cap

/-- The operations. -/
inductive BOp : Type
  | openOutlet
  | closeOutlet
  | dump
  deriving DecidableEq

/-- **A mode switch that keeps the actual level**: both presents formed, the mode goes from `m` to `m'`, the
capacity and the level are the same on both sides. -/
structure Switch (m m' : Mode) (x y : Pres) : Prop where
  formed_in : Formed x
  formed_out : Formed y
  mode_in : x.mode = m
  mode_out : y.mode = m'
  cap_eq : y.cap = x.cap
  level_eq : y.level = x.level

/-- **The typed steps.**  `openOutlet` and `closeOutlet` are level-keeping switches.  `dump` exists only when
`allowDump = true`; it sets the level to `0` and keeps capacity and mode. -/
def BEv (allowDump : Bool) (o : BOp) (x y : Pres) : Prop :=
  match o with
  | BOp.openOutlet => Switch Mode.closed Mode.opened x y
  | BOp.closeOutlet => Switch Mode.opened Mode.closed x y
  | BOp.dump => allowDump = true ∧ Formed x ∧ y = { x with level := 0 }

theorem bEv_open {d : Bool} {x y : Pres} : BEv d BOp.openOutlet x y ↔ Switch Mode.closed Mode.opened x y :=
  Iff.rfl

theorem bEv_close {d : Bool} {x y : Pres} : BEv d BOp.closeOutlet x y ↔ Switch Mode.opened Mode.closed x y :=
  Iff.rfl

theorem bEv_dump {d : Bool} {x y : Pres} :
    BEv d BOp.dump x y ↔ d = true ∧ Formed x ∧ y = { x with level := 0 } :=
  Iff.rfl

/-- A present written out is formed when its level is between `0` and its capacity. -/
theorem formed_mk {cap l : ℝ} (m : Mode) (h0 : 0 ≤ l) (h1 : l ≤ cap) : Formed ⟨cap, m, l⟩ := ⟨h0, h1⟩

/-- Two presents written out with equal levels (same capacity and mode) are equal. -/
theorem pres_eq {cap : ℝ} {m : Mode} {l l' : ℝ} (h : l = l') : (⟨cap, m, l⟩ : Pres) = ⟨cap, m, l'⟩ := by
  rw [h]

/-- Emptying a formed present leaves a formed present. -/
theorem formed_dump {x : Pres} (hx : Formed x) : Formed { x with level := 0 } :=
  ⟨le_refl 0, le_trans hx.1 hx.2⟩

/-- Every typed step relates formed presents. -/
theorem bEv_formed {d : Bool} {o : BOp} {x y : Pres} (h : BEv d o x y) : Formed x ∧ Formed y := by
  cases o
  · exact ⟨(bEv_open.1 h).formed_in, (bEv_open.1 h).formed_out⟩
  · exact ⟨(bEv_close.1 h).formed_in, (bEv_close.1 h).formed_out⟩
  · obtain ⟨-, hx, rfl⟩ := bEv_dump.1 h
    exact ⟨hx, formed_dump hx⟩

noncomputable section

/-! ## The dynamics -/

/-- **The segment law beyond formation**: capacity fixed, mode fixed, and the supplied rate bound `ρ` on the
level.  No storage or discharge law. -/
def segLaw (ρ : ℝ) : ILaw ℝ Pres :=
  ILaw.inf (ConstOn fun x : Pres => x.cap)
    (ILaw.inf (ConstOn fun x : Pres => x.mode) (RBoundLaw (fun x : Pres => x.level) ρ))

/-- A constant behaviour at one instant satisfies the segment law. -/
theorem segLaw_unit (ρ a : ℝ) (x : Pres) : (segLaw ρ).Adm a a (fun _ => x) :=
  ⟨constOn_unit _ a x, constOn_unit _ a x, rbound_unit _ ρ a x⟩

/-- **The declared basin dynamics** with rate bound `ρ`; `allowDump` says whether `dump` is a step.  An event is a
typed step of some operation. -/
def basin (ρ : ℝ) (allowDump : Bool) : Dyn ℝ Pres :=
  Dyn.ofFormation Formed (segLaw ρ) (fun x y => ∃ o, BEv allowDump o x y)
    (fun a x _ => segLaw_unit ρ a x) (fun h => Exists.elim h fun _ ho => bEv_formed ho)

/-- Every typed step is an event of the dynamics. -/
theorem bEv_event (ρ : ℝ) (d : Bool) : ∀ o x y, BEv d o x y → (basin ρ d).E x y :=
  fun o _ _ h => ⟨o, h⟩

section SegmentParts
variable {ρ : ℝ} {d : Bool} {a b : ℝ} {p : ℝ → Pres}

/-- An admissible segment is formed at each of its instants. -/
theorem seg_formed (hp : (basin ρ d).L.Adm a b p) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : Formed (p t) :=
  hp.1 t hat htb

/-- An admissible segment keeps the installed capacity. -/
theorem seg_cap (hp : (basin ρ d).L.Adm a b p) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : (p t).cap = (p a).cap :=
  hp.2.1 t hat htb

/-- An admissible segment keeps the outlet mode. -/
theorem seg_mode (hp : (basin ρ d).L.Adm a b p) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    (p t).mode = (p a).mode :=
  hp.2.2.1 t hat htb

/-- An admissible segment satisfies the supplied rate bound on the level. -/
theorem seg_rate (hp : (basin ρ d).L.Adm a b p) : (RBoundLaw (fun x : Pres => x.level) ρ).Adm a b p :=
  hp.2.2.2

/-- The supplied rate bound, written out between two instants of an admissible segment. -/
theorem seg_level_step (hp : (basin ρ d).L.Adm a b p) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (p t).level - (p s).level ≤ ρ * (t - s) ∧ (p s).level - (p t).level ≤ ρ * (t - s) :=
  seg_rate hp s t hs hst ht

end SegmentParts

/-! ## Two kinds of admissible segment: holding and ramping -/

/-- The behaviour that stays at one present. -/
def hold (x : Pres) : ℝ → Pres := fun _ => x

/-- The behaviour with fixed capacity and mode whose level is `L + r·t`. -/
def ramp (cap : ℝ) (m : Mode) (L r : ℝ) : ℝ → Pres := fun t => ⟨cap, m, L + r * t⟩

/-- A held present satisfies every nonnegative rate bound. -/
theorem hold_rate {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Pres) (a b : ℝ) :
    (RBoundLaw (fun y : Pres => y.level) ρ).Adm a b (hold x) := by
  intro s t _ hst _
  have h : 0 ≤ ρ * (t - s) := mul_nonneg hρ (sub_nonneg.2 hst)
  simp only [hold]
  constructor <;> linarith

/-- Holding a formed present is an admissible segment of the basin, for a nonnegative rate bound. -/
theorem hold_adm {ρ : ℝ} (hρ : 0 ≤ ρ) (d : Bool) {x : Pres} (hx : Formed x) (a b : ℝ) :
    (basin ρ d).L.Adm a b (hold x) :=
  ⟨fun _ _ _ => hx, fun _ _ _ => rfl, fun _ _ _ => rfl, hold_rate hρ x a b⟩

/-- A ramp of slope `r` satisfies the rate bound `ρ` when `-ρ ≤ r ≤ ρ`. -/
theorem ramp_rate {ρ r : ℝ} (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ) (cap : ℝ) (m : Mode) (L a b : ℝ) :
    (RBoundLaw (fun x : Pres => x.level) ρ).Adm a b (ramp cap m L r) := by
  intro s t _ hst _
  have hd : 0 ≤ t - s := sub_nonneg.2 hst
  have h₁ : r * (t - s) ≤ ρ * (t - s) := mul_le_mul_of_nonneg_right hr₂ hd
  have h₂ : -ρ * (t - s) ≤ r * (t - s) := mul_le_mul_of_nonneg_right hr₁ hd
  simp only [ramp]
  constructor <;> linarith

/-- A ramp that stays formed on `[a, b]` and has slope within the rate bound is an admissible segment. -/
theorem ramp_adm {ρ : ℝ} {d : Bool} {cap L r a b : ℝ} {m : Mode} (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ)
    (hF : ∀ t, a ≤ t → t ≤ b → 0 ≤ L + r * t ∧ L + r * t ≤ cap) :
    (basin ρ d).L.Adm a b (ramp cap m L r) :=
  ⟨hF, fun _ _ _ => rfl, fun _ _ _ => rfl, ramp_rate hr₁ hr₂ cap m L a b⟩

/-! ## 1. The witness history over `[0, 4]` at rate bound `2`

Closed at level `10` on `[0, 1]`; `openOutlet` at `1`; opened on `[1, 3]` with level `10 − 2(t − 1)`;
`closeOutlet` at `3`; closed at level `6` on `[3, 4]`.  The history uses no `dump`, so it exists for both values of
`allowDump`. -/

/-- Capacity `20`, closed, level `10`. -/
def c10 : Pres := ⟨20, Mode.closed, 10⟩

/-- Capacity `20`, opened, level `10`. -/
def o10 : Pres := ⟨20, Mode.opened, 10⟩

/-- Capacity `20`, closed, level `6`. -/
def c6 : Pres := ⟨20, Mode.closed, 6⟩

theorem c10_formed : Formed c10 := formed_mk Mode.closed (by norm_num) (by norm_num)

theorem o10_formed : Formed o10 := formed_mk Mode.opened (by norm_num) (by norm_num)

theorem c6_formed : Formed c6 := formed_mk Mode.closed (by norm_num) (by norm_num)

/-- The opened behaviour: capacity `20`, level `12 − 2t`. -/
def openRamp : ℝ → Pres := ramp 20 Mode.opened 12 (-2)

/-- The level of the opened behaviour is `10 − 2(t − 1)`. -/
theorem openRamp_level (t : ℝ) : (openRamp t).level = 10 - 2 * (t - 1) := by
  show (12 : ℝ) + (-2) * t = 10 - 2 * (t - 1)
  ring

theorem openRamp_mode (t : ℝ) : (openRamp t).mode = Mode.opened := rfl

/-- The opened behaviour is an admissible segment on `[1, 3]` at rate bound `2`. -/
theorem openRamp_adm (d : Bool) : (basin 2 d).L.Adm 1 3 openRamp :=
  ramp_adm (by norm_num) (by norm_num) fun t h1 h3 => ⟨by linarith, by linarith⟩

/-- At time `1` the opened behaviour is the present `o10`. -/
theorem openRamp_one : openRamp 1 = o10 := pres_eq (by norm_num)

/-- **The opening step**, between actual presents: closed at level `10` to opened at level `10`. -/
theorem open_step (d : Bool) : BEv d BOp.openOutlet c10 o10 :=
  bEv_open.2 ⟨c10_formed, o10_formed, rfl, rfl, rfl, rfl⟩

/-- **The closing step**, between actual presents: the opened present reached at time `3` to closed at level `6`. -/
theorem close_step (d : Bool) : BEv d BOp.closeOutlet (openRamp 3) c6 :=
  bEv_close.2 ⟨formed_mk _ (by norm_num) (by norm_num), c6_formed, rfl, rfl, rfl,
    by show (6 : ℝ) = 12 + (-2) * 3; norm_num⟩

/-- The last piece: closed at level `6` on `[3, 4]`. -/
def closedPart (d : Bool) : Hist (basin 2 d) (BEv d) 3 4 c6 c6 :=
  Hist.seg (hold c6) (by norm_num) (hold_adm (by norm_num) d c6_formed 3 4) rfl (Hist.done 4 c6 c6_formed)

/-- From the opened present at time `1`: the opened segment, the closing step, the last piece. -/
def openPart (d : Bool) : Hist (basin 2 d) (BEv d) 1 4 o10 c6 :=
  Hist.seg (b := 3) openRamp (by norm_num) (openRamp_adm d) openRamp_one
    (Hist.evt BOp.closeOutlet (close_step d) (closedPart d))

/-- The whole witness history. -/
def witnessHist (d : Bool) : Hist (basin 2 d) (BEv d) 0 4 c10 c6 :=
  Hist.seg (b := 1) (hold c10) (by norm_num) (hold_adm (by norm_num) d c10_formed 0 1) rfl
    (Hist.evt BOp.openOutlet (open_step d) (openPart d))

/-- **The witness case.** -/
def witness (d : Bool) : HistCase (basin 2 d) (BEv d) 0 4 := ⟨c10, c6, witnessHist d⟩

/-- The timed operations of the witness. -/
def witnessLog : List (ℝ × BOp) := [(1, BOp.openOutlet), (3, BOp.closeOutlet)]

theorem witness_ops (d : Bool) : (witness d).ops = witnessLog := rfl

/-- The opening step of the witness with its actual junction presents; the level is `10` on both sides. -/
theorem witness_open_step (d : Bool) :
    (witness d).hist.Steps 1 BOp.openOutlet c10 o10 ∧ c10.level = 10 ∧ o10.level = 10 :=
  ⟨Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)), rfl, rfl⟩

/-- The closing step of the witness with its actual junction presents; the level is `6` on both sides. -/
theorem witness_close_step (d : Bool) :
    (witness d).hist.Steps 3 BOp.closeOutlet (openRamp 3) c6 ∧ (openRamp 3).level = 6 ∧ c6.level = 6 :=
  ⟨Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inr (Hist.steps_seg_iff.2
      (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))), by rw [openRamp_level]; norm_num, rfl⟩

/-- During `[1, 3]` the witness visits the opened behaviour. -/
theorem witness_visits_open (d : Bool) {t : ℝ} (h1 : 1 ≤ t) (h3 : t ≤ 3) :
    (witness d).hist.Visits t (openRamp t) :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr (Hist.visits_seg_iff.2
    (Or.inl ⟨h1, h3, rfl⟩)))))

/-- **The opened segment has a nonconstant level**: the witness visits an opened present with level `8` at time
`2` and an opened present with level `6` at time `3`. -/
theorem witness_open_nonconstant (d : Bool) :
    ∃ v w, (witness d).hist.Visits 2 v ∧ (witness d).hist.Visits 3 w ∧ v.mode = Mode.opened ∧
      w.mode = Mode.opened ∧ v.level = 8 ∧ w.level = 6 :=
  ⟨openRamp 2, openRamp 3, witness_visits_open d (by norm_num) (by norm_num),
    witness_visits_open d (by norm_num) (le_refl 3), rfl, rfl, by rw [openRamp_level]; norm_num,
    by rw [openRamp_level]; norm_num⟩

/-- The opened segment as a segment case on `[1, 3]`. -/
def openSeg (d : Bool) : SegCase (basin 2 d).L 1 3 := ⟨openRamp, openRamp_adm d⟩

/-- The segment-case form of nonconstancy: the levels at the two ends of the opened segment differ. -/
theorem openSeg_nonconstant (d : Bool) : ((openSeg d).path 1).level ≠ ((openSeg d).path 3).level := by
  show (openRamp 1).level ≠ (openRamp 3).level
  rw [openRamp_level, openRamp_level]
  norm_num

/-! ## 2. Maintenance: the level bracket

`Within ρ L₀ a₀ t v`: the level of `v` is within `ρ·(t − a₀)` of `L₀`.  The segment premise comes from the supplied
rate bound; the event premise is level preservation. -/

/-- **The bracket at time `t`**, for a start level `L₀` at time `a₀` and a rate bound `ρ`. -/
def Within (ρ L₀ a₀ t : ℝ) (v : Pres) : Prop :=
  L₀ - ρ * (t - a₀) ≤ v.level ∧ v.level ≤ L₀ + ρ * (t - a₀)

/-- At the start time a present is within the bracket of its own level. -/
theorem within_start (ρ a₀ : ℝ) (x : Pres) : Within ρ x.level a₀ a₀ x := by
  unfold Within
  rw [sub_self, mul_zero, sub_zero, add_zero]
  exact ⟨le_refl _, le_refl _⟩

/-- **Segment premise, from the supplied rate bound**: an admissible segment that starts within the bracket is
within it at each of its instants. -/
theorem within_seg {ρ L₀ a₀ : ℝ} {d : Bool} {a b : ℝ} {p : ℝ → Pres} (hp : (basin ρ d).L.Adm a b p)
    (h0 : Within ρ L₀ a₀ a (p a)) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : Within ρ L₀ a₀ t (p t) := by
  have hr := seg_level_step hp (le_refl a) hat htb
  unfold Within at h0 ⊢
  exact ⟨by linarith [h0.1, hr.2], by linarith [h0.2, hr.1]⟩

/-- A present with the same level as one within the bracket is within the bracket. -/
theorem within_of_level_eq {ρ L₀ a₀ t : ℝ} {x z : Pres} (he : z.level = x.level) (hI : Within ρ L₀ a₀ t x) :
    Within ρ L₀ a₀ t z := by
  unfold Within at hI ⊢
  rw [he]
  exact hI

/-- **The event premise of maintenance**: every typed step of every operation keeps the level. -/
def LevelPreserved (d : Bool) : Prop := ∀ (o : BOp) (x z : Pres), BEv d o x z → z.level = x.level

/-- A step of an operation other than `dump` keeps the level. -/
theorem level_eq_of_not_dump {d : Bool} {o : BOp} {x z : Pres} (h : BEv d o x z) (ho : o ≠ BOp.dump) :
    z.level = x.level := by
  cases o
  · exact (bEv_open.1 h).level_eq
  · exact (bEv_close.1 h).level_eq
  · exact absurd rfl ho

/-- With `allowDump = false` there is no `dump` step. -/
theorem no_dump_step {x z : Pres} : ¬ BEv false BOp.dump x z :=
  fun h => Bool.false_ne_true (bEv_dump.1 h).1

/-- **The event premise holds when `dump` is not allowed.** -/
theorem levelPreserved_false : LevelPreserved false :=
  fun _ _ _ h => level_eq_of_not_dump h fun e => no_dump_step (e ▸ h)

/-- Under the event premise an event of the dynamics keeps the level. -/
theorem event_level_eq {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {x y : Pres} (h : (basin ρ d).E x y) :
    y.level = x.level := by
  obtain ⟨o, ho⟩ := h
  exact hpres o x y ho

/-- **Maintenance through events, on actual histories** (interface `Hist.maintains`).  Under the event premise,
every present a history of `basin ρ d` visits at time `t` is within the bracket of the start level.  No sign
condition is put on `ρ`; for `ρ < 0` a history has `a = c` (`hist_span_of_neg`), so over a positive span the
statement is vacuous. -/
theorem hist_within {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {a c : ℝ} {x y : Pres}
    (h : Hist (basin ρ d) (BEv d) a c x y) : ∀ t v, h.Visits t v → Within ρ x.level a t v :=
  Hist.maintains (Inv := Within ρ x.level a) (fun _ hp h0 _ hat htb => within_seg hp h0 hat htb)
    (fun hE hI => within_of_level_eq (hpres _ _ _ hE) hI) h (within_start ρ a x)

/-- The same for a history case over `[0, c]` whose start level is `L₀`, with the bracket written out.  No sign
condition is put on `ρ`; for `ρ < 0` and `0 < c` there is no such case (`no_case_of_neg`) and the statement is
vacuous. -/
theorem visit_bracket {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {L₀ c : ℝ}
    (h : HistCase (basin ρ d) (BEv d) 0 c) (h0 : h.start.level = L₀) {t : ℝ} {v : Pres}
    (hv : h.hist.Visits t v) : L₀ - ρ * t ≤ v.level ∧ v.level ≤ L₀ + ρ * t := by
  have hw := hist_within hpres h.hist t v hv
  unfold Within at hw
  rw [h0, sub_zero] at hw
  exact hw

/-- **Maintenance, generic in the rate bound and the start level.**  For every history of `basin ρ false` over
`[0, c]` whose start has level `L₀`, every present visited at time `t` has level between `L₀ − ρ·t` and
`L₀ + ρ·t`.  "Generic in the rate bound" includes negative `ρ`, where the statement is vacuous for `0 < c`
(`no_case_of_neg`): only zero-length segments satisfy the inherited rate law then. -/
theorem maintenance {ρ L₀ c : ℝ} (h : HistCase (basin ρ false) (BEv false) 0 c) (h0 : h.start.level = L₀)
    {t : ℝ} {v : Pres} (hv : h.hist.Visits t v) : L₀ - ρ * t ≤ v.level ∧ v.level ≤ L₀ + ρ * t :=
  visit_bracket levelPreserved_false h h0 hv

/-- **Maintenance with a named exception** (interface `Hist.visits_inv_or_occurs`).  With no event premise: every
visited present of a history of `basin ρ d` is within the bracket of the start level, or a `dump` occurred. -/
theorem hist_within_or_dump {ρ : ℝ} {d : Bool} {a c : ℝ} {x y : Pres} (h : Hist (basin ρ d) (BEv d) a c x y) :
    (∀ t v, h.Visits t v → Within ρ x.level a t v) ∨ ∃ e, e ∈ h.ops ∧ e.2 = BOp.dump :=
  Hist.visits_inv_or_occurs (Inv := Within ρ x.level a) (P := fun o => o = BOp.dump)
    (fun _ hp h0 _ hat htb => within_seg hp h0 hat htb)
    (fun hE hP hI => within_of_level_eq (level_eq_of_not_dump hE hP) hI) h (within_start ρ a x)

/-- **Maintenance on endpoint cases** (inherited `Run.maintains`).  Under the event premise the stop of a run of
`basin ρ d` over `[a, c]` is within the bracket of the start level at time `c`.  Nothing is said about the
interior: a run retains none. -/
theorem run_within {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {a c : ℝ} {x y : Pres}
    (r : Run (basin ρ d) a c x y) : Within ρ x.level a c y :=
  Run.maintains (D := basin ρ d) (Inv := Within ρ x.level a)
    (fun hab hp h0 => within_seg hp h0 hab (le_refl _))
    (fun hE hI => within_of_level_eq (event_level_eq hpres hE) hI) r (within_start ρ a x)

/-- The endpoint form with the bracket written out: an admissible endpoint case of `basin ρ false` over `[0, c]`
whose start level is `L₀` has stop level between `L₀ − ρ·c` and `L₀ + ρ·c`. -/
theorem endpoint_bracket {ρ L₀ c : ℝ} (e : Pres × Pres) (he : (endpointModel (basin ρ false) 0 c).Adm e)
    (h0 : e.1.level = L₀) : L₀ - ρ * c ≤ e.2.level ∧ e.2.level ≤ L₀ + ρ * c := by
  have hw := run_within levelPreserved_false he
  unfold Within at hw
  rw [h0, sub_zero] at hw
  exact hw

/-! ### A negative rate bound -/

/-- For `ρ < 0` an admissible segment of `basin ρ d` on `[a, b]` with `a ≤ b` has zero length. -/
theorem seg_degenerate_of_neg {ρ : ℝ} {d : Bool} (hρ : ρ < 0) {a b : ℝ} {p : ℝ → Pres} (hab : a ≤ b)
    (hp : (basin ρ d).L.Adm a b p) : a = b := by
  have h := seg_level_step hp (le_refl a) hab (le_refl b)
  by_contra hne
  have hneg : ρ * (b - a) < 0 := mul_neg_of_neg_of_pos hρ (sub_pos.2 (lt_of_le_of_ne hab hne))
  linarith [h.1, h.2]

/-- For `ρ < 0` a history of `basin ρ d` has equal start and stop times. -/
theorem hist_span_of_neg {ρ : ℝ} {d : Bool} (hρ : ρ < 0) :
    ∀ {a c : ℝ} {x y : Pres}, Hist (basin ρ d) (BEv d) a c x y → a = c
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ hab hp _ rest => (seg_degenerate_of_neg hρ hab hp).trans (hist_span_of_neg hρ rest)
  | _, _, _, _, Hist.evt _ _ rest => hist_span_of_neg hρ rest

/-- For `ρ < 0` a run of `basin ρ d` has equal start and stop times (through the interface `hist_of_run`). -/
theorem run_span_of_neg {ρ : ℝ} {d : Bool} (hρ : ρ < 0) {a c : ℝ} {x y : Pres} (r : Run (basin ρ d) a c x y) :
    a = c := by
  obtain ⟨h⟩ := hist_of_run (Ev := BEv d) (fun _ _ hE => hE) r
  exact hist_span_of_neg hρ h

/-- For `ρ < 0` and `0 < c` there is no history case of `basin ρ d` over `[0, c]`. -/
theorem no_case_of_neg {ρ : ℝ} {d : Bool} (hρ : ρ < 0) {c : ℝ} (hc : 0 < c)
    (h : HistCase (basin ρ d) (BEv d) 0 c) : False :=
  absurd (hist_span_of_neg hρ h.hist) (ne_of_lt hc)

/-! ### Elapsed-time forms -/

/-- **Elapsed time on a segment** (inherited `RBoundLaw.exit_lower_bound`).  On a segment case of `basin ρ d`, if
the level at `t` is below `θ` then `level(a) − θ < ρ·(t − a)`. -/
theorem seg_exit_time {ρ : ℝ} {d : Bool} {a b : ℝ} (s : SegCase (basin ρ d).L a b) {t θ : ℝ} (hat : a ≤ t)
    (htb : t ≤ b) (hlt : (s.path t).level < θ) : (s.path a).level - θ < ρ * (t - a) :=
  RBoundLaw.exit_lower_bound (ch := fun x : Pres => x.level) (seg_rate s.adm) hat htb hlt

/-- **Elapsed time along a history, through events.**  Under the event premise, if a history of `basin ρ d` from
`x` at time `a` visits at time `t` a present with level below `θ`, then `x.level − θ < ρ·(t − a)`. -/
theorem hist_exit_time {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {a c : ℝ} {x y : Pres}
    (h : Hist (basin ρ d) (BEv d) a c x y) {t θ : ℝ} {v : Pres} (hv : h.Visits t v) (hlt : v.level < θ) :
    x.level - θ < ρ * (t - a) := by
  have hw := hist_within hpres h t v hv
  unfold Within at hw
  linarith [hw.1]

/-- At rate bound `2` from start level `10`, with no dump allowed, over any span `[0, c]`: a present with level
below `2` is visited only after time `4`. -/
theorem below_two_after_four {c : ℝ} (h : HistCase (basin 2 false) (BEv false) 0 c) (h0 : h.start.level = 10)
    {t : ℝ} {v : Pres} (hv : h.hist.Visits t v) (hlt : v.level < 2) : 4 < t := by
  have hb := (maintenance h h0 hv).1
  linarith

/-! ## 3. Model, observations, question; the bracketed threshold finding -/

/-- The cases: actual labelled histories of `basin ρ d` over `[0, 4]`. -/
abbrev Case (ρ : ℝ) (d : Bool) : Type := HistCase (basin ρ d) (BEv d) (0 : ℝ) 4

/-- **The start probe**: subject `"basin level"`, stamp `Stamp.at 0`, the level of the start present, exact
resolution. -/
def levelAtStart (ρ : ℝ) (d : Bool) : Probe (Case ρ d) String ℝ ℝ ℝ :=
  HistCase.startProbe "basin level" (fun x : Pres => x.level) id

/-- **The stop probe**: subject `"basin level"`, stamp `Stamp.at 4`, the level of the stop present, exact
resolution. -/
def levelAtStop (ρ : ℝ) (d : Bool) : Probe (Case ρ d) String ℝ ℝ ℝ :=
  HistCase.stopProbe "basin level" (fun x : Pres => x.level) id

/-- Subject and time of the two probes. -/
theorem probe_labels (ρ : ℝ) (d : Bool) :
    (levelAtStart ρ d).subject = "basin level" ∧ (levelAtStart ρ d).stamp = Stamp.at 0 ∧
      (levelAtStop ρ d).subject = "basin level" ∧ (levelAtStop ρ d).stamp = Stamp.at 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Observation**: the start probe reported `r`. -/
def startLevel {ρ : ℝ} {d : Bool} (r : ℝ) : Obs (Case ρ d) := (levelAtStart ρ d).reports r

/-- **Observation**: the stop probe reported `r`. -/
def stopLevel {ρ : ℝ} {d : Bool} (r : ℝ) : Obs (Case ρ d) := (levelAtStop ρ d).reports r

/-- **The endpoint question**: the level of the stop present is at least `θ`. -/
def stopAtLeast {ρ : ℝ} {d : Bool} (θ : ℝ) : Case ρ d → Prop := fun h => θ ≤ h.stop.level

/-- **An interior question**: every present visited during `[0, s]` has level at least `θ`. -/
def floorThroughout {ρ : ℝ} {d : Bool} (s θ : ℝ) : Case ρ d → Prop :=
  HistCase.throughout 0 s fun v => θ ≤ v.level

/-- **An event question**: a `dump` occurred. -/
def dumpOccurs {ρ : ℝ} {d : Bool} : Case ρ d → Prop := HistCase.occurs fun _ o => o = BOp.dump

theorem startLevel_iff {ρ : ℝ} {d : Bool} {r : ℝ} {h : Case ρ d} : startLevel r h ↔ h.start.level = r :=
  Iff.rfl

theorem stopLevel_iff {ρ : ℝ} {d : Bool} {r : ℝ} {h : Case ρ d} : stopLevel r h ↔ h.stop.level = r :=
  Iff.rfl

/-- **The stop bracket.**  Under the event premise, a case whose start probe reported `L₀` has stop level between
`L₀ − ρ·4` and `L₀ + ρ·4`. -/
theorem stop_bracket {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {L₀ : ℝ} (h : Case ρ d)
    (h0 : startLevel L₀ h) : L₀ - ρ * 4 ≤ h.stop.level ∧ h.stop.level ≤ L₀ + ρ * 4 :=
  visit_bracket hpres h h0 h.hist.visits_stop

/-- **The floor rule.**  Premises: the event premise `LevelPreserved d`; a threshold `θ ≤ L₀ − ρ·4`; one case whose
start probe reported `L₀`.  Conclusion: on the record `startLevel L₀` the question `stopAtLeast θ` is determined
true. -/
theorem determined_floor {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) {L₀ θ : ℝ} (hθ : θ ≤ L₀ - ρ * 4)
    (h₀ : Case ρ d) (hs : startLevel L₀ h₀) :
    DeterminedTrue (histModel (basin ρ d) (BEv d) 0 4) (startLevel L₀) (stopAtLeast θ) :=
  DeterminedTrue.intro h₀ trivial hs fun h _ ho => le_trans hθ (stop_bracket hpres h ho).1

theorem witness_start (d : Bool) : startLevel 10 (witness d) := rfl

theorem witness_stop (d : Bool) : stopAtLeast 2 (witness d) := by
  show (2 : ℝ) ≤ 6
  norm_num

/-- The determined-true finding for any `d` for which the event premise is supplied. -/
theorem stopAtLeast_of_preserved (d : Bool) (hpres : LevelPreserved d) :
    DeterminedTrue (histModel (basin 2 d) (BEv d) 0 4) (startLevel 10) (stopAtLeast 2) :=
  determined_floor hpres (by norm_num) (witness d) (witness_start d)

/-- **Finding.**  In the histories of `basin 2 false` over `[0, 4]`, on the record "start level `10`", the stop
level is at least `2`: determined true.  The surviving case is the witness of section 1. -/
theorem stopAtLeast_determined :
    DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4) (startLevel 10) (stopAtLeast 2) :=
  stopAtLeast_of_preserved false levelPreserved_false

/-- **The bracket** for the same model and record: the stop level is between `2` and `18`. -/
theorem stop_bracket_2_18 (h : Case 2 false) (h0 : startLevel 10 h) :
    2 ≤ h.stop.level ∧ h.stop.level ≤ 18 := by
  have hb := stop_bracket levelPreserved_false h h0
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- **The interior floor rule.**  Premises: the event premise; `0 ≤ ρ`; a threshold `θ ≤ L₀ − ρ·s`; one case whose
start probe reported `L₀`.  Conclusion: on the record `startLevel L₀`, "every present visited during `[0, s]` has
level at least `θ`" is determined true. -/
theorem determined_floor_throughout {ρ : ℝ} {d : Bool} (hpres : LevelPreserved d) (hρ : 0 ≤ ρ) {L₀ s θ : ℝ}
    (hθ : θ ≤ L₀ - ρ * s) (h₀ : Case ρ d) (hs : startLevel L₀ h₀) :
    DeterminedTrue (histModel (basin ρ d) (BEv d) 0 4) (startLevel L₀) (floorThroughout s θ) :=
  DeterminedTrue.intro h₀ trivial hs fun h _ ho τ v _ hτs hv => by
    have hb := (visit_bracket hpres h ho hv).1
    have hm : ρ * τ ≤ ρ * s := mul_le_mul_of_nonneg_left hτs hρ
    linarith

/-- **Finding (interior).**  Same model and record: every present visited during `[0, 4]` has level at least
`2`. -/
theorem floor_determined :
    DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4) (startLevel 10) (floorThroughout 4 2) :=
  determined_floor_throughout levelPreserved_false (by norm_num) (by norm_num) (witness false)
    (witness_start false)

/-! ## Further cases used as witnesses -/

/-- The one-segment case that holds a formed present `x` over `[0, 4]`. -/
def holdCase (ρ : ℝ) (d : Bool) (hρ : 0 ≤ ρ) (x : Pres) (hx : Formed x) : Case ρ d :=
  ⟨x, x, Hist.seg (hold x) (by norm_num) (hold_adm hρ d hx 0 4) rfl (Hist.done 4 x hx)⟩

/-- A held case visits only the held present. -/
theorem holdCase_visits {ρ : ℝ} {d : Bool} (hρ : 0 ≤ ρ) (x : Pres) (hx : Formed x) {t : ℝ} {v : Pres}
    (hv : (holdCase ρ d hρ x hx).hist.Visits t v) : v = x := by
  rcases Hist.visits_seg_iff.1 hv with ⟨-, -, hv⟩ | hv
  · exact hv
  · exact (Hist.visits_done_iff.1 hv).2

/-- The one-segment case over `[0, 4]`, opened, capacity `cap`, with level `L + r·t`. -/
def rampCase (ρ : ℝ) (d : Bool) (cap L r : ℝ) (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ)
    (hF : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → 0 ≤ L + r * t ∧ L + r * t ≤ cap) : Case ρ d :=
  ⟨ramp cap Mode.opened L r 0, ramp cap Mode.opened L r 4,
    Hist.seg (ramp cap Mode.opened L r) (by norm_num) (ramp_adm hr₁ hr₂ hF) rfl
      (Hist.done 4 (ramp cap Mode.opened L r 4) (hF 4 (by norm_num) (le_refl 4)))⟩

/-- The start probe of a ramp case reports `L`. -/
theorem rampCase_start {ρ : ℝ} {d : Bool} {cap L r : ℝ} (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ)
    (hF : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → 0 ≤ L + r * t ∧ L + r * t ≤ cap) :
    startLevel L (rampCase ρ d cap L r hr₁ hr₂ hF) := by
  show L + r * 0 = L
  rw [mul_zero, add_zero]

/-- The stop level of a ramp case is `L + r·4`. -/
theorem rampCase_stop {ρ : ℝ} {d : Bool} {cap L r : ℝ} (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ)
    (hF : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → 0 ≤ L + r * t ∧ L + r * t ≤ cap) :
    (rampCase ρ d cap L r hr₁ hr₂ hF).stop.level = L + r * 4 :=
  rfl

/-- The lower end of the bracket is attained: a case of `basin 2 false` with start level `10` and stop level
`2`. -/
def drain10 : Case 2 false :=
  rampCase 2 false 20 10 (-2) (by norm_num) (by norm_num) fun t h0 h4 => ⟨by linarith, by linarith⟩

theorem drain10_attains : startLevel 10 drain10 ∧ drain10.stop.level = 2 :=
  ⟨rampCase_start _ _ _, by show (10 : ℝ) + (-2) * 4 = 2; norm_num⟩

/-! ## 4a. Changed observation: the start probe reports `9` -/

/-- Opened at level `9`, capacity `20`. -/
def o9 : Pres := ⟨20, Mode.opened, 9⟩

theorem o9_formed : Formed o9 := formed_mk Mode.opened (by norm_num) (by norm_num)

/-- Holding level `9` over `[0, 4]`. -/
def steady9 : Case 2 false := holdCase 2 false (by norm_num) o9 o9_formed

/-- Level `9 − 2t` over `[0, 4]`: stop level `1`. -/
def drain9 : Case 2 false :=
  rampCase 2 false 20 9 (-2) (by norm_num) (by norm_num) fun t h0 h4 => ⟨by linarith, by linarith⟩

theorem steady9_start : startLevel 9 steady9 := rfl

theorem steady9_stop : stopAtLeast 2 steady9 := by
  show (2 : ℝ) ≤ 9
  norm_num

theorem drain9_start : startLevel 9 drain9 := rampCase_start _ _ _

theorem drain9_stop : ¬ stopAtLeast 2 drain9 := by
  show ¬ ((2 : ℝ) ≤ 9 + (-2) * 4)
  norm_num

/-- **Finding (changed bound).**  With the start probe reporting `9`, the stop level is at least `1`: determined
true. -/
theorem start9_bound :
    DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4) (startLevel 9) (stopAtLeast 1) :=
  determined_floor levelPreserved_false (by norm_num) steady9 steady9_start

/-- **Finding (changed answer).**  With the start probe reporting `9`, the question `stopAtLeast 2` is mixed:
`steady9` stops at `9`, `drain9` stops at `1`. -/
theorem start9_mixed : Mixed (histModel (basin 2 false) (BEv false) 0 4) (startLevel 9) (stopAtLeast 2) :=
  Mixed.intro steady9 drain9 trivial steady9_start steady9_stop trivial drain9_start drain9_stop

theorem start9_not_determined :
    ¬ DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4) (startLevel 9) (stopAtLeast 2) :=
  not_determinedTrue_of_counter drain9 trivial drain9_start drain9_stop

/-! ## 4b. Changed law: rate bound `3` -/

/-- Holding level `10` over `[0, 4]` at rate bound `3`. -/
def steady10r3 : Case 3 false := holdCase 3 false (by norm_num) o10 o10_formed

/-- Level `10 − (5/2)·t` over `[0, 4]` at rate bound `3`: stop level `0`. -/
def drain10r3 : Case 3 false :=
  rampCase 3 false 20 10 (-5 / 2) (by norm_num) (by norm_num) fun t h0 h4 => ⟨by linarith, by linarith⟩

theorem steady10r3_start : startLevel 10 steady10r3 := rfl

theorem steady10r3_stop : stopAtLeast 2 steady10r3 := by
  show (2 : ℝ) ≤ 10
  norm_num

theorem drain10r3_start : startLevel 10 drain10r3 := rampCase_start _ _ _

theorem drain10r3_stop : ¬ stopAtLeast 2 drain10r3 := by
  show ¬ ((2 : ℝ) ≤ 10 + -5 / 2 * 4)
  norm_num

/-- **Finding (changed answer).**  At rate bound `3` with start level `10`, the question `stopAtLeast 2` is mixed:
`steady10r3` stops at `10`, `drain10r3` stops at `0`. -/
theorem rate3_mixed : Mixed (histModel (basin 3 false) (BEv false) 0 4) (startLevel 10) (stopAtLeast 2) :=
  Mixed.intro steady10r3 drain10r3 trivial steady10r3_start steady10r3_stop trivial drain10r3_start
    drain10r3_stop

theorem rate3_not_determined :
    ¬ DeterminedTrue (histModel (basin 3 false) (BEv false) 0 4) (startLevel 10) (stopAtLeast 2) :=
  not_determinedTrue_of_counter drain10r3 trivial drain10r3_start drain10r3_stop

/-- **The changed bracket** at rate bound `3`: the stop level is between `−2` and `22`. -/
theorem rate3_bracket (h : Case 3 false) (h0 : startLevel 10 h) : -2 ≤ h.stop.level ∧ h.stop.level ≤ 22 := by
  have hb := stop_bracket levelPreserved_false h h0
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- **Finding (changed bound, from the floor rule).**  At rate bound `3` the floor rule gives the threshold `−2`. -/
theorem rate3_bound :
    DeterminedTrue (histModel (basin 3 false) (BEv false) 0 4) (startLevel 10) (stopAtLeast (-2)) :=
  determined_floor levelPreserved_false (by norm_num) steady10r3 steady10r3_start

/-- **Finding (from formation).**  The stop level is at least `0` because the stop present is formed (interface
`Hist.visits_formed`).  At rate bound `3` over four time units this is stronger than what the rate bound gives. -/
theorem rate3_formation_floor :
    DeterminedTrue (histModel (basin 3 false) (BEv false) 0 4) (startLevel 10) (stopAtLeast 0) :=
  DeterminedTrue.intro steady10r3 trivial steady10r3_start fun h _ _ =>
    (Hist.visits_formed (fun _ _ _ hE => bEv_formed hE) h.hist h.hist.visits_stop).1

/-- **Finding (changed bound, interior).**  At rate bound `3` with start level `10`, every present visited during
`[0, 2]` has level at least `4`. -/
theorem rate3_floor :
    DeterminedTrue (histModel (basin 3 false) (BEv false) 0 4) (startLevel 10) (floorThroughout 2 4) :=
  determined_floor_throughout levelPreserved_false (by norm_num) (by norm_num) steady10r3 steady10r3_start

/-! ## 4c. Changed event premise: `dump` allowed -/

/-- Capacity `20`, closed, level `0`. -/
def c0 : Pres := ⟨20, Mode.closed, 0⟩

theorem c0_formed : Formed c0 := formed_mk Mode.closed (le_refl 0) (by norm_num)

/-- **The dump step**, between actual presents: closed at level `10` to closed at level `0`. -/
theorem dump_step : BEv true BOp.dump c10 c0 := bEv_dump.2 ⟨rfl, c10_formed, rfl⟩

/-- **The event premise fails when `dump` is allowed**: `dump_step` changes the level. -/
theorem not_levelPreserved_true : ¬ LevelPreserved true := fun h =>
  absurd (h BOp.dump c10 c0 dump_step) (by show ¬ ((0 : ℝ) = 10); norm_num)

/-- **Pending.**  In `basin 2 true` the floor rule for "start level `10` determines stop level at least `2`" has
one premise not supplied: level preservation for all operations.  The surviving case is in hand (the witness). -/
def dump_pending :
    Pending (DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4) (startLevel 10) (stopAtLeast 2)) :=
  ⟨LevelPreserved true, stopAtLeast_of_preserved true⟩

theorem dump_pending_missing : dump_pending.Missing = LevelPreserved true := rfl

/-- The missing premise is false, so this rule application cannot be closed. -/
theorem dump_pending_refuted : ¬ dump_pending.Missing := not_levelPreserved_true

/-- The violating history: closed at level `10` on `[0, 1]`, `dump` at `1`, closed at level `0` on `[1, 4]`. -/
def dumpedHist : Hist (basin 2 true) (BEv true) 0 4 c10 c0 :=
  Hist.seg (b := 1) (hold c10) (by norm_num) (hold_adm (by norm_num) true c10_formed 0 1) rfl
    (Hist.evt BOp.dump dump_step
      (Hist.seg (hold c0) (by norm_num) (hold_adm (by norm_num) true c0_formed 1 4) rfl
        (Hist.done 4 c0 c0_formed)))

/-- **The violating witness.** -/
def dumped : Case 2 true := ⟨c10, c0, dumpedHist⟩

theorem dumped_start : startLevel 10 dumped := rfl

theorem dumped_stop : ¬ stopAtLeast 2 dumped := by
  show ¬ ((2 : ℝ) ≤ 0)
  norm_num

theorem dumped_stopLevel : stopLevel 0 dumped := rfl

theorem dumped_ops : dumped.ops = [(1, BOp.dump)] := rfl

/-- The dump step of the violating witness with its actual junction presents: level `10` before, `0` after. -/
theorem dumped_step :
    dumped.hist.Steps 1 BOp.dump c10 c0 ∧ c10.level = 10 ∧ c0.level = 0 :=
  ⟨Hist.steps_seg_iff.2 (Hist.steps_evt_iff.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)), rfl, rfl⟩

theorem dumped_occurs : dumpOccurs dumped := ⟨(1, BOp.dump), List.mem_cons_self, rfl⟩

/-- **Finding.**  In `basin 2 true`, on the record "start level `10`", the question `stopAtLeast 2` is mixed: the
witness of section 1 stops at `6`, the dumped history stops at `0`. -/
theorem dump_mixed : Mixed (histModel (basin 2 true) (BEv true) 0 4) (startLevel 10) (stopAtLeast 2) :=
  Mixed.intro (witness true) dumped trivial (witness_start true) (witness_stop true) trivial dumped_start
    dumped_stop

theorem dump_not_determined :
    ¬ DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4) (startLevel 10) (stopAtLeast 2) :=
  not_determinedTrue_of_counter dumped trivial dumped_start dumped_stop

/-- **The bracket or a dump.**  With no event premise: a case whose start probe reported `L₀` has stop level
within the bracket, or a `dump` occurred in it. -/
theorem bracket_or_dump {ρ : ℝ} {d : Bool} {L₀ : ℝ} (h : Case ρ d) (h0 : startLevel L₀ h) :
    (L₀ - ρ * 4 ≤ h.stop.level ∧ h.stop.level ≤ L₀ + ρ * 4) ∨ dumpOccurs h := by
  rcases hist_within_or_dump h.hist with hw | hd
  · have hs := hw 4 h.stop h.hist.visits_stop
    unfold Within at hs
    rw [show h.start.level = L₀ from h0, sub_zero] at hs
    exact Or.inl hs
  · exact Or.inr hd

/-- **The floor rule without the event premise.**  Premises: a threshold `θ ≤ L₀ − ρ·4`; an observation `o` that
excludes `dump`; one case compatible with `startLevel L₀` and `o`.  Conclusion: on the record
`startLevel L₀` and `o` the question `stopAtLeast θ` is determined true. -/
theorem determined_floor_of_no_dump {ρ : ℝ} {d : Bool} {L₀ θ : ℝ} (hθ : θ ≤ L₀ - ρ * 4) (o : Obs (Case ρ d))
    (hfree : ∀ h, o h → ¬ dumpOccurs h) (h₀ : Case ρ d) (hs : startLevel L₀ h₀) (ho : o h₀) :
    DeterminedTrue (histModel (basin ρ d) (BEv d) 0 4) ((startLevel L₀).and o) (stopAtLeast θ) :=
  DeterminedTrue.intro h₀ trivial ⟨hs, ho⟩ fun h _ hh =>
    (bracket_or_dump h hh.1).elim (fun hb => le_trans hθ hb.1) fun hd => absurd hd (hfree h hh.2)

theorem dump_not_a_switch : BOp.dump ∉ [BOp.openOutlet, BOp.closeOutlet] := by decide

/-- A case whose list of operations (times dropped) is `[openOutlet, closeOutlet]` has no `dump` (interface
`HistCase.occurs_iff_of_logVia`). -/
theorem opsLog_excludes_dump {ρ : ℝ} {d : Bool} (h : Case ρ d)
    (hl : HistCase.logVia Prod.snd [BOp.openOutlet, BOp.closeOutlet] h) : ¬ dumpOccurs h := by
  intro hd
  obtain ⟨b, hb, hQ⟩ :=
    (HistCase.occurs_iff_of_logVia (f := Prod.snd) (Q := fun o : BOp => o = BOp.dump) hl).1 hd
  have hQ' : b = BOp.dump := hQ
  rw [hQ'] at hb
  exact dump_not_a_switch hb

/-- A case with the complete log of the witness has no `dump` (through the interface `logVia_of_log`). -/
theorem log_excludes_dump {ρ : ℝ} {d : Bool} (h : Case ρ d) (hl : HistCase.log witnessLog h) :
    ¬ dumpOccurs h :=
  opsLog_excludes_dump h (HistCase.logVia_of_log Prod.snd hl)

/-- The log of the witness has no `dump` entry. -/
theorem witnessLog_no_dump : ¬ ∃ e : ℝ × BOp, e ∈ witnessLog ∧ e.2 = BOp.dump := by
  rintro ⟨e, he, hd⟩
  have h2 : e.2 ∈ witnessLog.map Prod.snd := List.mem_map.2 ⟨e, he, rfl⟩
  rw [hd] at h2
  exact dump_not_a_switch h2

/-- **Finding (restored by a complete log).**  In `basin 2 true`, on the record "start level `10`" and "the
complete log is `openOutlet` at `1`, `closeOutlet` at `3`", the stop level is at least `2`: determined true. -/
theorem dump_restored_by_log :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4)
      ((startLevel 10).and (HistCase.log witnessLog)) (stopAtLeast 2) :=
  determined_floor_of_no_dump (by norm_num) _ log_excludes_dump (witness true) (witness_start true)
    (witness_ops true)

/-- **Finding (restored by a coarser log).**  The same with the operations logged without their times. -/
theorem dump_restored_by_opsLog :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4)
      ((startLevel 10).and (HistCase.logVia Prod.snd [BOp.openOutlet, BOp.closeOutlet])) (stopAtLeast 2) :=
  determined_floor_of_no_dump (by norm_num) _ opsLog_excludes_dump (witness true) (witness_start true)
    (HistCase.logVia_of_log Prod.snd (witness_ops true))

/-- **Finding (restored by an occurrence observation).**  The same with the interface observation
`HistCase.never`: "no `dump` occurred". -/
theorem dump_restored_by_noDump :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4)
      ((startLevel 10).and (HistCase.never fun _ o => o = BOp.dump)) (stopAtLeast 2) :=
  determined_floor_of_no_dump (by norm_num) _ (fun _ h => h) (witness true) (witness_start true)
    (log_excludes_dump (witness true) (witness_ops true))

/-- **Finding (event question, log rule).**  The complete log of the witness determines `dumpOccurs` false
(interface `determinedFalse_of_log`). -/
theorem dump_excluded_by_log :
    DeterminedFalse (histModel (basin 2 true) (BEv true) 0 4) (HistCase.log witnessLog) dumpOccurs :=
  determinedFalse_of_log (witness true) trivial (witness_ops true) witnessLog_no_dump

/-- **Finding (event question).**  The start reading alone leaves `dumpOccurs` mixed. -/
theorem dump_question_mixed :
    Mixed (histModel (basin 2 true) (BEv true) 0 4) (startLevel 10) dumpOccurs :=
  Mixed.intro dumped (witness true) trivial dumped_start dumped_occurs trivial (witness_start true)
    (log_excludes_dump (witness true) (witness_ops true))

/-- In `basin 2 true`, a case with start level `10` and stop level `0` contains a `dump`. -/
theorem dump_of_levels (h : Case 2 true) (hs : startLevel 10 h) (he : stopLevel 0 h) : dumpOccurs h := by
  rcases bracket_or_dump h hs with hb | hd
  · have h0 : h.stop.level = 0 := he
    have h1 := hb.1
    rw [h0] at h1
    exact absurd h1 (by norm_num)
  · exact hd

/-- **Finding (event question from two level readings).**  In `basin 2 true`, on the record "start level `10`"
and "stop level `0`", a `dump` occurred: determined true. -/
theorem dump_determined_by_levels :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4) ((startLevel 10).and (stopLevel 0)) dumpOccurs :=
  DeterminedTrue.intro dumped trivial ⟨dumped_start, dumped_stopLevel⟩ fun h _ hh => dump_of_levels h hh.1 hh.2

/-! ### Two readings of one instant at an event -/

/-- `dump` at time `0`, then closed at level `0` on `[0, 4]`.  Two presents are visited at time `0`: `c10` before
the step and `c0` after it. -/
def dumpAtZero : Case 2 true :=
  ⟨c10, c0, Hist.evt BOp.dump dump_step
    (Hist.seg (hold c0) (by norm_num) (hold_adm (by norm_num) true c0_formed 0 4) rfl (Hist.done 4 c0 c0_formed))⟩

/-- `dumpAtZero` visits the emptied present at time `0`. -/
theorem dumpAtZero_visits : dumpAtZero.hist.Visits 0 c0 :=
  Hist.visits_evt_iff.2 (Or.inr (Hist.visits_seg_iff.2 (Or.inl ⟨le_refl 0, by norm_num, rfl⟩)))

/-- **A start probe and a sample at the same instant can read different presents.**  In `basin 2 true` the record
"the start probe (stamp `Stamp.at 0`) reported level `10`" together with "a sample at time `0` reads level `0`" is
feasible: `dumpAtZero` is compatible with both.  The start probe reads the first present at the start time; the
sample is compatible with any present visited at that time. -/
theorem two_levels_at_zero :
    Feasible (histModel (basin 2 true) (BEv true) 0 4)
      ((startLevel 10).and (HistCase.sample 0 (fun x : Pres => x.level) id 0)) :=
  Feasible.intro dumpAtZero trivial ⟨rfl, c0, dumpAtZero_visits, rfl⟩

/-! ## 5. Endpoint cases and their connection to history cases -/

/-- **The start probe on endpoint cases**: subject `"basin level"`, stamp `Stamp.at 0`, exact resolution. -/
def endLevelAtStart : Probe (Pres × Pres) String ℝ ℝ ℝ :=
  ⟨"basin level", Stamp.at 0, fun e => e.1.level, id⟩

/-- The start probe on history cases is the endpoint start probe carried along `HistCase.endpoints` (interface
`Probe.comap`): same subject, same stamp, same resolution. -/
theorem levelAtStart_eq_comap (ρ : ℝ) (d : Bool) :
    levelAtStart ρ d = endLevelAtStart.comap fun h : Case ρ d => h.endpoints :=
  rfl

/-- **Observation on endpoint cases**: the start probe reported `r`. -/
def endStartLevel (r : ℝ) : Obs (Pres × Pres) := endLevelAtStart.reports r

/-- **The endpoint question on endpoint cases**: the stop level is at least `θ`. -/
def endStopAtLeast (θ : ℝ) : Pres × Pres → Prop := fun e => θ ≤ e.2.level

/-- **The explicit map** from history cases to endpoint cases sends surviving cases to surviving cases. -/
theorem endpoints_survive {ρ : ℝ} {d : Bool} {r : ℝ} (h : Case ρ d)
    (_ : (histModel (basin ρ d) (BEv d) 0 4).Adm h) (ho : startLevel r h) :
    (endpointModel (basin ρ d) 0 4).Adm h.endpoints ∧ endStartLevel r h.endpoints :=
  ⟨h.endpoints_adm (bEv_event ρ d), ho⟩

/-- The endpoint question pulled back along the map is the endpoint question on history cases. -/
theorem stopAtLeast_eq_pullback {ρ : ℝ} {d : Bool} (θ : ℝ) :
    (stopAtLeast θ : Case ρ d → Prop) = fun h => endStopAtLeast θ h.endpoints :=
  rfl

/-- **Finding on endpoint cases** (inherited `Run.maintains` through `endpoint_bracket`).  In
`endpointModel (basin 2 false) 0 4`, on the record "start level `10`", the stop level is at least `2`:
determined true.  The surviving case is the endpoint pair of the witness. -/
theorem endpoint_determined :
    DeterminedTrue (endpointModel (basin 2 false) 0 4) (endStartLevel 10) (endStopAtLeast 2) :=
  DeterminedTrue.intro (witness false).endpoints ((witness false).endpoints_adm (bEv_event 2 false))
    (witness_start false) fun e he ho => by
      have hb := (endpoint_bracket e he ho).1
      show (2 : ℝ) ≤ e.2.level
      linarith

/-- **From endpoint cases to history cases** (`DeterminedTrue.pull` along `HistCase.endpoints`): the finding
`stopAtLeast_determined`, obtained from the endpoint finding. -/
theorem stopAtLeast_via_endpoints :
    DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4) (startLevel 10) (stopAtLeast 2) :=
  DeterminedTrue.pull (φ' := endStopAtLeast 2) (fun h : Case 2 false => h.endpoints) endpoints_survive
    (witness false) trivial (witness_start false) endpoint_determined

/-- **From history cases to endpoint cases** (`Mixed.push` along `HistCase.endpoints`): with start level `9` the
endpoint question is mixed on endpoint cases too. -/
theorem endpoint_start9_mixed :
    Mixed (endpointModel (basin 2 false) 0 4) (endStartLevel 9) (endStopAtLeast 2) :=
  Mixed.push (φ' := endStopAtLeast 2) (fun h : Case 2 false => h.endpoints) endpoints_survive start9_mixed

/-! ### An interior question is not an endpoint question -/

/-- Holding the opened present at level `10` over `[0, 4]`. -/
def steadyOpen : Case 2 false := holdCase 2 false (by norm_num) o10 o10_formed

/-- Level `10 − 2t` on `[0, 2]`. -/
def dipDown : ℝ → Pres := ramp 20 Mode.opened 10 (-2)

/-- Level `2 + 2t` on `[2, 4]`. -/
def dipUp : ℝ → Pres := ramp 20 Mode.opened 2 2

theorem dipDown_adm : (basin 2 false).L.Adm 0 2 dipDown :=
  ramp_adm (by norm_num) (by norm_num) fun t h0 h2 => ⟨by linarith, by linarith⟩

theorem dipUp_adm : (basin 2 false).L.Adm 2 4 dipUp :=
  ramp_adm (by norm_num) (by norm_num) fun t h2 h4 => ⟨by linarith, by linarith⟩

theorem dipDown_zero : dipDown 0 = o10 := pres_eq (by norm_num)

theorem dipUp_two : dipUp 2 = dipDown 2 := pres_eq (by norm_num)

theorem dipUp_four : dipUp 4 = o10 := pres_eq (by norm_num)

/-- A history with the same endpoint presents as `steadyOpen`: opened throughout, level `10` down to `6` at time
`2` and back to `10` at time `4`. -/
def dip : Case 2 false :=
  ⟨o10, dipUp 4,
    Hist.seg (b := 2) dipDown (by norm_num) dipDown_adm dipDown_zero
      (Hist.seg dipUp (by norm_num) dipUp_adm dipUp_two
        (Hist.done 4 (dipUp 4) (seg_formed dipUp_adm (by norm_num) (le_refl 4))))⟩

theorem steadyOpen_endpoints : steadyOpen.endpoints = (o10, o10) := rfl

theorem dip_endpoints : dip.endpoints = (o10, o10) := congrArg (Prod.mk o10) dipUp_four

/-- `steadyOpen` stays at level at least `8`. -/
theorem steadyOpen_floor : floorThroughout 4 8 steadyOpen := by
  intro τ v _ _ hv
  rw [holdCase_visits _ _ _ hv]
  show (8 : ℝ) ≤ 10
  norm_num

/-- `dip` visits level `6` at time `2`. -/
theorem dip_visits_mid : dip.hist.Visits 2 (dipDown 2) :=
  Hist.visits_seg_iff.2 (Or.inl ⟨by norm_num, le_refl 2, rfl⟩)

/-- `dip` does not stay at level at least `8`. -/
theorem dip_not_floor : ¬ floorThroughout 4 8 dip := fun h =>
  absurd (h 2 (dipDown 2) (by norm_num) (by norm_num) dip_visits_mid)
    (by show ¬ ((8 : ℝ) ≤ 10 + (-2) * 2); norm_num)

/-- **Finding (interior question on an endpoint record).**  On the record "the endpoint pair is `(o10, o10)`" the
interior question "level at least `8` throughout `[0, 4]`" is mixed. -/
theorem interior_mixed_at_endpoints :
    Mixed (histModel (basin 2 false) (BEv false) 0 4)
      (Obs.reading (fun h : Case 2 false => h.endpoints) (o10, o10)) (floorThroughout 4 8) :=
  Mixed.intro steadyOpen dip trivial steadyOpen_endpoints steadyOpen_floor trivial dip_endpoints dip_not_floor

/-- **Finding (endpoint question on the same record).**  On the same record the endpoint question
`stopAtLeast 2` is determined true. -/
theorem endpoint_question_at_endpoints :
    DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4)
      (Obs.reading (fun h : Case 2 false => h.endpoints) (o10, o10)) (stopAtLeast 2) :=
  DeterminedTrue.intro steadyOpen trivial steadyOpen_endpoints fun h _ ho => by
    have hs : h.stop = o10 := congrArg Prod.snd ho
    show (2 : ℝ) ≤ h.stop.level
    rw [hs]
    show (2 : ℝ) ≤ 10
    norm_num

/-- **The endpoint pair does not determine the interior question** on the histories of `basin 2 false` over
`[0, 4]` (interface `Mixed.not_determines`).  So no question on endpoint cases, pulled back along
`HistCase.endpoints`, is this interior question. -/
theorem endpoints_do_not_determine_interior :
    ¬ Cascade.Determination.Determines (histModel (basin 2 false) (BEv false) 0 4).family
      (fun h : Case 2 false => h.endpoints) (floorThroughout 4 8) :=
  interior_mixed_at_endpoints.not_determines

end

end ASIInterp.Dynamics13.Basin
