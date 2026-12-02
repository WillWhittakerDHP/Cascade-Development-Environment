import ASIDyn.Dynamics16.Math.HistDuration
import ASIDyn.Dynamics14.Interp.Furnace

/-!
# ASIDyn.Dynamics16.Interp.Furnace — how long the burner fired, from a timed record

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics16 interpretation.  A declared model; nothing here describes an installed appliance.

## Model

Dynamics12's `fur` and `Ev`, unchanged, through the Dynamics14 actual-history adapter: the model `M` of
`ASIDyn.Dynamics14.Interp.Furnace` (actual histories over `[0, 15]` from `s0`: call on, idle, burner off).  Three
Dynamics14 witnesses are reused (`steady`, `interrupted`, `blip2`); six are new here (`onAtStop`, `flash`, `twice`,
`late`, `relThenFire`, `fireThenRel`).  No warming law and no inference about an appliance.

## Three conditions, one duration

`Demand` (the thermostat calls), `Firing` (the burner fires), `Hot` (the air indication).  Each is a two-valued
field of the present, and each is constant on every segment of `fur` (law S: `segConstB_fur`).  Each has a step
law: the field after an operation is a function of the operation and the field before (`burnerStep`, `callStep`,
`hotStep`; `burner_law`, `call_law`, `hot_law`).  These are the furnished dynamics; the duration is the generic
`Hist.TimeIn` of `Math/HistDuration.lean`, and the computation is its `Hist.timeIn_logScan`.

**`callOff` ends a firing.**  The burner goes off at `shutdown` and at `callOff` (`burnerStep`); `ignite` is the
only operation that turns it on (inherited `burner_on_only_by_ignite`).  In `interrupted` the firing ends by
`callOff` at `6`.

## Results

| history | log | demand | firing | air hot | declaration |
|---|---|---|---|---|---|
| `steady` | attempt 1, ignite 2, shutdown 5 | 15 | 3 | 0 | `steady_times` |
| `interrupted` | attempt 1, ignite 2, callOff 6, callOn 9 | 12 | 4 | 0 | `interrupted_times` |
| `onAtStop` | attempt 1, ignite 2 | — | 13, still on at the stop | — | `onAtStop_firing` |
| `flash` | attempt 4, ignite 4, shutdown 4 | — | 0, though it fired at 4 | — | `flash_firing`, `flash_any_all_differ`, `flash_all_firing` |
| `twice` | two firings, `[2, 4]` and `[8, 11]` | 13 | 5; no run longer than 3 | — | `twice_demand`, `twice_firing`, `twice_longest_run` |
| `blip2` (Dynamics14) | callOff, callOn, callOff, callOn, all at 6 | 15 | — | — | `blip2_demand` |
| `late` | attempt 1, ignite 2, shutdown 6 | — | 4 | — | `late_firing` |

A dash is an amount not stated here.

* **Exact firing time from a record** (`firing_of_log`, `firing_in_M`): on every case of `M` the firing time is the
  log scan of the exact typed log from "burner off".  Order, coverage, the initial burner condition and the stop
  time are the premises; the scan reads nothing else.
* **A reduced monitor suffices** (`monitor_scan`, `firing_of_monitor`): a monitor that records, in order, every
  `ignite`, `shutdown` and `callOff` and nothing else gives the same total.
* **A record that misses `callOff` does not** (`ignShut_mixed`): `onAtStop` and `interrupted` have the same
  `ignite`/`shutdown` record (one `ignite`, at `2`) and fire `13` and `4`, so "fired for at least `5`" is mixed on
  it.  `shutdownOnly_wrong` is the narrower fact that scanning that record gives `13` for `interrupted`.
* **Order at one stamp decides** (`order_mixed`): `relThenFire` and `fireThenRel` have the same four entries at
  time `4` in different orders (and burner-monitor records that are permutations of each other); they fire `11`
  and `0`.  So a record that keeps the stamps and entries but not their order at one stamp is insufficient.
* **Same ignitions, insufficient stop evidence** (`ignitions_mixed`): `steady` and `late` have the same ignition
  record (one `ignite`, at `2`) and fire `3` and `4`.  On "fired for at least `4`" the ignition record is mixed;
  `interrupted` against `steady` gives the same mixed finding with a `callOff` stop.  With the monitor record of
  `late` the question is determined true (`monitor_determinedTrue`), with that of `steady` determined false.
* **Occurrence is not time** (`flash`): the burner is lit at time `4` and fires for time `0`.
* **Recovery from the retained readings** (`demand_from_seen`, `firing_from_seen`): the demand time is read off
  the Dynamics14 retained demand record (key `callKey`) through the `at` window; the firing time needs a key that
  determines the burner (`burnerKey`), since `callKey` does not (`callKey_not_burner`).
* The Dynamics12 finite-sampling results keep their original scope; nothing here restates or uses them.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics16.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace

noncomputable section

/-! ## Conditions, step laws, segment constancy -/

/-- The thermostat calls. -/
abbrev Demand (x : Pres) : Prop := x.call = true
/-- The burner fires. -/
abbrev Firing (x : Pres) : Prop := x.burner = true
/-- The air indication is hot. -/
abbrev Hot (x : Pres) : Prop := x.hot = true

/-- **Burner step law.**  `ignite` turns it on; `shutdown` and `callOff` turn it off; nothing else touches it. -/
def burnerStep : Op → Bool → Bool
  | Op.ignite, _ => true
  | Op.shutdown, _ => false
  | Op.callOff, _ => false
  | _, b => b

/-- Demand step law. -/
def callStep : Op → Bool → Bool
  | Op.callOn, _ => true
  | Op.callOff, _ => false
  | _, b => b

/-- Air indication step law. -/
def hotStep : Op → Bool → Bool
  | Op.reach, _ => true
  | Op.fall, _ => false
  | _, b => b

theorem burner_law : ∀ o u w, Ev o u w → w.burner = burnerStep o u.burner := by
  intro o u w h
  obtain ⟨-, -, rfl⟩ := h
  cases o <;> rfl

theorem call_law : ∀ o u w, Ev o u w → w.call = callStep o u.call := by
  intro o u w h
  obtain ⟨-, -, rfl⟩ := h
  cases o <;> rfl

theorem hot_law : ∀ o u w, Ev o u w → w.hot = hotStep o u.hot := by
  intro o u w h
  obtain ⟨-, -, rfl⟩ := h
  cases o <;> rfl

/-- **Law S, read on any two-valued field**: every channel is constant on every closed segment of `fur`. -/
theorem segConstB_fur (q : Pres → Bool) :
    ∀ {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y), h.SegConstB q
  | _, _, _, _, Hist.done _ _ _ => trivial
  | _, _, _, _, Hist.seg _ _ hp _ rest => ⟨fun _ h1 h2 => congrArg q (seg_const hp h1 h2), segConstB_fur q rest⟩
  | _, _, _, _, Hist.evt _ _ rest => segConstB_fur q rest

/-! ## Exact firing time from a record -/

/-- **Firing time from the exact typed log** and the start burner condition. -/
theorem firing_of_log {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.TimeIn Firing a c (Hist.logScan burnerStep x.burner a c l) :=
  Hist.timeIn_of_log (fun v : Pres => v.burner) burnerStep burner_law h (segConstB_fur _ h) rfl hl

theorem demand_of_log {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.TimeIn Demand a c (Hist.logScan callStep x.call a c l) :=
  Hist.timeIn_of_log (fun v : Pres => v.call) callStep call_law h (segConstB_fur _ h) rfl hl

theorem hot_of_log {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.TimeIn Hot a c (Hist.logScan hotStep x.hot a c l) :=
  Hist.timeIn_of_log (fun v : Pres => v.hot) hotStep hot_law h (segConstB_fur _ h) rfl hl

/-- **On every case of `M`** the firing time is the scan of its exact log from "burner off". -/
theorem firing_in_M (h : RCase) (hadm : M.Adm h) :
    h.hist.TimeIn Firing 0 15 (Hist.logScan burnerStep false 0 15 h.ops) := by
  have hs : h.start = s0 := hadm
  have hb : h.start.burner = false := by rw [hs]; rfl
  have := firing_of_log h.hist (l := h.ops) rfl
  rwa [hb] at this

/-- The operations a burner monitor records. -/
def burnerOp (o : Op) : Bool :=
  match o with
  | Op.ignite => true
  | Op.shutdown => true
  | Op.callOff => true
  | _ => false

/-- **A reduced monitor**: the exact log filtered to `ignite`, `shutdown`, `callOff`, in order, gives the same scan. -/
theorem monitor_scan (β : Bool) (t c : ℝ) (l : List (ℝ × Op)) :
    Hist.logScan burnerStep β t c (l.filter fun e => burnerOp e.2) = Hist.logScan burnerStep β t c l :=
  logScan_filter burnerStep burnerOp (fun o ho β => by cases o <;> first | rfl | exact absurd ho (by decide)) β t c l

/-- The burner-monitor record of a case. -/
def monitor (h : RCase) : List (ℝ × Op) := h.ops.filter fun e => burnerOp e.2

/-- **Firing time from the monitor record alone**, on every case of `M`. -/
theorem firing_of_monitor (h : RCase) (hadm : M.Adm h) {m : List (ℝ × Op)} (hm : monitor h = m) :
    h.hist.TimeIn Firing 0 15 (Hist.logScan burnerStep false 0 15 m) := by
  rw [← hm, monitor, monitor_scan]
  exact firing_in_M h hadm

/-! ## The witnesses -/

/-- Firing from `2` to the stop. -/
def onAtStopHist : Hist fur Ev 0 15 s0 sR :=
  hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
    (hold (b := 2) s1_formed (by norm_num) (Hist.evt Op.ignite ev_ignite
      (hold (b := 15) sR_formed (by norm_num) (Hist.done 15 sR sR_formed)))))

/-- Attempt, ignition and shutdown all at time `4`. -/
def flashHist : Hist fur Ev 0 15 s0 sL :=
  hold (b := 4) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
    (Hist.evt Op.shutdown ev_shutdown (hold (b := 15) sL_formed (by norm_num) (Hist.done 15 sL sL_formed)))))

/-- Two firings, `[2, 4]` ended by `callOff`, and `[8, 11]` ended by `shutdown`. -/
def twiceHist : Hist fur Ev 0 15 s0 sL :=
  hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
    (hold (b := 2) s1_formed (by norm_num) (Hist.evt Op.ignite ev_ignite
      (hold (b := 4) sR_formed (by norm_num) (Hist.evt Op.callOff ev_release_run
        (hold (b := 6) sQ_formed (by norm_num) (Hist.evt Op.callOn ev_restart
          (hold (b := 7) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
            (hold (b := 8) s1_formed (by norm_num) (Hist.evt Op.ignite ev_ignite
              (hold (b := 11) sR_formed (by norm_num) (Hist.evt Op.shutdown ev_shutdown
                (hold (b := 15) sL_formed (by norm_num) (Hist.done 15 sL sL_formed)))))))))))))))

/-- The same ignition as `steady`, shut down at `6` instead of `5`. -/
def lateHist : Hist fur Ev 0 15 s0 sL :=
  hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
    (hold (b := 2) s1_formed (by norm_num) (Hist.evt Op.ignite ev_ignite
      (hold (b := 6) sR_formed (by norm_num) (Hist.evt Op.shutdown ev_shutdown
        (hold (b := 15) sL_formed (by norm_num) (Hist.done 15 sL sL_formed)))))))

def onAtStop : RCase := ⟨s0, sR, onAtStopHist⟩
def flash : RCase := ⟨s0, sL, flashHist⟩
def twice : RCase := ⟨s0, sL, twiceHist⟩
def late : RCase := ⟨s0, sL, lateHist⟩

theorem onAtStop_adm : M.Adm onAtStop := rfl
theorem flash_adm : M.Adm flash := rfl
theorem twice_adm : M.Adm twice := rfl
theorem late_adm : M.Adm late := rfl

theorem onAtStop_ops : onAtStop.ops = [(1, Op.attempt), (2, Op.ignite)] := rfl
theorem flash_ops : flash.ops = [(4, Op.attempt), (4, Op.ignite), (4, Op.shutdown)] := rfl
theorem twice_ops : twice.ops = [(1, Op.attempt), (2, Op.ignite), (4, Op.callOff), (6, Op.callOn), (7, Op.attempt),
    (8, Op.ignite), (11, Op.shutdown)] := rfl
theorem late_ops : late.ops = [(1, Op.attempt), (2, Op.ignite), (6, Op.shutdown)] := rfl

/-! ## The amounts -/

/-- `steady`: demand `15`, firing `3`, air hot `0`. -/
theorem steady_times :
    steady.hist.TimeIn Demand 0 15 15 ∧ steady.hist.TimeIn Firing 0 15 3 ∧ steady.hist.TimeIn Hot 0 15 0 := by
  refine ⟨(demand_of_log steady.hist steady_ops).of_eq ?_, (firing_of_log steady.hist steady_ops).of_eq ?_,
    (hot_of_log steady.hist steady_ops).of_eq ?_⟩ <;>
    norm_num [Hist.logScan, steadyLog, burnerStep, callStep, hotStep, steady, s0]

/-- `interrupted`: demand `12`, firing `4` (ended by `callOff` at `6`), air hot `0`. -/
theorem interrupted_times :
    interrupted.hist.TimeIn Demand 0 15 12 ∧ interrupted.hist.TimeIn Firing 0 15 4 ∧
      interrupted.hist.TimeIn Hot 0 15 0 := by
  refine ⟨(demand_of_log interrupted.hist interrupted_ops).of_eq ?_,
    (firing_of_log interrupted.hist interrupted_ops).of_eq ?_,
    (hot_of_log interrupted.hist interrupted_ops).of_eq ?_⟩ <;>
    norm_num [Hist.logScan, interruptedLog, burnerStep, callStep, hotStep, interrupted, s0]

/-- **Still on at the stop**: the last interval runs to the stop time. -/
theorem onAtStop_firing : onAtStop.hist.TimeIn Firing 0 15 13 :=
  (firing_of_log onAtStop.hist onAtStop_ops).of_eq (by norm_num [Hist.logScan, burnerStep, onAtStop, s0])

/-- **An equal-time on/off triple adds no time.** -/
theorem flash_firing : flash.hist.TimeIn Firing 0 15 0 :=
  (firing_of_log flash.hist flash_ops).of_eq (by norm_num [Hist.logScan, burnerStep, flash, s0])

/-- ... although the burner is lit at an instant: a present visited at `4` fires. -/
theorem flash_fires_at_four : flash.hist.Visits 4 sR :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- **Occurrence is not time**: some visited present fires, and the firing time is `0`. -/
theorem flash_occurs_not_time : (∃ t v, flash.hist.Visits t v ∧ Firing v) ∧ ∀ d, flash.hist.TimeIn Firing 0 15 d → d = 0 :=
  ⟨⟨4, sR, flash_fires_at_four, rfl⟩, fun _ hd => hd.unique flash_firing⟩

/-- **Two separated firings** add up to `5`. -/
theorem twice_firing : twice.hist.TimeIn Firing 0 15 5 :=
  (firing_of_log twice.hist twice_ops).of_eq (by norm_num [Hist.logScan, burnerStep, twice, s0])

theorem late_firing : late.hist.TimeIn Firing 0 15 4 :=
  (firing_of_log late.hist late_ops).of_eq (by norm_num [Hist.logScan, burnerStep, late, s0])

/-- `twice`: demand `13` (the call is released on `[4, 6]`). -/
theorem twice_demand : twice.hist.TimeIn Demand 0 15 13 :=
  (demand_of_log twice.hist twice_ops).of_eq (by norm_num [Hist.logScan, callStep, twice, s0])

/-- **Repeated operations at one stamp add nothing**: `blip2` releases and restores the call twice at time `6`;
the demand time is the whole span. -/
theorem blip2_demand : blip2.hist.TimeIn Demand 0 15 15 :=
  (demand_of_log blip2.hist blip2_ops).of_eq (by norm_num [Hist.logScan, callStep, blipLog, blip2, s0])

/-- **At a stamp the any-side and all-side readings differ**: at `4` some present of `flash` fires and some does
not. -/
theorem flash_any_all_differ : (4 : ℝ) ∈ flash.hist.timesAny Firing ∧ (4 : ℝ) ∉ flash.hist.timesAll Firing :=
  ⟨⟨sR, flash_fires_at_four, rfl⟩, fun h => absurd (h s0 (Or.inl ⟨by norm_num, le_refl 4, rfl⟩)) (by decide)⟩

/-- ... and their durations are equal (generic `Hist.timeIn_all_iff`, coverage `[0, 15]`). -/
theorem flash_all_firing : Dur (flash.hist.timesAll Firing) 0 15 0 :=
  (Hist.timeIn_all_iff flash.hist Firing (le_refl 0) (le_refl 15)).2 flash_firing

/-- Where `twice` fires. -/
theorem twice_firing_times {t : ℝ} (ht : t ∈ twice.hist.timesAny Firing) : (2 ≤ t ∧ t ≤ 4) ∨ (8 ≤ t ∧ t ≤ 11) := by
  obtain ⟨v, hv, hf⟩ := ht
  simp only [twice, twiceHist, hold, Hist.Visits] at hv
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | hv
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | hv
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  rcases hv with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | hv
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | hv
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | hv
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | hv
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  rcases hv with ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | hv
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inr ⟨by norm_num, by norm_num⟩
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)

/-- **A total is not a longest run.**  Every interval inside the firing set of `twice` has length at most `3`,
while the total is `5`. -/
theorem twice_longest_run {u w : ℝ} (hsub : ∀ t, u ≤ t → t ≤ w → t ∈ twice.hist.timesAny Firing) : w - u ≤ 3 := by
  by_contra hlt
  rw [not_le] at hlt
  have hu := twice_firing_times (hsub u (le_refl u) (by linarith))
  have hw := twice_firing_times (hsub w (by linarith) (le_refl w))
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · linarith [hu.1, hw.2]
  · rcases twice_firing_times (hsub 6 (by linarith [hu.2]) (by linarith [hw.1])) with h | h <;> linarith [h.1, h.2]
  · linarith [hu.1, hw.2]
  · linarith [hu.1, hw.2]

/-! ## What a record determines -/

/-- **Question**: the burner fired for at least `τ` over `[0, 15]`. -/
def firedAtLeast (τ : ℝ) (h : RCase) : Prop := AtLeast (h.hist.timesAny Firing) 0 15 τ

/-- On `M` the question is the inequality on the log scan. -/
theorem firedAtLeast_iff (τ : ℝ) (h : RCase) (hadm : M.Adm h) :
    firedAtLeast τ h ↔ τ ≤ Hist.logScan burnerStep false 0 15 h.ops :=
  (firing_in_M h hadm).atLeast_iff

/-- **The ignition record**: the timed `ignite` entries of the log. -/
def ignitions (l : List (ℝ × Op)) : Obs RCase := fun h => h.ops.filter (fun e => decide (e.2 = Op.ignite)) = l

theorem steady_ignitions : ignitions [(2, Op.ignite)] steady := rfl
theorem late_ignitions : ignitions [(2, Op.ignite)] late := rfl
theorem interrupted_ignitions : ignitions [(2, Op.ignite)] interrupted := rfl

theorem steady_not_four : ¬ firedAtLeast 4 steady := fun hq => by
  have := steady_times.2.1.atLeast_iff.1 hq
  linarith

/-- **Same ignition times, insufficient stop evidence: mixed.**  `late` fires `4`, `steady` fires `3`, and both have
one ignition at `2`. -/
theorem ignitions_mixed : Mixed M (ignitions [(2, Op.ignite)]) (firedAtLeast 4) :=
  Mixed.intro late steady late_adm late_ignitions (late_firing.atLeast_iff.2 (le_refl 4)) steady_adm steady_ignitions
    steady_not_four

/-- The same finding with a `callOff` stop: `interrupted` fires `4`. -/
theorem ignitions_mixed_callOff : Mixed M (ignitions [(2, Op.ignite)]) (firedAtLeast 4) :=
  Mixed.intro interrupted steady interrupted_adm interrupted_ignitions
    (interrupted_times.2.1.atLeast_iff.2 (le_refl 4))
    steady_adm steady_ignitions steady_not_four

/-- The monitor-record observation. -/
def monitorIs (m : List (ℝ × Op)) : Obs RCase := fun h => monitor h = m

theorem late_monitor : monitorIs [(2, Op.ignite), (6, Op.shutdown)] late := rfl
theorem steady_monitor : monitorIs [(2, Op.ignite), (5, Op.shutdown)] steady := rfl

/-- **Sufficient stop evidence: determined true.** -/
theorem monitor_determinedTrue : DeterminedTrue M (monitorIs [(2, Op.ignite), (6, Op.shutdown)]) (firedAtLeast 4) :=
  DeterminedTrue.intro late late_adm late_monitor fun h hadm hm =>
    (firing_of_monitor h hadm hm).atLeast_iff.2 (by norm_num [Hist.logScan, burnerStep])

/-- **Sufficient stop evidence: determined false.** -/
theorem monitor_determinedFalse : DeterminedFalse M (monitorIs [(2, Op.ignite), (5, Op.shutdown)]) (firedAtLeast 4) :=
  DeterminedFalse.intro steady steady_adm steady_monitor fun h hadm hm hq => by
    have e := (firing_of_monitor h hadm hm).atLeast_iff.1 hq
    norm_num [Hist.logScan, burnerStep] at e

/-- **A monitor that misses `callOff` is wrong.**  Recording only `ignite` and `shutdown` gives `13` for
`interrupted`, whose firing time is `4`. -/
theorem shutdownOnly_wrong :
    Hist.logScan burnerStep false 0 15
        (interrupted.ops.filter fun e => decide (e.2 = Op.ignite ∨ e.2 = Op.shutdown)) = 13 ∧
      interrupted.hist.TimeIn Firing 0 15 4 := by
  refine ⟨?_, interrupted_times.2.1⟩
  rw [interrupted_ops]
  norm_num [Hist.logScan, interruptedLog, burnerStep]

/-! ## A record without the release, and order at one stamp -/

/-- The `ignite`/`shutdown` record. -/
def ignShut (l : List (ℝ × Op)) : Obs RCase :=
  fun h => h.ops.filter (fun e => decide (e.2 = Op.ignite ∨ e.2 = Op.shutdown)) = l

/-- **A record that misses `callOff` is insufficient**: `onAtStop` fires `13`, `interrupted` fires `4`, and both have
the `ignite`/`shutdown` record `[(2, ignite)]`.  (Adopted from the separated review, `REVIEW_DYN16_A`, probe
`P01`.) -/
theorem ignShut_mixed : Mixed M (ignShut [(2, Op.ignite)]) (firedAtLeast 5) :=
  Mixed.intro onAtStop interrupted onAtStop_adm rfl (onAtStop_firing.atLeast_iff.2 (by norm_num))
    interrupted_adm rfl fun hq => by
      have := interrupted_times.2.1.atLeast_iff.1 hq
      norm_num at this

/-- At time `4`: release and restore the call, then attempt and ignite; firing from `4` to `15`. -/
def relThenFireHist : Hist fur Ev 0 15 s0 sR :=
  hold (b := 4) s0_formed (by norm_num) (Hist.evt Op.callOff ev_release_idle (Hist.evt Op.callOn ev_restart
    (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
      (hold (b := 15) sR_formed (by norm_num) (Hist.done 15 sR sR_formed))))))

/-- At time `4`: attempt and ignite, then release and restore the call; never firing for positive time. -/
def fireThenRelHist : Hist fur Ev 0 15 s0 s0 :=
  hold (b := 4) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
    (Hist.evt Op.callOff ev_release_run (Hist.evt Op.callOn ev_restart
      (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed))))))

def relThenFire : RCase := ⟨s0, sR, relThenFireHist⟩
def fireThenRel : RCase := ⟨s0, s0, fireThenRelHist⟩

theorem relThenFire_adm : M.Adm relThenFire := rfl
theorem fireThenRel_adm : M.Adm fireThenRel := rfl

theorem relThenFire_ops :
    relThenFire.ops = [(4, Op.callOff), (4, Op.callOn), (4, Op.attempt), (4, Op.ignite)] := rfl
theorem fireThenRel_ops :
    fireThenRel.ops = [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)] := rfl

theorem relThenFire_firing : relThenFire.hist.TimeIn Firing 0 15 11 :=
  (firing_of_log relThenFire.hist relThenFire_ops).of_eq (by norm_num [Hist.logScan, burnerStep, relThenFire, s0])

theorem fireThenRel_firing : fireThenRel.hist.TimeIn Firing 0 15 0 :=
  (firing_of_log fireThenRel.hist fireThenRel_ops).of_eq (by norm_num [Hist.logScan, burnerStep, fireThenRel, s0])

/-- The timed log up to order. -/
def logUpToOrder (l : List (ℝ × Op)) : Obs RCase := fun h => h.ops.Perm l

/-- **Same timed entries, all at one stamp, different order: mixed.**  (Adopted from the separated review,
`REVIEW_DYN16_A`, probe `P02`.) -/
theorem order_mixed :
    Mixed M (logUpToOrder [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)]) (firedAtLeast 1) := by
  refine Mixed.intro relThenFire fireThenRel relThenFire_adm ?_ (relThenFire_firing.atLeast_iff.2 (by norm_num))
    fireThenRel_adm ?_ ?_
  · show relThenFire.ops.Perm _
    rw [relThenFire_ops]
    exact List.perm_append_comm (l₁ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])
      (l₂ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
  · show fireThenRel.ops.Perm _
    rw [fireThenRel_ops]
  · intro hq
    have := fireThenRel_firing.atLeast_iff.1 hq
    norm_num at this

/-- The two burner-monitor records are permutations of each other. -/
theorem order_monitor_perm : (monitor relThenFire).Perm (monitor fireThenRel) := by
  show (relThenFire.ops.filter _).Perm (fireThenRel.ops.filter _)
  rw [relThenFire_ops, fireThenRel_ops]
  show [((4 : ℝ), Op.callOff), (4, Op.ignite)].Perm [((4 : ℝ), Op.ignite), (4, Op.callOff)]
  exact List.Perm.swap _ _ _

/-! ## Recovery from the retained demand readings -/

/-- **The demand time is read off the retained demand record** (Dynamics14 key `callKey`), at the same window. -/
theorem demand_from_seen (h : RCase) {s e d : ℝ} :
    h.hist.TimeIn Demand s e d ↔ Dur ((h.hist.retained callKey).timesSeen (fun k => k = true)) s e d :=
  Hist.timeIn_iff_seen (Q := fun k => k = true) callKey h.hist fun _ => Iff.rfl

/-- **The firing time is read off a retained burner record.**  The Dynamics14 key `callKey` does not determine the
burner (`callKey sR = callKey s0`); at the key `burnerKey` it does. -/
def burnerKey (x : Pres) : Bool := x.burner

theorem firing_from_seen (h : RCase) {s e d : ℝ} :
    h.hist.TimeIn Firing s e d ↔ Dur ((h.hist.retained burnerKey).timesSeen (fun k => k = true)) s e d :=
  Hist.timeIn_iff_seen (Q := fun k => k = true) burnerKey h.hist fun _ => Iff.rfl

theorem callKey_not_burner : callKey sR = callKey s0 ∧ sR.burner ≠ s0.burner := ⟨rfl, by decide⟩

theorem interrupted_demand_seen : Dur ((interrupted.hist.retained callKey).timesSeen (fun k => k = true)) 0 15 12 :=
  (demand_from_seen interrupted).1 interrupted_times.1

end

end ASIInterp.Dynamics16.Furnace
