import ASIDyn.Dynamics14.Math.Observe
import ASIDyn.Dynamics12.Interp.FurnaceWitness
import ASIDyn.Dynamics13.Interp.Furnace

/-!
# ASIDyn.Dynamics14.Interp.Furnace — a call that can be released and restarted: final reading against "throughout"

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 interpretation.  A declared model; nothing here describes an installed appliance.

## Which model

* **The model under test.**  The declared dynamics `fur` and typed steps `Ev` of the provisional
  `ASIDyn.Dynamics12.Interp.FurnaceModel`, unchanged, bounded here to the actual histories over `[0, 15]` that
  start at the declared present `s0` (call on, controller idle, burner off).  That model already has the two
  operations this test needs: `callOff` (the thermostat releases the call; the controller goes to idle and the
  burner goes off) and `callOn` (the thermostat calls again).  Segments are constant; every change is a typed
  operation at an instant.  No new furnace law is declared here.  "Bounded" means the span and the start are
  fixed; the number of operations is not bounded, at one instant or in all.  Dynamics12 read that model through
  words at the identity key; here its actual histories are Dynamics13 `Hist`s, read through selectors.  So
  Dynamics12 is the model under test in this file, not a comparison: none of its statements (ever fired, the
  finite sampling results, the instantaneous firing qualifications) is restated, extended or used, and they keep
  their original scope.
* **Control: Dynamics13.**  `ASIDyn.Dynamics13.Interp.Furnace` has `release` and no restart.  There the final call
  reading determines the call throughout (`control_no_restart`).  That finding is a new statement about the
  Dynamics13 model, derived from its `callThroughout_iff_callAtStop`; nothing in Dynamics13 is changed.

No duration claim, heating law or inference about an actual appliance is made.  The air indication of the model is
not read.  The blower is used in three witnesses only (`ordA`, `ordB`, `outY`), as an operation that touches
neither channel.

## Channels and key

`chan`: subject `thermostat` reads the demand, a `Bool`; subject `burner` reads a `Flame` (`out`, `lit`).  The two
value types differ, so a demand reading cannot be passed where a burner reading is expected.  The retained key is
`callKey`, the demand alone.

## Results (model `M`: histories of `fur` over `[0, 15]` from `s0`)

Question `callThroughout`: the demand reads `true` at every present visited in `[0, 15]`.  The window `span 0 15`
is occupied on every case (`span_occupied`).

| record | finding for `callThroughout` | declaration |
|---|---|---|
| the final demand reads `true` | mixed | `final_call_mixed` |
| a demand reading `false` at time `7` | determined false | `off_at_seven_determinedFalse` |
| a demand reading `true` at time `7`, and every demand reading at `7` is `true` | mixed | `on_at_seven_mixed` |
| the exact log of `steady` | determined true | `steadyLog_determinedTrue` |
| the exact log of `interrupted` | determined false | `interruptedLog_determinedFalse` |
| the exact log of `blip` | determined false | `blipLog_determinedFalse` |

`steady` and `interrupted` are admissible, both end with the demand on (`steady_final`, `interrupted_final`), and
answer the question differently (`steady_through`, `interrupted_not_through`).  `final_call_mixed_on_readings`: the
same mixed finding on the family of retained demand readings.  The record and the question consult no history; the
family is still the image of the admissible histories.  The interruption has positive length, `[6, 9]`; at the named
interior time `7` every demand reading of `interrupted` is `false` (`interrupted_demand_at_seven`) and every demand
reading of `steady` is `true` (`steady_demand_at_seven`).  For `interrupted` there is no side to choose: its log has
no entry at `7`, so on every case for which that log is complete each channel has at most one reading there
(`one_reading_at_seven`).  The same holds for `steady` from its own log, by the same generic theorem
(`HistCase.reading_unique_of_complete`); that instance is not stated here.  On cases that start with the demand on,
"demand on throughout" is exactly "no `callOff` occurred" (`callThroughout_iff_no_release`).

## Two channels on one history

`interrupted_two_channels`: on `interrupted`, at time `3` the demand reads `true` and the burner `lit`; at `7` the
demand `false` and the burner `out`; at `12` the demand `true` and the burner `out`.  The demand being on is not the
burner being lit.

## Equal-time sides (`blip`: `callOff` and `callOn` both at time `6`)

`blip_sides_exact`: the demand reads exactly `true` before occurrence `0`, exactly `false` after it, exactly `false`
before occurrence `1`, exactly `true` after it.  `blip_at_six`: an any-visit reading at time `6` gets `true` and
gets `false`.  `blip_elsewhere`: at every other time it gets only `true`.  So no sample away from `6` detects the
interruption, and a sample at `6` is compatible with either value; the exact log settles it
(`blipLog_determinedFalse`).  `blip_sees_sides`: the retained demand record recovers the four side-specific
readings.

## What needs more than the readings, inside `M`

* **Number of occurrences.**  `unsided_readings_do_not_settle_occurrences`: `blip` and `blip2` (the same two
  operations done twice at time `6`) have the same start, stop and visits, hence the same readings on both
  channels through every window that names no occurrence; `blip2` has a third occurrence and `blip` has not.
  `blip2_repeated_stamp`: in `blip2` occurrences `0` and `2` have the same stamp and operation; the position tells
  them apart.  `sound_complete_not_exact`: `blipLog` is a sound and complete log of both, and exact for `blip`
  only; on that record the existence of a third occurrence is mixed.
* **Order.**  `order_pair`: `ordA` (`blowerOff` then `attempt` at time `1`) and `ordB` (`attempt` then `blowerOff`
  at time `1`) have the same reading on both channels through ALL SIX windows, the sided ones included, and the
  same retained demand readings; their logs are in opposite order.
* **A subject outside the key.**  `hidden_burner_in_M`: `litX` and `outY` have the same retained demand readings
  through all six windows; the burner reads `lit` at time `3` in one and not in the other.
  `burner_hidden_at_call_key`: over all starts (outside `M`), two histories with the same retained demand RECORD
  and different burner readings.
* **The record is finer than the readings, and in `M` it is complete.**  `record_finer_than_readings`: `idleHeld`
  and `splitHeld` (the same held present, as one segment and as two) have the same retained demand readings and
  different retained demand records.  `M_word_determines_visits`: in `M` equal retained words, at any key, give
  equal visits; so `burner_read_off_record_in_M`: in `M` the burner reading at every time is the same on two cases
  with the same retained demand record.  The burner is hidden from the demand READINGS and not from the demand
  RECORD: segments are constant, operations are functions (`post`), the start is declared, and the word keeps the
  operations with their times.

(`order_pair`, `hidden_burner_in_M`, `sound_complete_not_exact`, `blip_sides_exact`, `record_finer_than_readings`,
`M_word_determines_visits`, `burner_read_off_record_in_M` and `final_call_mixed_on_readings` are adopted from the
separated review, `REVIEW_DYN14_A` and its delta check, probes `P03`, `P06`, `P07`, `P09`, `Q21`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics14.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Inquiry
open ASIInterp.Dynamics.Furnace

noncomputable section

/-! ## Channels and key -/

/-- What is read. -/
inductive Subject : Type
  | thermostat
  | burner
  deriving DecidableEq

/-- The burner state as its own type. -/
inductive Flame : Type
  | out
  | lit
  deriving DecidableEq

/-- The value type of each subject. -/
abbrev Val : Subject → Type
  | Subject.thermostat => Bool
  | Subject.burner => Flame

/-- The burner state of a present. -/
def flame (x : Pres) : Flame :=
  match x.burner with
  | true => Flame.lit
  | false => Flame.out

/-- The readout of each subject. -/
abbrev read : (sub : Subject) → Pres → Val sub
  | Subject.thermostat, x => x.call
  | Subject.burner, x => flame x

/-- **The channels.** -/
abbrev chan : Channels Subject Pres := ⟨Val, read⟩

/-- The thermostat demand through a window. -/
abbrev demandAt (w : Window ℝ) : Selector Subject ℝ := ⟨Subject.thermostat, w⟩

/-- The burner state through a window. -/
abbrev burnerAt (w : Window ℝ) : Selector Subject ℝ := ⟨Subject.burner, w⟩

/-- **The retained key**: the demand alone. -/
def callKey (x : Pres) : Bool := x.call

/-! ## Cases, model, record, question -/

/-- The cases: actual histories of the Dynamics12 dynamics over `[0, 15]`. -/
abbrev RCase : Type := HistCase fur Ev (0 : ℝ) 15

/-- **The model**: those that start at `s0` (call on, idle, burner off). -/
def M : Model RCase := histModelFrom fur Ev 0 15 (fun x => x = s0)

/-- **Record**: the final demand reads `true`. -/
def finalCall : Obs RCase := HistCase.reports chan (demandAt Window.last) true

/-- **Question**: the demand reads `true` at every present visited during `[0, 15]`. -/
def callThroughout : RCase → Prop :=
  HistCase.readsOnly chan (demandAt (Window.span 0 15)) (fun b : Bool => b = true)

theorem callThroughout_iff (h : RCase) :
    callThroughout h ↔ HistCase.throughout 0 15 (fun v : Pres => v.call = true) h :=
  (HistCase.throughout_iff_readsOnly chan Subject.thermostat 0 15 (fun b : Bool => b = true) h).symm

/-- The window of the question is occupied on every case. -/
theorem span_occupied (h : RCase) : HistCase.occupies (Window.span 0 15) h := HistCase.occupies_span_whole h

/-- The retained demand record shows exactly the demand readings, through every window. -/
theorem sees_call_iff (h : RCase) (w : Window ℝ) (k : Bool) :
    (h.hist.retained callKey).Sees w k ↔ h.Reading chan (demandAt w) k :=
  Hist.sees_retained_iff callKey h.hist w k

/-! ## The demand and the `callOff` operation -/

/-- Every operation other than `callOff` leaves a demand that is on, on. -/
theorem call_kept {o : Op} {x z : Pres} (hE : Ev o x z) (ho : o ≠ Op.callOff) (hx : x.call = true) :
    z.call = true := by
  rw [hE.2.2]
  cases o
  case callOff => exact absurd rfl ho
  case callOn => rfl
  all_goals exact hx

/-- After `callOff` the demand is off. -/
theorem callOff_off {x z : Pres} (hE : Ev Op.callOff x z) : z.call = false := congrArg Pres.call hE.2.2

/-- A case that starts with the demand on and has no `callOff` has the demand on throughout (Dynamics13
`Hist.visits_inv_or_occurs`). -/
theorem callThroughout_of_no_release (h : RCase) (h0 : h.start.call = true)
    (hn : ¬ h.occurs fun _ o => o = Op.callOff) : callThroughout h := by
  rw [callThroughout_iff]
  intro τ v _ _ hv
  rcases Hist.visits_inv_or_occurs (Inv := fun (_ : ℝ) (v : Pres) => v.call = true) (P := fun o => o = Op.callOff)
      (fun _ hp hI t h1 h2 => (congrArg Pres.call (seg_const hp h1 h2)).trans hI)
      (fun hE hP hI => call_kept hE hP hI) h.hist h0 with hall | hocc
  · exact hall τ v hv
  · exact absurd hocc hn

/-- A case in which `callOff` occurred does not have the demand on throughout: the present after that step is
visited at the step's time (Dynamics13 `Hist.steps_visits`). -/
theorem not_callThroughout_of_release (h : RCase) (hocc : h.occurs fun _ o => o = Op.callOff) :
    ¬ callThroughout h := by
  intro hc
  obtain ⟨t, o, u, w, hs, ho⟩ := HistCase.occurs_iff_steps.1 hocc
  have ho' : o = Op.callOff := ho
  rw [ho'] at hs
  have hw : w.call = false := callOff_off (Hist.steps_ev h.hist hs)
  have hv := (Hist.steps_visits h.hist hs).2
  have ht := Hist.visits_time h.hist hv
  have hon : w.call = true := (callThroughout_iff h).1 hc t w ht.1 ht.2 hv
  exact Bool.false_ne_true (hw.symm.trans hon)

/-- **On cases that start with the demand on, "demand on throughout" is "no `callOff` occurred".** -/
theorem callThroughout_iff_no_release (h : RCase) (h0 : h.start.call = true) :
    callThroughout h ↔ ¬ h.occurs fun _ o => o = Op.callOff :=
  ⟨fun hc hocc => not_callThroughout_of_release h hocc hc, callThroughout_of_no_release h h0⟩

/-! ## Presents, steps and histories -/

/-- Call off, idle, burner off: the present after a release. -/
def sQ : Pres := ⟨false, Ctrl.idle, false, true, false⟩

theorem sQ_formed : Formed sQ := by decide

/-- Release while the burner fires: the burner goes off with the call. -/
theorem ev_release_run : Ev Op.callOff sR sQ := ⟨sR_formed, rfl, rfl⟩

/-- Release while idle. -/
theorem ev_release_idle : Ev Op.callOff s0 sQ := ⟨s0_formed, rfl, rfl⟩

/-- Restart: the thermostat calls again. -/
theorem ev_restart : Ev Op.callOn sQ s0 := ⟨sQ_formed, rfl, rfl⟩

/-- Hold a formed present over `[a, b]`, then continue. -/
def hold {a b c : ℝ} {x y : Pres} (hx : Formed x) (hab : a ≤ b) (tail : Hist fur Ev b c x y) : Hist fur Ev a c x y :=
  Hist.seg (fun _ => x) hab (persist hx a b) rfl tail

/-- **No interruption.**  Idle on `[0, 1]`, `attempt` at `1`, `ignite` at `2`, firing on `[2, 5]`, `shutdown` at
`5`, lockout to `15`.  The demand is on throughout. -/
def steadyHist : Hist fur Ev 0 15 s0 sL :=
  hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
    (hold (b := 2) s1_formed (by norm_num) (Hist.evt Op.ignite ev_ignite
      (hold (b := 5) sR_formed (by norm_num) (Hist.evt Op.shutdown ev_shutdown
        (hold (b := 15) sL_formed (by norm_num) (Hist.done 15 sL sL_formed)))))))

/-- **An interruption of positive length.**  Idle on `[0, 1]`, `attempt` at `1`, `ignite` at `2`, firing on
`[2, 6]`, `callOff` at `6`, demand off on `[6, 9]`, `callOn` at `9`, idle with the demand on to `15`. -/
def interruptedHist : Hist fur Ev 0 15 s0 s0 :=
  hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
    (hold (b := 2) s1_formed (by norm_num) (Hist.evt Op.ignite ev_ignite
      (hold (b := 6) sR_formed (by norm_num) (Hist.evt Op.callOff ev_release_run
        (hold (b := 9) sQ_formed (by norm_num) (Hist.evt Op.callOn ev_restart
          (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed)))))))))

/-- **An interruption of zero length.**  `callOff` and `callOn` both at time `6`. -/
def blipHist : Hist fur Ev 0 15 s0 s0 :=
  hold (b := 6) s0_formed (by norm_num) (Hist.evt Op.callOff ev_release_idle (Hist.evt Op.callOn ev_restart
    (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed))))

/-- The same two operations done twice at time `6`. -/
def blip2Hist : Hist fur Ev 0 15 s0 s0 :=
  hold (b := 6) s0_formed (by norm_num) (Hist.evt Op.callOff ev_release_idle (Hist.evt Op.callOn ev_restart
    (Hist.evt Op.callOff ev_release_idle (Hist.evt Op.callOn ev_restart
      (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed))))))

def steady : RCase := ⟨s0, sL, steadyHist⟩
def interrupted : RCase := ⟨s0, s0, interruptedHist⟩
def blip : RCase := ⟨s0, s0, blipHist⟩
def blip2 : RCase := ⟨s0, s0, blip2Hist⟩

theorem steady_adm : M.Adm steady := rfl
theorem interrupted_adm : M.Adm interrupted := rfl
theorem blip_adm : M.Adm blip := rfl
theorem blip2_adm : M.Adm blip2 := rfl

def steadyLog : List (ℝ × Op) := [(1, Op.attempt), (2, Op.ignite), (5, Op.shutdown)]
def interruptedLog : List (ℝ × Op) := [(1, Op.attempt), (2, Op.ignite), (6, Op.callOff), (9, Op.callOn)]
def blipLog : List (ℝ × Op) := [(6, Op.callOff), (6, Op.callOn)]

theorem steady_ops : steady.ops = steadyLog := rfl
theorem interrupted_ops : interrupted.ops = interruptedLog := rfl
theorem blip_ops : blip.ops = blipLog := rfl
theorem blip2_ops : blip2.ops = blipLog ++ blipLog := rfl

/-- The presents `steady` visits. -/
theorem steady_visits_iff (t : ℝ) (v : Pres) :
    steady.hist.Visits t v ↔
      (0 ≤ t ∧ t ≤ 1 ∧ v = s0) ∨ (t = 1 ∧ v = s0) ∨ (1 ≤ t ∧ t ≤ 2 ∧ v = s1) ∨ (t = 2 ∧ v = s1) ∨
        (2 ≤ t ∧ t ≤ 5 ∧ v = sR) ∨ (t = 5 ∧ v = sR) ∨ (5 ≤ t ∧ t ≤ 15 ∧ v = sL) ∨ (t = 15 ∧ v = sL) :=
  Iff.rfl

/-- The presents `interrupted` visits. -/
theorem interrupted_visits_iff (t : ℝ) (v : Pres) :
    interrupted.hist.Visits t v ↔
      (0 ≤ t ∧ t ≤ 1 ∧ v = s0) ∨ (t = 1 ∧ v = s0) ∨ (1 ≤ t ∧ t ≤ 2 ∧ v = s1) ∨ (t = 2 ∧ v = s1) ∨
        (2 ≤ t ∧ t ≤ 6 ∧ v = sR) ∨ (t = 6 ∧ v = sR) ∨ (6 ≤ t ∧ t ≤ 9 ∧ v = sQ) ∨ (t = 9 ∧ v = sQ) ∨
        (9 ≤ t ∧ t ≤ 15 ∧ v = s0) ∨ (t = 15 ∧ v = s0) :=
  Iff.rfl

/-- The presents `blip` visits. -/
theorem blip_visits_iff (t : ℝ) (v : Pres) :
    blip.hist.Visits t v ↔
      (0 ≤ t ∧ t ≤ 6 ∧ v = s0) ∨ (t = 6 ∧ v = s0) ∨ (t = 6 ∧ v = sQ) ∨ (6 ≤ t ∧ t ≤ 15 ∧ v = s0) ∨
        (t = 15 ∧ v = s0) :=
  Iff.rfl

/-- The presents `blip2` visits. -/
theorem blip2_visits_iff (t : ℝ) (v : Pres) :
    blip2.hist.Visits t v ↔
      (0 ≤ t ∧ t ≤ 6 ∧ v = s0) ∨ (t = 6 ∧ v = s0) ∨ (t = 6 ∧ v = sQ) ∨ (t = 6 ∧ v = s0) ∨ (t = 6 ∧ v = sQ) ∨
        (6 ≤ t ∧ t ≤ 15 ∧ v = s0) ∨ (t = 15 ∧ v = s0) :=
  Iff.rfl

/-! ## The final reading against "throughout" -/

theorem op_not_callOff_of_mem_steadyLog : Op.callOff ∉ [Op.attempt, Op.ignite, Op.shutdown] := by decide

theorem steadyLog_no_release : ¬ ∃ e : ℝ × Op, e ∈ steadyLog ∧ e.2 = Op.callOff := by
  rintro ⟨e, he, hd⟩
  have h2 : e.2 ∈ steadyLog.map Prod.snd := List.mem_map.2 ⟨e, he, rfl⟩
  rw [hd] at h2
  exact op_not_callOff_of_mem_steadyLog h2

theorem steady_final : finalCall steady := ⟨sL, rfl, rfl⟩

theorem interrupted_final : finalCall interrupted := ⟨s0, rfl, rfl⟩

/-- `steady` has the demand on throughout: it has no `callOff`. -/
theorem steady_through : callThroughout steady :=
  callThroughout_of_no_release steady rfl fun hocc =>
    steadyLog_no_release ((HistCase.occurs_iff_of_log steady_ops).1 hocc)

/-- `interrupted` visits the released present at the named interior time `7`. -/
theorem interrupted_visits_seven : interrupted.hist.Visits 7 sQ :=
  (interrupted_visits_iff 7 sQ).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)))))))

theorem interrupted_off_at_seven : HistCase.reports chan (demandAt (Window.at 7)) false interrupted :=
  ⟨sQ, interrupted_visits_seven, rfl⟩

/-- `interrupted` does not have the demand on throughout: checked at time `7`. -/
theorem interrupted_not_through : ¬ callThroughout interrupted := fun hc => by
  have hon : sQ.call = true :=
    (callThroughout_iff interrupted).1 hc 7 sQ (by norm_num) (by norm_num) interrupted_visits_seven
  exact Bool.false_ne_true hon

/-- **Finding.**  The final demand reading leaves "demand on throughout" mixed: `steady` and `interrupted` both
end with the demand on. -/
theorem final_call_mixed : Mixed M finalCall callThroughout :=
  Mixed.intro steady interrupted steady_adm steady_final steady_through interrupted_adm interrupted_final
    interrupted_not_through

/-- The same two histories in the retained demand record: both show `true` through the `last` window. -/
theorem final_call_same_retained :
    (steady.hist.retained callKey).Sees Window.last true ∧ (interrupted.hist.retained callKey).Sees Window.last true :=
  ⟨(sees_call_iff steady Window.last true).2 steady_final,
    (sees_call_iff interrupted Window.last true).2 interrupted_final⟩

/-- **The same finding, computed on the retained demand readings alone** (generic `finding_seen_iff`): on the
family of retained demand readings of the admissible cases, the record "the `last` window shows `true`" leaves
"every value shown through `span 0 15` is `true`" mixed.  (Adopted from the delta check of the separated review,
probe `Q21`.) -/
theorem final_call_mixed_on_readings :
    Mixed (M.image (HistCase.seen callKey)) (fun σ => σ Window.last true)
      (fun σ => ∀ k, σ (Window.span 0 15) k → k = true) := by
  rw [← finding_mixed_iff, finding_seen_iff, finding_mixed_iff]
  refine Mixed.intro steady interrupted steady_adm ((sees_call_iff steady _ _).2 steady_final) ?_ interrupted_adm
    ((sees_call_iff interrupted _ _).2 interrupted_final) ?_
  · intro k hk
    exact steady_through k ((sees_call_iff steady _ k).1 hk)
  · intro hall
    exact interrupted_not_through fun k hk => hall k ((sees_call_iff interrupted _ k).2 hk)

/-- **Control (Dynamics13 furnace, no restart).**  In that model the final call reading determines the call
throughout.  A new statement about the Dynamics13 model, derived here from its `callThroughout_iff_callAtStop`. -/
theorem control_no_restart :
    DeterminedTrue ASIInterp.Dynamics13.Furnace.M ASIInterp.Dynamics13.Furnace.callAtStop
      ASIInterp.Dynamics13.Furnace.callThroughout :=
  DeterminedTrue.intro ASIInterp.Dynamics13.Furnace.failed ASIInterp.Dynamics13.Furnace.failed_adm
    (ASIInterp.Dynamics13.Furnace.callAtStop_of_callThroughout ASIInterp.Dynamics13.Furnace.failed_call)
    fun _ hadm hs => (ASIInterp.Dynamics13.Furnace.callThroughout_iff_callAtStop hadm).2 hs

/-! ## A reading at the named time -/

/-- **At time `7` every demand reading of `interrupted` is `false`.**  One present is visited there; there is no
side to choose. -/
theorem interrupted_demand_at_seven (r : Bool) :
    interrupted.Reading chan (demandAt (Window.at 7)) r ↔ r = false := by
  constructor
  · rintro ⟨v, hv, e⟩
    rcases (interrupted_visits_iff 7 v).1 hv with
      ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, hv⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩
    all_goals first
      | exact absurd h (by norm_num)
      | (rw [hv] at e; exact e.symm)
  · intro e
    exact ⟨sQ, interrupted_visits_seven, e.symm⟩

/-- The log of `interrupted` has no entry at time `7`. -/
theorem interruptedLog_no_seven : ∀ e : ℝ × Op, e ∈ interruptedLog → e.1 ≠ 7 := by
  intro e he
  simp only [interruptedLog, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> norm_num

/-- **Why there is no side to choose at time `7`.**  On every case for which the log of `interrupted` is complete,
each channel has at most one reading at time `7`: the log has no entry there (generic
`HistCase.reading_unique_of_complete`). -/
theorem one_reading_at_seven (h : RCase) (hc : HistCase.logComplete interruptedLog h) (sub : Subject)
    {r r' : chan.Val sub} (hr : h.Reading chan ⟨sub, Window.at 7⟩ r) (hr' : h.Reading chan ⟨sub, Window.at 7⟩ r') :
    r = r' :=
  HistCase.reading_unique_of_complete chan hc interruptedLog_no_seven sub hr hr'

/-- `steady` visits the lockout present at time `7`. -/
theorem steady_visits_seven : steady.hist.Visits 7 sL :=
  (steady_visits_iff 7 sL).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)))))))

/-- **At time `7` every demand reading of `steady` is `true`.** -/
theorem steady_demand_at_seven (r : Bool) : steady.Reading chan (demandAt (Window.at 7)) r ↔ r = true := by
  constructor
  · rintro ⟨v, hv, e⟩
    rcases (steady_visits_iff 7 v).1 hv with
      ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, hv⟩ | ⟨h, -⟩
    all_goals first
      | exact absurd h (by norm_num)
      | (rw [hv] at e; exact e.symm)
  · intro e
    exact ⟨sL, steady_visits_seven, e.symm⟩

/-- **Finding (a reading at the named time discriminates).**  A demand reading `false` at time `7` determines
"demand on throughout" false, in the same model. -/
theorem off_at_seven_determinedFalse :
    DeterminedFalse M (HistCase.reports chan (demandAt (Window.at 7)) false) callThroughout :=
  DeterminedFalse.intro interrupted interrupted_adm interrupted_off_at_seven fun h _ ⟨v, hv, e⟩ hc => by
    have hon : v.call = true := (callThroughout_iff h).1 hc 7 v (by norm_num) (by norm_num) hv
    have hoff : v.call = false := e
    exact Bool.false_ne_true (hoff.symm.trans hon)

/-- At time `7` the zero-length interruption is over: `blip` visits only `s0` there. -/
theorem blip_demand_at_seven (r : Bool) : blip.Reading chan (demandAt (Window.at 7)) r ↔ r = true := by
  constructor
  · rintro ⟨v, hv, e⟩
    rcases (blip_visits_iff 7 v).1 hv with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hv⟩ | ⟨h, -⟩
    all_goals first
      | exact absurd h (by norm_num)
      | (rw [hv] at e; exact e.symm)
  · intro e
    exact ⟨s0, (blip_visits_iff 7 s0).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)))),
      e.symm⟩

theorem blip_released : blip.occurs fun _ o => o = Op.callOff := ⟨(6, Op.callOff), List.mem_cons_self, rfl⟩

theorem blip_not_through : ¬ callThroughout blip := not_callThroughout_of_release blip blip_released

/-- **Finding (a `true` reading at the named time does not settle it).**  On the record "a demand reading at time
`7` is `true`, and every demand reading at time `7` is `true`" the question is still mixed: `steady` and `blip`. -/
theorem on_at_seven_mixed :
    Mixed M
      ((HistCase.reports chan (demandAt (Window.at 7)) true).and
        (HistCase.readsOnly chan (demandAt (Window.at 7)) (fun b : Bool => b = true)))
      callThroughout :=
  Mixed.intro steady blip steady_adm
    ⟨(steady_demand_at_seven true).2 rfl, fun r hr => (steady_demand_at_seven r).1 hr⟩ steady_through blip_adm
    ⟨(blip_demand_at_seven true).2 rfl, fun r hr => (blip_demand_at_seven r).1 hr⟩ blip_not_through

/-! ## An exact typed log -/

/-- **Finding.**  The exact log of `steady` determines "demand on throughout" true. -/
theorem steadyLog_determinedTrue : DeterminedTrue M (HistCase.log steadyLog) callThroughout :=
  DeterminedTrue.intro steady steady_adm steady_ops fun h hadm hl =>
    callThroughout_of_no_release h (by rw [show h.start = s0 from hadm]; rfl) fun hocc =>
      steadyLog_no_release ((HistCase.occurs_iff_of_log hl).1 hocc)

/-- **Finding.**  The exact log of `interrupted` determines it false. -/
theorem interruptedLog_determinedFalse : DeterminedFalse M (HistCase.log interruptedLog) callThroughout :=
  DeterminedFalse.intro interrupted interrupted_adm interrupted_ops fun h _ hl =>
    not_callThroughout_of_release h
      ((HistCase.occurs_iff_of_log hl).2
        ⟨(6, Op.callOff), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩)

/-- **Finding.**  The exact log of `blip` determines it false: the log reaches the instant no sample away from
`6` reaches. -/
theorem blipLog_determinedFalse : DeterminedFalse M (HistCase.log blipLog) callThroughout :=
  DeterminedFalse.intro blip blip_adm blip_ops fun h _ hl =>
    not_callThroughout_of_release h ((HistCase.occurs_iff_of_log hl).2 ⟨(6, Op.callOff), List.mem_cons_self, rfl⟩)

/-- The exact log is the typed log of the retained demand word. -/
theorem log_from_call_word (l : List (ℝ × Op)) (h : RCase) :
    HistCase.log l h ↔ opsOf (h.hist.word callKey) = l :=
  HistCase.log_iff_opsOf_word callKey l h

/-! ## Two channels on one history -/

theorem interrupted_visits_three : interrupted.hist.Visits 3 sR :=
  (interrupted_visits_iff 3 sR).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)))))

theorem interrupted_visits_twelve : interrupted.hist.Visits 12 s0 :=
  (interrupted_visits_iff 12 s0).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by norm_num, by norm_num, rfl⟩)))))))))

/-- **The demand channel and the burner channel on the same history.**  At `3`: demand on, burner lit.  At `7`:
demand off, burner out.  At `12`: demand on, burner out. -/
theorem interrupted_two_channels :
    interrupted.Reading chan (demandAt (Window.at 3)) true ∧
      interrupted.Reading chan (burnerAt (Window.at 3)) Flame.lit ∧
      interrupted.Reading chan (demandAt (Window.at 7)) false ∧
      interrupted.Reading chan (burnerAt (Window.at 7)) Flame.out ∧
      interrupted.Reading chan (demandAt (Window.at 12)) true ∧
      interrupted.Reading chan (burnerAt (Window.at 12)) Flame.out :=
  ⟨⟨sR, interrupted_visits_three, rfl⟩, ⟨sR, interrupted_visits_three, rfl⟩, ⟨sQ, interrupted_visits_seven, rfl⟩,
    ⟨sQ, interrupted_visits_seven, rfl⟩, ⟨s0, interrupted_visits_twelve, rfl⟩,
    ⟨s0, interrupted_visits_twelve, rfl⟩⟩

/-- Firing throughout, and idle throughout, both with the demand on. -/
def firingHeld : RCase := ⟨sR, sR, hold sR_formed (by norm_num) (Hist.done 15 sR sR_formed)⟩

def idleHeld : RCase := ⟨s0, s0, hold s0_formed (by norm_num) (Hist.done 15 s0 s0_formed)⟩

/-- **The burner is hidden at the demand key, over all starts.**  Two histories with the same retained demand
RECORD, the burner lit in one and out in the other.  `firingHeld` starts at `sR` and is outside `M`; inside `M`
see `hidden_burner_in_M` and `burner_read_off_record_in_M`. -/
theorem burner_hidden_at_call_key :
    firingHeld.hist.retained callKey = idleHeld.hist.retained callKey ∧
      firingHeld.Reading chan (burnerAt Window.first) Flame.lit ∧
      ¬ idleHeld.Reading chan (burnerAt Window.first) Flame.lit := by
  refine ⟨rfl, ⟨sR, rfl, rfl⟩, ?_⟩
  rintro ⟨v, hv, e⟩
  have hv' : v = s0 := hv
  rw [hv'] at e
  exact absurd e (by decide)

/-! ## Equal-time sides -/

theorem blip_stepList : blip.hist.stepList = [⟨6, Op.callOff, s0, sQ⟩, ⟨6, Op.callOn, sQ, s0⟩] := rfl

/-- **The four side-specific demand readings at time `6`.** -/
theorem blip_sides :
    blip.Reading chan (demandAt (Window.before 0)) true ∧ blip.Reading chan (demandAt (Window.after 0)) false ∧
      blip.Reading chan (demandAt (Window.before 1)) false ∧ blip.Reading chan (demandAt (Window.after 1)) true :=
  ⟨⟨s0, ⟨⟨6, Op.callOff, s0, sQ⟩, rfl, rfl⟩, rfl⟩, ⟨sQ, ⟨⟨6, Op.callOff, s0, sQ⟩, rfl, rfl⟩, rfl⟩,
    ⟨sQ, ⟨⟨6, Op.callOn, sQ, s0⟩, rfl, rfl⟩, rfl⟩, ⟨s0, ⟨⟨6, Op.callOn, sQ, s0⟩, rfl, rfl⟩, rfl⟩⟩

/-- **The four side-specific demand readings are exact**: each side reads one value.  (Adopted from the separated
review, probe `P03`.) -/
theorem blip_sides_exact (r : Bool) :
    (blip.Reading chan (demandAt (Window.before 0)) r ↔ r = true) ∧
      (blip.Reading chan (demandAt (Window.after 0)) r ↔ r = false) ∧
      (blip.Reading chan (demandAt (Window.before 1)) r ↔ r = false) ∧
      (blip.Reading chan (demandAt (Window.after 1)) r ↔ r = true) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | (rintro ⟨v, ⟨st, hst, hv⟩, e⟩
       rw [blip_stepList] at hst
       have hst' := (Option.some.inj hst).symm
       rw [hv, hst'] at e
       exact e.symm)
    | (intro e; subst e
       first | exact blip_sides.1 | exact blip_sides.2.1 | exact blip_sides.2.2.1 | exact blip_sides.2.2.2)

/-- The retained demand record recovers them. -/
theorem blip_sees_sides :
    (blip.hist.retained callKey).Sees (Window.before 0) true ∧
      (blip.hist.retained callKey).Sees (Window.after 0) false ∧
      (blip.hist.retained callKey).Sees (Window.before 1) false ∧
      (blip.hist.retained callKey).Sees (Window.after 1) true :=
  ⟨(sees_call_iff blip _ _).2 blip_sides.1, (sees_call_iff blip _ _).2 blip_sides.2.1,
    (sees_call_iff blip _ _).2 blip_sides.2.2.1, (sees_call_iff blip _ _).2 blip_sides.2.2.2⟩

/-- **An any-visit reading at time `6` gets both values.** -/
theorem blip_at_six :
    blip.Reading chan (demandAt (Window.at 6)) true ∧ blip.Reading chan (demandAt (Window.at 6)) false :=
  ⟨⟨s0, (blip_visits_iff 6 s0).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩,
    ⟨sQ, (blip_visits_iff 6 sQ).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩⟩

/-- **At every other time it gets only `true`.** -/
theorem blip_elsewhere {t : ℝ} (ht : t ≠ 6) (r : Bool) (hr : blip.Reading chan (demandAt (Window.at t)) r) :
    r = true := by
  obtain ⟨v, hv, e⟩ := hr
  rcases (blip_visits_iff t v).1 hv with ⟨-, -, hv⟩ | ⟨-, hv⟩ | ⟨h, -⟩ | ⟨-, -, hv⟩ | ⟨-, hv⟩
  · rw [hv] at e; exact e.symm
  · rw [hv] at e; exact e.symm
  · exact absurd h ht
  · rw [hv] at e; exact e.symm
  · rw [hv] at e; exact e.symm

/-! ## What needs more than the readings -/

/-- `blip` and `blip2` visit the same presents at every time. -/
theorem blip_blip2_visits (t : ℝ) (v : Pres) : blip.hist.Visits t v ↔ blip2.hist.Visits t v := by
  rw [blip_visits_iff, blip2_visits_iff]
  tauto

theorem blip2_stepList :
    blip2.hist.stepList =
      [⟨6, Op.callOff, s0, sQ⟩, ⟨6, Op.callOn, sQ, s0⟩, ⟨6, Op.callOff, s0, sQ⟩, ⟨6, Op.callOn, sQ, s0⟩] := rfl

/-- **Repeated operations with one stamp.**  In `blip2` occurrences `0` and `2` are both `callOff` at time `6`;
the position distinguishes them, the pair (time, operation) does not. -/
theorem blip2_repeated_stamp :
    ∃ st st', blip2.hist.stepList[0]? = some st ∧ blip2.hist.stepList[2]? = some st' ∧ st.stamp = st'.stamp :=
  ⟨⟨6, Op.callOff, s0, sQ⟩, ⟨6, Op.callOff, s0, sQ⟩, rfl, rfl, rfl⟩

/-- **The readings do not settle the occurrences.**  `blip` and `blip2` are admissible and have the same readings
on both channels through every window that names no occurrence; `blip2` has a third occurrence, `blip` has not,
and their logs differ. -/
theorem unsided_readings_do_not_settle_occurrences :
    M.Adm blip ∧ M.Adm blip2 ∧
      (∀ (q : Selector Subject ℝ), q.window.Unsided → ∀ r, blip.Reading chan q r ↔ blip2.Reading chan q r) ∧
      HistCase.occupies (Window.before 2) blip2 ∧ ¬ HistCase.occupies (Window.before 2) blip ∧
      blip.ops ≠ blip2.ops := by
  refine ⟨blip_adm, blip2_adm, fun q hq r => HistCase.reading_congr chan (h := blip) (h' := blip2) rfl rfl blip_blip2_visits q hq r, ?_, ?_, ?_⟩
  · exact (HistCase.occupies_before_iff blip2 2).2 (by decide)
  · exact fun h => absurd ((HistCase.occupies_before_iff blip 2).1 h) (by decide)
  · intro e
    have hl : blip.ops.length = blip2.ops.length := congrArg List.length e
    exact absurd hl (by decide)

/-- **Sound and complete is not exact.**  `blipLog` is a sound and complete log of `blip` and of `blip2`; on that
record the existence of a third occurrence is mixed.  The existence of the `n`-th side needs the exact log.
(Adopted from the separated review, probe `P03`.) -/
theorem sound_complete_not_exact :
    Mixed M ((HistCase.logged blipLog).and (HistCase.logComplete blipLog)) (HistCase.occupies (Window.before 2)) := by
  refine Mixed.intro blip2 blip blip2_adm ⟨?_, ?_⟩ ((HistCase.occupies_before_iff blip2 2).2 (by decide)) blip_adm
    ⟨HistCase.logged_of_log blip_ops, (HistCase.logged_and_complete_of_log blip_ops).2⟩
    (fun h => absurd ((HistCase.occupies_before_iff blip 2).1 h) (by decide))
  · intro e he
    show e ∈ blip2.ops
    rw [blip2_ops]
    exact List.mem_append_left _ he
  · intro e he
    have he' : e ∈ blipLog ++ blipLog := by rw [← blip2_ops]; exact he
    exact (List.mem_append.1 he').elim id id

/-! ### Order -/

/-- `s0` and `s1` with the blower off. -/
def s0b : Pres := ⟨true, Ctrl.idle, false, false, false⟩

def s1b : Pres := ⟨true, Ctrl.trial, false, false, false⟩

theorem s0b_formed : Formed s0b := by decide

theorem s1b_formed : Formed s1b := by decide

/-- The value both channels take on every present of the two order witnesses. -/
def restValue : (sub : Subject) → chan.Val sub
  | Subject.thermostat => true
  | Subject.burner => Flame.out

/-- `blowerOff` then `attempt`, both at time `1`. -/
def ordA : RCase :=
  ⟨s0, s1b, hold (b := 1) s0_formed (by norm_num)
    (Hist.evt Op.blowerOff (⟨s0_formed, rfl, rfl⟩ : Ev Op.blowerOff s0 s0b)
      (Hist.evt Op.attempt (⟨s0b_formed, ⟨rfl, rfl⟩, rfl⟩ : Ev Op.attempt s0b s1b)
        (hold (b := 15) s1b_formed (by norm_num) (Hist.done 15 s1b s1b_formed))))⟩

/-- `attempt` then `blowerOff`, both at time `1`. -/
def ordB : RCase :=
  ⟨s0, s1b, hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt
    (Hist.evt Op.blowerOff (⟨s1_formed, rfl, rfl⟩ : Ev Op.blowerOff s1 s1b)
      (hold (b := 15) s1b_formed (by norm_num) (Hist.done 15 s1b s1b_formed))))⟩

theorem ordA_const (sub : Subject) (t : ℝ) (v : Pres) (hv : ordA.hist.Visits t v) :
    chan.read sub v = restValue sub := by
  rcases hv with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> subst e <;> cases sub <;> rfl

theorem ordB_const (sub : Subject) (t : ℝ) (v : Pres) (hv : ordB.hist.Visits t v) :
    chan.read sub v = restValue sub := by
  rcases hv with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> subst e <;> cases sub <;> rfl

/-- **Order needs more than the readings.**  Two admissible cases with the same reading on both channels through
all six windows, the sided ones included, the same retained demand readings, and the two operations in opposite
order.  (Adopted from the separated review, `REVIEW_DYN14_A`, probe `P07`.) -/
theorem order_pair :
    M.Adm ordA ∧ M.Adm ordB ∧
      (∀ (q : Selector Subject ℝ) (r : chan.Val q.subject), ordA.Reading chan q r ↔ ordB.Reading chan q r) ∧
      (∀ (win : Window ℝ) (k : Bool),
        (ordA.hist.retained callKey).Sees win k ↔ (ordB.hist.retained callKey).Sees win k) ∧
      ordA.ops = [(1, Op.blowerOff), (1, Op.attempt)] ∧ ordB.ops = [(1, Op.attempt), (1, Op.blowerOff)] ∧
      ordA.ops ≠ ordB.ops := by
  have hR : ∀ (q : Selector Subject ℝ) (r : chan.Val q.subject), ordA.Reading chan q r ↔ ordB.Reading chan q r := by
    rintro ⟨sub, win⟩ r
    rw [HistCase.reading_of_const chan ordA sub (restValue sub) (ordA_const sub) win r,
      HistCase.reading_of_const chan ordB sub (restValue sub) (ordB_const sub) win r,
      HistCase.occupies_congr ordA ordB rfl win]
  refine ⟨rfl, rfl, hR, fun win k => ?_, rfl, rfl, ?_⟩
  · rw [sees_call_iff, sees_call_iff]
    exact hR (demandAt win) k
  · intro e
    have h2 : ordA.ops.map Prod.snd = ordB.ops.map Prod.snd := congrArg _ e
    exact absurd h2 (by decide)

/-! ### A subject outside the key, inside the model -/

/-- `attempt` and `ignite` at time `1`, then firing. -/
def litX : RCase :=
  ⟨s0, sR, hold (b := 1) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
    (hold (b := 15) sR_formed (by norm_num) (Hist.done 15 sR sR_formed))))⟩

/-- `blowerOff` and `blowerOn` at time `1`, then idle. -/
def outY : RCase :=
  ⟨s0, s0, hold (b := 1) s0_formed (by norm_num)
    (Hist.evt Op.blowerOff (⟨s0_formed, rfl, rfl⟩ : Ev Op.blowerOff s0 s0b)
      (Hist.evt Op.blowerOn (⟨s0b_formed, rfl, rfl⟩ : Ev Op.blowerOn s0b s0)
        (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed))))⟩

theorem litX_demand (t : ℝ) (v : Pres) (hv : litX.hist.Visits t v) : chan.read Subject.thermostat v = true := by
  rcases hv with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> subst e <;> rfl

theorem outY_demand (t : ℝ) (v : Pres) (hv : outY.hist.Visits t v) : chan.read Subject.thermostat v = true := by
  rcases hv with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> subst e <;> rfl

/-- **The burner is hidden from the retained demand readings, inside `M`.**  Two admissible cases with the same
retained demand readings through all six windows; the burner reads `lit` at time `3` in one and not in the other.
Their retained demand RECORDS differ (the operations are in the word).  (Adopted from the separated review,
`REVIEW_DYN14_A`, probe `P07`.) -/
theorem hidden_burner_in_M :
    M.Adm litX ∧ M.Adm outY ∧
      (∀ (win : Window ℝ) (k : Bool),
        (litX.hist.retained callKey).Sees win k ↔ (outY.hist.retained callKey).Sees win k) ∧
      litX.Reading chan (burnerAt (Window.at 3)) Flame.lit ∧ ¬ outY.Reading chan (burnerAt (Window.at 3)) Flame.lit ∧
      litX.hist.retained callKey ≠ outY.hist.retained callKey := by
  refine ⟨rfl, rfl, fun win k => ?_, ?_, ?_, ?_⟩
  · rw [sees_call_iff, sees_call_iff]
    show litX.Reading chan ⟨Subject.thermostat, win⟩ k ↔ outY.Reading chan ⟨Subject.thermostat, win⟩ k
    rw [HistCase.reading_of_const chan litX Subject.thermostat true litX_demand win k,
      HistCase.reading_of_const chan outY Subject.thermostat true outY_demand win k,
      HistCase.occupies_congr litX outY rfl win]
  · exact ⟨sR, Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩))), rfl⟩
  · rintro ⟨v, hv, e⟩
    rcases hv with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hv⟩ | ⟨h, -⟩
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · subst hv
      exact absurd e (by decide)
    · norm_num at h
  · intro e
    have h2 := congrArg (fun ρ : Retained ℝ Bool Op => (opsOf ρ.word).map Prod.snd) e
    exact absurd h2 (by decide)

/-! ### The record is finer than the readings; in `M` it is complete -/

/-- The held idle present as two segments, cut at time `7`. -/
def splitHeld : RCase :=
  ⟨s0, s0, hold (b := 7) s0_formed (by norm_num)
    (hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed))⟩

theorem split_visits (t : ℝ) (v : Pres) : idleHeld.hist.Visits t v ↔ splitHeld.hist.Visits t v := by
  constructor
  · rintro (⟨h1, h2, e⟩ | ⟨h1, e⟩)
    · rcases le_total t 7 with h | h
      · exact Or.inl ⟨h1, h, e⟩
      · exact Or.inr (Or.inl ⟨h, h2, e⟩)
    · exact Or.inr (Or.inr ⟨h1, e⟩)
  · rintro (⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩)
    · exact Or.inl ⟨h1, le_trans h2 (by norm_num), e⟩
    · exact Or.inl ⟨le_trans (by norm_num) h1, h2, e⟩
    · exact Or.inr ⟨h1, e⟩

/-- **The retained record is strictly finer than the retained readings.**  One segment and the same segment cut
in two: both admissible, the same retained demand readings through all six windows, different retained demand
records.  (Found by the separated review, probe `P06`; proved here through `HistCase.seen_congr`.) -/
theorem record_finer_than_readings :
    M.Adm idleHeld ∧ M.Adm splitHeld ∧ idleHeld.seen callKey = splitHeld.seen callKey ∧
      idleHeld.hist.retained callKey ≠ splitHeld.hist.retained callKey := by
  refine ⟨rfl, rfl, HistCase.seen_congr callKey (h := idleHeld) (h' := splitHeld) rfl rfl split_visits rfl, ?_⟩
  intro e
  have h := congrArg (fun ρ : Retained ℝ Bool Op => ρ.word.length) e
  exact absurd h (by decide)

universe w

/-- The visits of a history of `fur`, recomputed from the start time, the start present and the SHAPE of a word
(piece intervals and operations only; no profile value and no readout is used). -/
def recon {K : Type w} : ℝ → Pres → List (OpPiece ℝ K Op) → ℝ → Pres → Prop
  | a, x, [], t, v => t = a ∧ v = x
  | a, x, OpPiece.seg _ b _ :: ms, t, v => (a ≤ t ∧ t ≤ b ∧ v = x) ∨ recon b x ms t v
  | a, x, OpPiece.evt _ o _ _ :: ms, t, v => (t = a ∧ v = x) ∨ recon a (post o x) ms t v

/-- In `fur` the visits of a history are recomputed from its start and the shape of its retained word, at any
key: segments are constant and each operation is a function of the present. -/
theorem recon_iff {K : Type w} (π : Pres → K) : ∀ {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) (t : ℝ) (v : Pres),
    h.Visits t v ↔ recon a x (h.word π) t v
  | _, _, _, _, Hist.done _ _ _, _, _ => Iff.rfl
  | _, _, _, _, Hist.seg (a := a) (b := b) (x := x) p hab hp hx rest, t, v => by
    have ih := recon_iff π rest t v
    have hb : p b = x := (seg_const hp hab (le_refl b)).trans hx
    have e := congrArg (fun z => recon b z (rest.word π) t v) hb
    show (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ rest.Visits t v ↔ (a ≤ t ∧ t ≤ b ∧ v = x) ∨ recon b x (rest.word π) t v
    refine or_congr ?_ (ih.trans (Iff.of_eq e))
    constructor
    · rintro ⟨h1, h2, hv⟩
      exact ⟨h1, h2, hv.trans ((seg_const hp h1 h2).trans hx)⟩
    · rintro ⟨h1, h2, hv⟩
      exact ⟨h1, h2, hv.trans ((seg_const hp h1 h2).trans hx).symm⟩
  | _, _, _, _, Hist.evt (a := a) (x := x) o hE rest, t, v => by
    have ih := recon_iff π rest t v
    have e := congrArg (fun z' => recon a z' (rest.word π) t v) hE.2.2
    show (t = a ∧ v = x) ∨ rest.Visits t v ↔ (t = a ∧ v = x) ∨ recon a (post o x) (rest.word π) t v
    exact or_congr Iff.rfl (ih.trans (Iff.of_eq e))

/-- **In `M`, equal retained words at any key give equal visits.**  (Adopted from the separated review,
`REVIEW_DYN14_A`, probe `P09`.) -/
theorem M_word_determines_visits {K : Type w} (π : Pres → K) (h h' : RCase) (hadm : M.Adm h) (hadm' : M.Adm h')
    (e : h.hist.word π = h'.hist.word π) (t : ℝ) (v : Pres) : h.hist.Visits t v ↔ h'.hist.Visits t v := by
  obtain ⟨x, y, hh⟩ := h
  obtain ⟨x', y', hh'⟩ := h'
  have hx : x = s0 := hadm
  have hx' : x' = s0 := hadm'
  subst hx
  subst hx'
  have e' : hh.word π = hh'.word π := e
  rw [recon_iff π hh, recon_iff π hh', e']

/-- **In `M` the burner reading at every time is read off the retained demand record**: two admissible cases with
the same retained demand record have the same burner readings.  The burner is hidden from the demand readings
(`hidden_burner_in_M`), not from the demand record.  (Adopted from the same probe.) -/
theorem burner_read_off_record_in_M (h h' : RCase) (hadm : M.Adm h) (hadm' : M.Adm h')
    (e : h.hist.retained callKey = h'.hist.retained callKey) (t : ℝ) (r : Flame) :
    h.Reading chan (burnerAt (Window.at t)) r ↔ h'.Reading chan (burnerAt (Window.at t)) r := by
  have ew : h.hist.word callKey = h'.hist.word callKey := congrArg Retained.word e
  constructor
  · rintro ⟨v, hv, er⟩
    exact ⟨v, (M_word_determines_visits callKey h h' hadm hadm' ew t v).1 hv, er⟩
  · rintro ⟨v, hv, er⟩
    exact ⟨v, (M_word_determines_visits callKey h h' hadm hadm' ew t v).2 hv, er⟩

end

end ASIInterp.Dynamics14.Furnace
