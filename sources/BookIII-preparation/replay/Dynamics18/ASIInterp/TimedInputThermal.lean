import ASIMath.TimedInput.Feedback
import ASIInterp.ThermalFeedback

/-!
# ASIInterp.TimedInputThermal — a timed set-point command history for the droop-controlled heated interface

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 construction.  Uses the interpreted laws and the connected forcing context of
`ASIInterp.ThermalFeedback` (`tFun`, `tConnFits`, `κtE`, `tDr`, `th`, `tent`, `tCtx'`, `tπ'`) without change, and
the generic bridge `ASIMath.TimedInput` (the SAME `Setup.plan`/`cmd_timed_run` as the bearing use).

## Interpretation (supplied premises; quasi-static; no actual-house warrant)

The droop controller's set point `u` is the drive (`hot end + th · σ = u`).  A **supervisory command log** is a
finite input history of the command account: `ramp v` moves the set point to `v`; `admit` admits the parallel
path 2.  The *schedule* gives each command a duration; the timing contract asks a ramp to last a positive time
at a rate inside the controller's corridor `[2, 4]`, and an admission to be an event at one instant (the
inherited instantaneous-admission qualification).  Quasi-static: no interface heat capacity, no transient, no
controller dynamics or delay; the interface temperature and endogenous hot end are re-determined by
formation at each instant.

## What the new connection adds here

* `thermal_cmd_run`: the command log *ramp to `25/4` in `1/2`; admit; ramp to `8` in `1/2`*, scheduled from
  `t = 1`, is realized from EVERY formed class start at key `(false, 5)` as an actual run of `tCtx'` over the
  declared span `[1, 2]`, through shared junction presents carrying the declared keys, ending at `(true, 8)`.
* `thermal_cmd_split`: the realization splits at the admission boundary through ONE junction present at time
  `3/2` with key `(false, 25/4)`; the two parts are the realizations of the words `[ramp 25/4]` and
  `[admit, ramp 8]`.
* `thermal_cmd_first_ramp_response`: from the standard bearer, the realized first ramp IS the explicit family
  `tpres1`, so the interface temperature rises `5/3 → 25/12` (nonconstant, positive duration) while the set
  point follows the commanded ramp.
* `thermal_cmd_elapsed_bounds`, `thermal_cmd_wrong_duration` (**the limit**): every realized schedule of this
  log lasts between `3/4` and `3/2`; the discrete step *ramp `5 → 25/4`* exists but has no run of the context
  over a unit span (rate `5/4 < 2`).  `thermal_cmd_two_spans`: the same log is realized from the same start on
  schedules of total `1` and of total `3/2`, so the log does not fix elapsed time.
* `thermal_cmd_cut_in_ramp`: a cut inside the first ramp at `τ = 5/4` passes through the realization's own segment,
  at set point `45/8`, without splitting the command word.

Scope.  Linear set-point ramps and the one admission only; the class, corridor, gain and entrant are supplied.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.TimedInputThermal

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput
open ASIInterp.ThermalR ASIInterp.ThermalTrace ASIInterp.ThermalFeedback

noncomputable section

/-- **The thermal feedback context as an instance of the selected class.** -/
def tSetup : Setup spec where
  F := tFun
  ex := Equiv.refl ℝ
  es := Equiv.refl ℝ
  κ := κtE
  h := th
  m := 2
  Λ := 1
  ρσ := 2
  lo := 2
  hi := 4
  Dr := tDr
  ini := ini
  e := ((1 : ℝ), (0 : ℝ))
  fit := tConnFits
  hΛ := by norm_num
  hh := th_pos
  hρ := by norm_num
  hlo := by norm_num
  he := ini_entrant
  hent := tent
  inhab := ⟨fun b _ => dat1 b, κtE_dat1 false⟩
  up := fun u w hu huw => le_trans hu huw

/-- The class context is exactly the inherited connected forcing context `tCtx'`. -/
theorem tSetup_ctx : tSetup.ctx = tCtx' := rfl

/-- The class key is exactly the inherited retained trace `tπ'` (organization, set point). -/
theorem tSetup_key : tSetup.key = tπ' := rfl

/-- The command log. -/
def thLog : List (Cmd × (Bool × ℝ)) :=
  [(Cmd.ramp (25 / 4), (false, 25 / 4)), (Cmd.admit, (true, 25 / 4)), (Cmd.ramp 8, (true, 8))]

/-- Its schedule: durations `1/2, 0, 1/2`. -/
def thDur : List ℝ := [1 / 2, 0, 1 / 2]

theorem thLog_word : word thLog = [Cmd.ramp (25 / 4), Cmd.admit, Cmd.ramp 8] := rfl

/-- The log is an admissible history of the discrete command account. -/
theorem thLog_hist : Hist (cmdAcc tDr) (false, 5) thLog := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_⟩ <;>
    show th * tE ≤ _ <;> simp only [th, tE] <;> norm_num

/-- The schedule meets the timing contract from `t = 1`. -/
theorem thLog_sched : Sched tSetup.plan 1 (false, 5) thLog thDur := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, rfl, ⟨by norm_num, ?_, ?_⟩, trivial⟩ <;>
    show _ ≤ _ <;> simp only [tSetup] <;> norm_num

theorem thDur_sum : (1 : ℝ) + thDur.sum = 2 := by simp [thDur]; norm_num

/-- **The command log, realized from every formed class start.** -/
theorem thermal_cmd_run (x' : OPres spec.whole) (hx' : tCtx'.Φ x') (hk : tπ' x' = (false, 5)) :
    ∃ y, TReal tSetup.plan 1 (false, 5) thLog thDur x' y ∧ Run tCtx' 1 2 x' y ∧ tπ' y = (true, 8) := by
  obtain ⟨y, hR, hr, -, hy⟩ := tSetup.cmd_timed_run thLog_hist thLog_sched x' hx' hk
  refine ⟨y, hR, ?_, hy⟩
  rw [← thDur_sum]
  exact hr

/-- A formed class start at key `(false, 5)` exists (the zero-step history has a formed realization here). -/
theorem thermal_cmd_start : ∃ x' : OPres spec.whole, tCtx'.Φ x' ∧ tπ' x' = (false, 5) :=
  tSetup.exists_formed_start false (show th * tE ≤ (5 : ℝ) by simp only [th, tE]; norm_num)

/-- **Prefix split at the admission boundary**, through ONE junction present at time `3/2`. -/
theorem thermal_cmd_split {x y : OPres spec.whole}
    (hR : TReal tSetup.plan 1 (false, 5) thLog thDur x y) :
    ∃ z, tπ' z = (false, 25 / 4) ∧
      TReal tSetup.plan 1 (false, 5) [(Cmd.ramp (25 / 4), (false, 25 / 4))] [1 / 2] x z ∧
      TReal tSetup.plan (3 / 2) (false, 25 / 4) [(Cmd.admit, (true, 25 / 4)), (Cmd.ramp 8, (true, 8))]
        [0, 1 / 2] z y := by
  obtain ⟨z, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩⟩ :=
    timed_cut_word tSetup.plan (us := [Cmd.ramp (25 / 4)]) (vs := [Cmd.admit, Cmd.ramp 8])
      thLog_hist thLog_sched hR rfl
  have e : (1 : ℝ) + (thDur.take [Cmd.ramp (25 / 4)].length).sum = 3 / 2 := by
    simp [thDur]; norm_num
  rw [e] at h2
  obtain ⟨-, -, -, hz⟩ := TReal.ends tSetup.plan h1
  exact ⟨z, hz, h1, h2⟩

/-- **Elapsed duration of the log is fixed only within the corridor's bounds**: every realized schedule of
this log lasts between `3/4` and `3/2` (set point change `3`, rates in `[2, 4]`). -/
theorem thermal_cmd_elapsed_bounds {ds : List ℝ} {t : ℝ} {x y : OPres spec.whole}
    (hsch : Sched tSetup.plan t (false, 5) thLog ds) (h : TReal tSetup.plan t (false, 5) thLog ds x y) :
    3 / 4 ≤ ds.sum ∧ ds.sum ≤ 3 / 2 := by
  obtain ⟨h1, h2⟩ := tSetup.treal_elapsed_bounds hsch h
  have e : (endOf (false, (5 : ℝ)) thLog).2 - (false, (5 : ℝ)).2 = 3 := by
    simp [thLog, endOf]; norm_num
  rw [e] at h1 h2
  have h1' : 2 * ds.sum ≤ 3 := h1
  have h2' : 3 ≤ 4 * ds.sum := h2
  constructor <;> linarith

/-- **The limit, concretely.**  The discrete step *ramp `5 → 25/4`* is an admissible one-step history, but no
run of the context goes from key `(false, 5)` to key `(false, 25/4)` over a unit span. -/
theorem thermal_cmd_wrong_duration (t : ℝ) :
    Hist (cmdAcc tDr) (false, 5) [(Cmd.ramp (25 / 4), (false, 25 / 4))] ∧
      ¬ ∃ x y : OPres spec.whole, tπ' x = (false, 5) ∧ tπ' y = (false, 25 / 4) ∧ Run tCtx' t (t + 1) x y :=
  tSetup.discrete_not_timed false (t := t) (d := 1)
    (show th * tE ≤ (5 : ℝ) by simp only [th, tE]; norm_num)
    (show th * tE ≤ (25 / 4 : ℝ) by simp only [th, tE]; norm_num)
    (by simp only [tSetup]; norm_num)

/-- **The realized first ramp from the standard bearer is the explicit connected family**: on `[1, 3/2]` the
present is `tpres1 (5 + 5/2 (τ − 1))`, so the interface temperature is `(5 + 5/2 (τ − 1))/3`, rising from `5/3`
to `25/12` — a nonconstant shared response over a positive duration, following the commanded set point. -/
theorem thermal_cmd_first_ramp_response {x y : OPres spec.whole}
    (hR : TReal tSetup.plan 1 (false, 5) thLog thDur x y)
    (hb : x.bearer = ⟨false, fun b _ => dat1 b⟩) :
    ∃ p : ℝ → OPres spec.whole, p 1 = x ∧ tCtx'.L.Adm 1 (3 / 2) p ∧
      (∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → p τ = tpres1 (5 + 5 / 2 * (τ - 1))) ∧
      (p 1).σ = 5 / 3 ∧ (p (3 / 2)).σ = 25 / 12 := by
  obtain ⟨-, z, hz, -⟩ := hR
  obtain ⟨p, -, hp, hpa, hag, -⟩ := hz
  have hp' : tCtx'.L.Adm 1 (3 / 2) p := by
    have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [← e]; exact hp
  have hdrive : ∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → tu (p τ) = 5 + 5 / 2 * (τ - 1) := by
    intro τ h1 h2
    have := congrArg Prod.snd (hag τ h1 (by linarith))
    simp only [rampProf] at this
    rw [show tu (p τ) = driveOf (Equiv.refl ℝ) (Equiv.refl ℝ) th (p τ) from rfl]
    have e : (25 / 4 - 5 : ℝ) / (1 / 2) = 5 / 2 := by norm_num
    rw [e] at this
    exact this
  have hfam : ∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → p τ = tpres1 (5 + 5 / 2 * (τ - 1)) := by
    intro τ h1 h2
    have hbt : (p τ).bearer = ⟨false, fun b _ => dat1 b⟩ := by
      rw [(hp'.1.2.1 τ h1 h2), hpa, hb]
    have h5 : 5 ≤ 5 + 5 / 2 * (τ - 1) := by nlinarith
    refine tFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE) (h := th) (m := 2)
      (Λ := 1) (Dr := tDr) tConnFits (by norm_num) th_pos (hp'.1.1 τ h1 h2) (tpres1_valid h5)
      (by rw [hbt]; rfl) (by rw [hbt]; exact κtE_dat1 false) ?_
    exact (hdrive τ h1 h2).trans (tpres1_drive _).symm
  refine ⟨p, hpa, hp', hfam, ?_, ?_⟩
  · rw [hfam 1 (le_refl 1) (by norm_num)]
    simp only [tpres1, Functional.assemble]; norm_num
  · rw [hfam (3 / 2) (by norm_num) (le_refl _)]
    simp only [tpres1, Functional.assemble]; norm_num

/-- A second schedule, at the corridor's slowest rate `2`: durations `5/8, 0, 7/8` (total `3/2`). -/
def thDur' : List ℝ := [5 / 8, 0, 7 / 8]

theorem thLog_sched' : Sched tSetup.plan 1 (false, 5) thLog thDur' := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, rfl, ⟨by norm_num, ?_, ?_⟩, trivial⟩ <;>
    show _ ≤ _ <;> simp only [tSetup] <;> norm_num

/-- **The log does not fix elapsed time.**  From every formed class start at key `(false, 5)` the same command
log is realized on the schedule `1/2, 0, 1/2` (span `[1, 2]`) and on `5/8, 0, 7/8` (span `[1, 5/2]`), both
ending at `(true, 8)`; the spans have positive length (`sched_lt_end`). -/
theorem thermal_cmd_two_spans (x' : OPres spec.whole) (hx' : tCtx'.Φ x') (hk : tπ' x' = (false, 5)) :
    (∃ y, Run tCtx' 1 (1 + thDur.sum) x' y ∧ tπ' y = (true, 8)) ∧
      (∃ y, Run tCtx' 1 (1 + thDur'.sum) x' y ∧ tπ' y = (true, 8)) ∧
      thDur.sum = 1 ∧ thDur'.sum = 3 / 2 ∧ 1 < 1 + thDur.sum ∧ 1 < 1 + thDur'.sum := by
  obtain ⟨y, -, hr, -, hy⟩ := tSetup.cmd_timed_run thLog_hist thLog_sched x' hx' hk
  obtain ⟨y', -, hr', -, hy'⟩ := tSetup.cmd_timed_run thLog_hist thLog_sched' x' hx' hk
  refine ⟨⟨y, hr, hy⟩, ⟨y', hr', hy'⟩, by simp [thDur]; norm_num, by simp [thDur']; norm_num, ?_⟩
  exact ⟨sched_lt_end tSetup.plan thLog_sched ⟨1 / 2, by simp [thDur], by norm_num⟩,
    sched_lt_end tSetup.plan thLog_sched' ⟨5 / 8, by simp [thDur'], by norm_num⟩⟩

/-- **A cut inside the first ramp, at the realization level.**  At `τ = 5/4` the realization's own first segment
passes through a present at set point `45/8` (organization `false`); before it is a run of the context from the
start, after it the shortened ramp is realized up to the same junction present, from which the rest of the log
(`admit`, `ramp 8`) is realized.  The command word is not split. -/
theorem thermal_cmd_cut_in_ramp {x y : OPres spec.whole}
    (hR : TReal tSetup.plan 1 (false, 5) thLog thDur x y) :
    ∃ w, tπ' w = (false, 45 / 8) ∧ Run tCtx' 1 (5 / 4) x w ∧
      ∃ z, Realizes tCtx' tπ'
          [KPiece.seg (5 / 4) (1 + 1 / 2) (fun τ => (false, rampProf 1 (1 / 2) 5 (25 / 4) τ))] w z ∧
        TReal tSetup.plan (1 + 1 / 2) (false, 25 / 4) [(Cmd.admit, (true, 25 / 4)), (Cmd.ramp 8, (true, 8))]
          [0, 1 / 2] z y := by
  obtain ⟨w, hw, hr, z, hz, hrest⟩ := treal_cut_in_step tSetup.plan (u := Cmd.ramp (25 / 4))
    (s' := (false, 25 / 4)) (r := [(Cmd.admit, (true, 25 / 4)), (Cmd.ramp 8, (true, 8))]) (ds := [0, 1 / 2])
    (ms := []) hR rfl (τ := 5 / 4) (by norm_num) (by norm_num)
  refine ⟨w, ?_, hr, z, hz, hrest⟩
  rw [tSetup_key] at hw
  rw [hw]
  simp only [rampProf]
  norm_num

/-- **Continuation through Cascade's formed-relative interface** for the realized command log: the keyed trace of
`tCtx'` satisfies `StepsLiftAtTargets`, and from EVERY formed start with the start key a run over `[1, 2]` reaches
`(true, 8)`. -/
theorem thermal_cmd_continue {x y : OPres spec.whole}
    (hR : TReal tSetup.plan 1 (false, 5) thLog thDur x y) (x' : OPres spec.whole) (hx' : tCtx'.Φ x')
    (hk : tπ' x' = tπ' x) :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary tπ') (RunRel tCtx') ∧
      ∃ y', Run tCtx' 1 (1 + thDur.sum) x' y' ∧ tπ' y' = (true, 8) :=
  TReal.continue tSetup.plan tSetup.segFit tSetup.evFit thLog_sched hR x' hx' hk

end

end ASIInterp.TimedInputThermal
