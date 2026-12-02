import ASIMath.TimedInput.Feedback
import ASIInterp.BearingFeedback

/-!
# ASIInterp.TimedInputBearing — a timed supply command history for the footing on a spring loading device

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 construction.  Uses the interpreted laws and the connected loading context of
`ASIInterp.BearingFeedback` (`bFun`, `bConnFits`, `κb`, `bDr`, `bh`, `bhent`, `bCtx'`, `bπ'`) without change, and
the generic bridge `ASIMath.TimedInput` (the SAME `Setup.plan`/`cmd_timed_run` as the thermal use).

## Interpretation (supplied premises; quasi-static; no actual-house warrant)

The controlled supply state `u` of the spring loading device is the drive (`load + bh · σ = u`).  A **supply
command log** is a finite input history of the command account: `ramp v` moves the supply state to `v`;
`admit` admits the third footing member.  A ramp must last a positive time at a rate inside the device corridor
`[1/4, 1]`; admission is an event at one instant (inherited qualification).  Quasi-static: no inertia, creep or
friction; load and settlement are re-determined by formation at each instant.

## What the new connection adds here

* `bearing_cmd_run`: the log *ramp to `2` in `2`; admit; ramp to `3` in `1`*, scheduled from `t = 0`, is
  realized from EVERY formed class start at key `(false, 0)` as an actual run of `bCtx'` over `[0, 3]`, through
  shared junction presents, ending at `(true, 3)`.  Its supplied pieces ARE the inherited `bhpieces`
  (`bearing_cmd_flat`): the inherited retained run is now *derived* from a command log and a schedule, and every
  realization of the log realizes `bhpieces` (`bearing_cmd_realizes_bhpieces`).
* `bearing_cmd_split`: the realization splits at the admission boundary through ONE junction present at time
  `2` with key `(false, 2)`.
* `bearing_cmd_first_ramp_response`: from the standard bearer the realized first ramp IS the inherited explicit
  family `bpres1`, with the contact kink of the settlement at drive `3/2`.
* `bearing_cmd_elapsed_bounds`, `bearing_cmd_wrong_duration` (**the limit**): every realized schedule of this
  log lasts between `3` and `12`; the discrete step *ramp `0 → 2`* has no run over a unit span (rate `2 > 1`).
  `bearing_cmd_two_spans`: the same log is realized on schedules of total `3` and of total `12`.

Scope.  Linear supply ramps and the one admission only; the class, corridor, stiffness and entrant are supplied.
The inherited discriminator `bearing_old_interface_insufficient` still applies: the retained key is
*(organization, drive)*, not *(organization, load)*.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.TimedInputBearing

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput
open ASIInterp.BearingR ASIInterp.BearingTrace ASIInterp.BearingFeedback

noncomputable section

/-- **The bearing feedback context as an instance of the selected class.** -/
def bSetup : Setup spec where
  F := bFun
  ex := Equiv.refl ℝ
  es := Equiv.refl ℝ
  κ := κb
  h := bh
  m := 1
  Λ := 1
  ρσ := 1
  lo := 1 / 4
  hi := 1
  Dr := bDr
  ini := ini
  e := ((1 : ℝ), (0 : ℝ))
  fit := bConnFits bh_pos
  hΛ := by norm_num
  hh := bh_pos
  hρ := by norm_num
  hlo := by norm_num
  he := ini_entrant
  hent := bhent
  inhab := ⟨fun b _ => dat b, κb_dat false⟩
  up := fun u w hu huw => le_trans hu huw

/-- The class context is exactly the inherited connected loading context `bCtx'`. -/
theorem bSetup_ctx : bSetup.ctx = bCtx' := rfl

/-- The class key is exactly the inherited retained trace `bπ'` (organization, drive). -/
theorem bSetup_key : bSetup.key = bπ' := rfl

/-- The command log. -/
def bLog : List (Cmd × (Bool × ℝ)) :=
  [(Cmd.ramp 2, (false, 2)), (Cmd.admit, (true, 2)), (Cmd.ramp 3, (true, 3))]

/-- Its schedule: durations `2, 0, 1`. -/
def bDur : List ℝ := [2, 0, 1]

theorem bLog_word : word bLog = [Cmd.ramp 2, Cmd.admit, Cmd.ramp 3] := rfl

theorem bLog_hist : Hist (cmdAcc bDr) (false, 0) bLog := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_⟩ <;>
    show (0 : ℝ) ≤ _ <;> norm_num

theorem bLog_sched : Sched bSetup.plan 0 (false, 0) bLog bDur := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, rfl, ⟨by norm_num, ?_, ?_⟩, trivial⟩ <;>
    show _ ≤ _ <;> simp only [bSetup] <;> norm_num

theorem bDur_sum : (0 : ℝ) + bDur.sum = 3 := by simp [bDur]; norm_num

/-- **The supply log, realized from every formed class start.** -/
theorem bearing_cmd_run (x' : OPres spec.whole) (hx' : bCtx'.Φ x') (hk : bπ' x' = (false, 0)) :
    ∃ y, TReal bSetup.plan 0 (false, 0) bLog bDur x' y ∧ Run bCtx' 0 3 x' y ∧ bπ' y = (true, 3) := by
  obtain ⟨y, hR, hr, -, hy⟩ := bSetup.cmd_timed_run bLog_hist bLog_sched x' hx' hk
  refine ⟨y, hR, ?_, hy⟩
  rw [← bDur_sum]
  exact hr

theorem bearing_cmd_start : ∃ x' : OPres spec.whole, bCtx'.Φ x' ∧ bπ' x' = (false, 0) :=
  bSetup.exists_formed_start false (show (0 : ℝ) ≤ 0 from le_refl 0)

/-- The two ramp profiles of the log are the identity profile (arithmetic; the identification with the inherited
pieces is `bearing_cmd_flat`). -/
theorem bearing_cmd_profiles :
    (∀ τ : ℝ, rampProf 0 2 0 2 τ = τ) ∧ (∀ τ : ℝ, rampProf (0 + 2 + 0) 1 2 3 τ = τ) := by
  constructor <;> intro τ <;> simp only [rampProf] <;> ring

/-- **Prefix split at the admission boundary**, through ONE junction present at time `2`. -/
theorem bearing_cmd_split {x y : OPres spec.whole}
    (hR : TReal bSetup.plan 0 (false, 0) bLog bDur x y) :
    ∃ z, bπ' z = (false, 2) ∧
      TReal bSetup.plan 0 (false, 0) [(Cmd.ramp 2, (false, 2))] [2] x z ∧
      TReal bSetup.plan 2 (false, 2) [(Cmd.admit, (true, 2)), (Cmd.ramp 3, (true, 3))] [0, 1] z y := by
  obtain ⟨z, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩⟩ :=
    timed_cut_word bSetup.plan (us := [Cmd.ramp 2]) (vs := [Cmd.admit, Cmd.ramp 3])
      bLog_hist bLog_sched hR rfl
  have e : (0 : ℝ) + (bDur.take [Cmd.ramp (2 : ℝ)].length).sum = 2 := by
    simp [bDur]
  rw [e] at h2
  obtain ⟨-, -, -, hz⟩ := TReal.ends bSetup.plan h1
  exact ⟨z, hz, h1, h2⟩

/-- **Elapsed duration of the log is fixed only within the corridor's bounds**: between `3` and `12`. -/
theorem bearing_cmd_elapsed_bounds {ds : List ℝ} {t : ℝ} {x y : OPres spec.whole}
    (hsch : Sched bSetup.plan t (false, 0) bLog ds) (h : TReal bSetup.plan t (false, 0) bLog ds x y) :
    3 ≤ ds.sum ∧ ds.sum ≤ 12 := by
  obtain ⟨h1, h2⟩ := bSetup.treal_elapsed_bounds hsch h
  have e : (endOf (false, (0 : ℝ)) bLog).2 - (false, (0 : ℝ)).2 = 3 := by
    simp [bLog, endOf]
  rw [e] at h1 h2
  have h1' : 1 / 4 * ds.sum ≤ 3 := h1
  have h2' : 3 ≤ 1 * ds.sum := h2
  constructor <;> linarith

/-- **The limit, concretely**: the discrete step *ramp `0 → 2`* exists, but no run of the loading context goes
from key `(false, 0)` to key `(false, 2)` over a unit span (rate `2` exceeds the device corridor). -/
theorem bearing_cmd_wrong_duration (t : ℝ) :
    Hist (cmdAcc bDr) (false, 0) [(Cmd.ramp 2, (false, 2))] ∧
      ¬ ∃ x y : OPres spec.whole, bπ' x = (false, 0) ∧ bπ' y = (false, 2) ∧ Run bCtx' t (t + 1) x y :=
  bSetup.discrete_not_timed false (t := t) (d := 1)
    (show (0 : ℝ) ≤ 0 from le_refl 0) (show (0 : ℝ) ≤ 2 by norm_num)
    (by simp only [bSetup]; norm_num)

/-- **The realized first ramp from the standard bearer is the inherited explicit family** `bpres1`: on
`[0, 2]` the settlement is `bs1 τ` (`2τ/3` up to drive `3/2`, then `(2τ+2)/5`: the contact kink), rising from
`0` to `6/5`. -/
theorem bearing_cmd_first_ramp_response {x y : OPres spec.whole}
    (hR : TReal bSetup.plan 0 (false, 0) bLog bDur x y)
    (hb : x.bearer = ⟨false, fun b _ => dat b⟩) :
    ∃ p : ℝ → OPres spec.whole, p 0 = x ∧ bCtx'.L.Adm 0 2 p ∧
      (∀ τ, 0 ≤ τ → τ ≤ 2 → p τ = bpres1 τ) ∧ (p 0).σ = 0 ∧ (p 2).σ = 6 / 5 := by
  obtain ⟨-, z, hz, -⟩ := hR
  obtain ⟨p, -, hp, hpa, hag, -⟩ := hz
  have hp' : bCtx'.L.Adm 0 2 p := by
    have e : (0 : ℝ) + 2 = 2 := by norm_num
    rw [← e]; exact hp
  have hdrive : ∀ τ, 0 ≤ τ → τ ≤ 2 → bu (p τ) = τ := by
    intro τ h1 h2
    have := congrArg Prod.snd (hag τ h1 (by linarith))
    simp only [rampProf] at this
    have e : bu (p τ) = 0 + (2 - 0) / 2 * (τ - 0) := this
    rw [e]; ring
  have hfam := bearing_conn_first_segment (a := 0) (c := 2) (le_refl 0) hp' (by rw [hpa]; exact hb)
    hdrive (by norm_num)
  refine ⟨p, hpa, hp', hfam, ?_, ?_⟩
  · rw [hfam 0 (le_refl 0) (by norm_num)]
    simp only [bpres1, Functional.assemble, bs1]; norm_num
  · rw [hfam 2 (by norm_num) (le_refl _)]
    simp only [bpres1, Functional.assemble, bs1]; norm_num

/-- **The plan's supplied pieces for the log are the inherited retained pieces `bhpieces`.** -/
theorem bearing_cmd_flat : flat bSetup.plan 0 (false, 0) bLog bDur = bhpieces := by
  simp only [flat, bLog, bDur, bhpieces, Setup.plan, Setup.cmdPieces, List.cons_append, List.nil_append,
    List.append_nil]
  have h1 : (fun τ : ℝ => ((false : Bool), rampProf 0 2 0 2 τ)) = fun t => (false, t) := by
    funext τ; simp only [rampProf]; ring_nf
  have h2 : (fun τ : ℝ => ((true : Bool), rampProf (0 + 2 + 0) 1 2 3 τ)) = fun t => (true, t) := by
    funext τ; simp only [rampProf]; ring_nf
  rw [h1, h2]
  norm_num

/-- **Every realization of the supply log realizes the inherited pieces** `bhpieces` (the profile-level content of
the inherited `bearing_conn_realization`), now as a consequence of the command log and its schedule. -/
theorem bearing_cmd_realizes_bhpieces {x y : OPres spec.whole}
    (hR : TReal bSetup.plan 0 (false, 0) bLog bDur x y) : Realizes bCtx' bπ' bhpieces x y := by
  have := TReal.realizes_flat bSetup.plan hR
  rw [bearing_cmd_flat] at this
  exact this

/-- A second schedule, at the corridor's slowest rate `1/4`: durations `8, 0, 4` (total `12`). -/
def bDur' : List ℝ := [8, 0, 4]

theorem bLog_sched' : Sched bSetup.plan 0 (false, 0) bLog bDur' := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, rfl, ⟨by norm_num, ?_, ?_⟩, trivial⟩ <;>
    show _ ≤ _ <;> simp only [bSetup] <;> norm_num

/-- **The log does not fix elapsed time**: realized on spans `[0, 3]` and `[0, 12]` from the same start. -/
theorem bearing_cmd_two_spans (x' : OPres spec.whole) (hx' : bCtx'.Φ x') (hk : bπ' x' = (false, 0)) :
    (∃ y, Run bCtx' 0 (0 + bDur.sum) x' y ∧ bπ' y = (true, 3)) ∧
      (∃ y, Run bCtx' 0 (0 + bDur'.sum) x' y ∧ bπ' y = (true, 3)) ∧ bDur.sum = 3 ∧ bDur'.sum = 12 := by
  obtain ⟨y, -, hr, -, hy⟩ := bSetup.cmd_timed_run bLog_hist bLog_sched x' hx' hk
  obtain ⟨y', -, hr', -, hy'⟩ := bSetup.cmd_timed_run bLog_hist bLog_sched' x' hx' hk
  exact ⟨⟨y, hr, hy⟩, ⟨y', hr', hy'⟩, by simp [bDur]; norm_num, by simp [bDur']; norm_num⟩

/-- **Continuation through Cascade's formed-relative interface** for the realized supply log. -/
theorem bearing_cmd_continue {x y : OPres spec.whole}
    (hR : TReal bSetup.plan 0 (false, 0) bLog bDur x y) (x' : OPres spec.whole) (hx' : bCtx'.Φ x')
    (hk : bπ' x' = bπ' x) :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary bπ') (RunRel bCtx') ∧
      ∃ y', Run bCtx' 0 (0 + bDur.sum) x' y' ∧ bπ' y' = (true, 3) :=
  TReal.continue bSetup.plan bSetup.segFit bSetup.evFit bLog_sched hR x' hx' hk

end

end ASIInterp.TimedInputBearing
