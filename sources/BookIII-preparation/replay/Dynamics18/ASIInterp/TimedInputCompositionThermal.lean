import ASIMath.TimedInput.Env
import ASIMath.TimedInput.ContextRegroup
import ASIInterp.ThermalTrace

/-!
# ASIInterp.TimedInputCompositionThermal — the heated interface (reference adapter) with a separate heater account

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Uses the interpreted laws and the reference-driven context of `ASIInterp.ThermalTrace`
(`tFun`, `tFits`, `κt`, `tRefEnt`, `tCtx`, `tπ`, `seg1`, `xC`, `sigma_C`, `thermal_data_changes_settlement`) without change,
and the generic `ASIMath.TimedInput` modules (`DSetup`, `envPlan`, `pairDyn`, `joint_of_hists`, `pRun_iff_pairR`,
`segFit_bkey_within` shared with the bearing use; `joint_lift_words` used here).

## Interpretation (supplied premises; quasi-static; no actual-house warrant)

The whole is the inherited three-path heated interface: the hot end `x` is the inner reference (the **reference
adapter**, `Fits.toDriven`), the interface temperature `σ` is the shared response, path 2 is admitted by the
inherited event.  The **heater** is a separately specified participant (`extDyn 2 3 (0 ≤ ·)`: its temperature rises at a
rate in `[2, 3]` and stays nonnegative; it has its own command account); its law is strictly narrower than the whole's.  The coupling is the compatibility
`hot end = heater temperature`, required at EVERY instant.  Quasi-static: no interface capacity, transient or delay.

## What is shown

* `rS_run_iff`: the generic reference context is the inherited `tCtx` (same runs; `run_within_oevent_iff_cevent`).
* `curve` — a **non-affine** relative-time profile (`curve_nonaffine`), admissible for the corridor with slack
  (`curve_ok`: its rates lie in `[1, 3/2] ⊂ [1, 2]` per relative unit at duration `1/2`).
* `thermal_joint_run`: the whole's command log *follow `curve` (hot end 5 → 25/4) in 1/2; admit path 2; ramp to 8
  in 7/10* and the heater's own log *follow `curve`; ramp to 8*, aligned on one clock (the heater idles at admission),
  are realized from EVERY formed class start at hot end 5 with the heater at 5, as ONE joint realization and joint run
  over `[1, 11/5]`, with both component words, junctions and profiles retained.
* `thermal_env_excludes`: the heater's own law (rate in `[2, 3]`) is strictly narrower than the whole's corridor
  `[2, 4]`: a run the whole admits alone (ramp `25/4 → 8` in `1/2`) has no joint run.
* `thermal_response_context`: from the standard data the interface temperature along the realized first command is
  `curve/2`, rising `5/2 → 25/8`; that segment satisfies the binding response condition `σ ≤ 25/8` at every instant,
  and the response context fits at the bearer key.  `thermal_same_question`: the question `σ ≤ 3` is adequate at the
  bearer key, inadequate at the driver key, and composes with the heater at *(bearer key, heater)*.
* `thermal_joint_response_run`: a realized run of the response-reading joint (interface temperature at most `25/8`,
  heater coupled at the bearer key) over `[1, 3/2]`, on the joint schedule.
* `thermal_substitute_member_data`: from a standard-data start, the joint realization transfers to `xC` (OTHER member
  data, same key) with the heater's presents kept exactly and the SAME word realized, while the interface temperature
  at the start is `5/4`, not `5/2`.
* `thermal_driver_key_inadequate` (**the limit**): the response context `σ ≤ 3` does NOT fit the driver-level key
  *(organization, hot end)*: an actual segment from `xC` stays below `3`, the inherited `seg1` start has the same key, and
  every fitted continuation from it reaches `σ = 25/8 > 3` at `t = 3/2`.
* `thermal_exact_replacement`: the public relation *(whole's key, heater present)* is exactly the run relation of the
  joint with the whole abstracted to its trace machine.

Scope.  Class `κt`, corridor, entrant, heater law and compatibility are supplied; one admission; linear and curved
profiles only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.TimedInputCompositionThermal

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput
open ASIInterp.ThermalR ASIInterp.ThermalTrace

noncomputable section

/-- **The thermal whole through the reference adapter.** -/
def rS : DSetup spec :=
  DSetup.ofFits tFun (Equiv.refl ℝ) (Equiv.refl ℝ) κt 2 1 2 2 4 ini ((1 : ℝ), (0 : ℝ)) tFits (by norm_num)
    (by norm_num) (by norm_num) (by simp [ini]) tRefEnt ⟨fun b _ => dat1 b, κt_dat1 false⟩

/-- The generic reference context has exactly the runs of the inherited `tCtx`. -/
theorem rS_run_iff {a c : ℝ} {x y : OPres spec.whole} : Run rS.ctx a c x y ↔ Run tCtx a c x y :=
  (run_within_oevent_iff_cevent (W := spec.whole) (ex := Equiv.refl ℝ) (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)) (hunit := fun a p _ => rbound_unit _ _ a p)
    (K := fun p => κt p.bearer) (J := tJ)
    (hJ := fun a x _ _ => CorridorLaw.unit a x) (a := a) (c := c) (x := x) (y := y)).symm

theorem rS_key : rS.key = tπ := rfl

/-! ## A non-affine profile -/

/-- The curved hot-end profile `5 → 25/4` in relative time. -/
def curve (θ : ℝ) : ℝ := 5 + 5 / 4 * θ + 1 / 4 * θ * (1 - θ)

theorem curve_nonaffine : curve (1 / 2) ≠ (curve 0 + curve 1) / 2 := by
  simp only [curve]; norm_num

theorem curve_ok (t : ℝ) (s' : Bool × ℝ) :
    rS.Ok t (1 / 2) (false, 5) (DSetup.PCmd.follow curve) s' := by
  refine ⟨by norm_num, fun θ h0 h1 => ?_, fun θ θ' h0 hθ h1 => ?_⟩
  · show (0 : ℝ) ≤ curve θ
    simp only [curve]; nlinarith
  · show (2 : ℝ) * (1 / 2 * (θ' - θ)) ≤ curve θ' - curve θ ∧ curve θ' - curve θ ≤ 4 * (1 / 2 * (θ' - θ))
    have e : curve θ' - curve θ = (θ' - θ) * (5 / 4 + 1 / 4 * (1 - θ - θ')) := by simp only [curve]; ring
    rw [e]
    have hd : 0 ≤ θ' - θ := by linarith
    constructor <;> nlinarith [mul_nonneg hd h0, mul_nonneg hd (by linarith : (0 : ℝ) ≤ 1 - θ')]

/-- The linear second command, as a relative-time profile. -/
def ramp2 (θ : ℝ) : ℝ := 25 / 4 + (8 - 25 / 4) * θ

/-! ## The whole's and the heater's command logs -/

def wLog : List (DSetup.PCmd × (Bool × ℝ)) :=
  [(DSetup.PCmd.follow curve, (false, 25 / 4)), (DSetup.PCmd.admit, (true, 25 / 4)),
    (DSetup.PCmd.follow ramp2, (true, 8))]

def wDur : List ℝ := [1 / 2, 0, 1 / 2]

def hLog : List ((ℝ → ℝ) × ℝ) := [(curve, 25 / 4), (ramp2, 8)]

def hDur : List ℝ := [1 / 2, 7 / 10]

/-- The heater's own law: its temperature rises at a rate in `[2, 3]` — strictly narrower than the whole's own
forcing corridor `[2, 4]` (`tJ`), so the coupling restricts the whole (`thermal_env_excludes`). -/
abbrev heater : Dyn ℝ ℝ := extDyn 2 3 (fun d => 0 ≤ d)

abbrev hPlan : Plan (envAcc (fun d : ℝ => 0 ≤ d)) heater id := envPlan 2 3 (fun d => 0 ≤ d)

/-- The whole's schedule inside the joint: the second ramp takes `7/10` (rate `5/2`, admissible for the heater). -/
def jDur : List ℝ := [1 / 2, 0, 7 / 10]

/-- The coupling: hot end equals heater temperature. -/
def hC (k : Bool × ℝ) (e : ℝ) : Prop := k.2 = e

/-- **The joint dynamics**: the heated interface and the heater, compatible throughout. -/
abbrev jD : Dyn ℝ (OPres spec.whole × ℝ) := pairDyn rS.ctx heater rS.key id hC

theorem wLog_hist : Hist (DSetup.profAcc rS.Dr) (false, 5) wLog := by
  refine ⟨?_, ⟨rfl, ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl⟩, ?_, ⟨rfl, ?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ 5; norm_num
  · show curve 0 = 5; norm_num [curve]
  · show (25 / 4 : ℝ) = curve 1; norm_num [curve]
  · show (0 : ℝ) ≤ 25 / 4; norm_num
  · show (0 : ℝ) ≤ 25 / 4; norm_num
  · show ramp2 0 = 25 / 4; norm_num [ramp2]
  · show (8 : ℝ) = ramp2 1; norm_num [ramp2]
  · show (0 : ℝ) ≤ 8; norm_num

theorem wLog_sched : Sched rS.plan 1 (false, 5) wLog wDur := by
  refine ⟨curve_ok 1 (false, 25 / 4), rfl, ⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
  · show (0 : ℝ) ≤ ramp2 θ
    simp only [ramp2]; nlinarith
  · show (2 : ℝ) * (1 / 2 * (θ' - θ)) ≤ ramp2 θ' - ramp2 θ ∧ ramp2 θ' - ramp2 θ ≤ 4 * (1 / 2 * (θ' - θ))
    simp only [ramp2]
    constructor <;> nlinarith

theorem hLog_hist : Hist (envAcc (fun d : ℝ => 0 ≤ d)) (5 : ℝ) hLog := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ 5; norm_num
  · show curve 0 = 5; norm_num [curve]
  · show (25 / 4 : ℝ) = curve 1; norm_num [curve]
  · show (0 : ℝ) ≤ 25 / 4; norm_num
  · show ramp2 0 = 25 / 4; norm_num [ramp2]
  · show (8 : ℝ) = ramp2 1; norm_num [ramp2]
  · show (0 : ℝ) ≤ 8; norm_num

theorem wLog_sched_joint : Sched rS.plan 1 (false, 5) wLog jDur := by
  refine ⟨curve_ok 1 (false, 25 / 4), rfl, ⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
  · show (0 : ℝ) ≤ ramp2 θ
    simp only [ramp2]; nlinarith
  · show (2 : ℝ) * (7 / 10 * (θ' - θ)) ≤ ramp2 θ' - ramp2 θ ∧ ramp2 θ' - ramp2 θ ≤ 4 * (7 / 10 * (θ' - θ))
    simp only [ramp2]
    constructor <;> nlinarith

theorem hLog_sched : Sched hPlan 1 (5 : ℝ) hLog hDur := by
  refine ⟨⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩,
    ⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
  · show (0 : ℝ) ≤ curve θ
    simp only [curve]; nlinarith
  · show (2 : ℝ) * (1 / 2 * (θ' - θ)) ≤ curve θ' - curve θ ∧ curve θ' - curve θ ≤ 3 * (1 / 2 * (θ' - θ))
    have e : curve θ' - curve θ = (θ' - θ) * (5 / 4 + 1 / 4 * (1 - θ - θ')) := by simp only [curve]; ring
    rw [e]
    have hd : 0 ≤ θ' - θ := by linarith
    constructor <;> nlinarith [mul_nonneg hd h0, mul_nonneg hd (by linarith : (0 : ℝ) ≤ 1 - θ')]
  · show (0 : ℝ) ≤ ramp2 θ
    simp only [ramp2]; nlinarith
  · show (2 : ℝ) * (7 / 10 * (θ' - θ)) ≤ ramp2 θ' - ramp2 θ ∧ ramp2 θ' - ramp2 θ ≤ 3 * (7 / 10 * (θ' - θ))
    simp only [ramp2]
    constructor <;> nlinarith

/-- **The supplied alignment on one clock**: common intervals `[1, 3/2]` and `[3/2, 11/5]`; the heater idles at the
admission; compatible throughout; the admission changes the joint key. -/
theorem th_align : ∃ m : List (KPiece ℝ ((Bool × ℝ) × ℝ)),
    Align (rS.plan.enc (false, 5)) (hPlan.enc (5 : ℝ)) (rS.plan.enc (endOf (false, 5) wLog))
      (hPlan.enc (endOf (5 : ℝ) hLog)) (flat rS.plan 1 (false, 5) wLog jDur) (flat hPlan 1 (5 : ℝ) hLog hDur) m ∧
    JCompat hC m ∧ JEvChange m := by
  refine ⟨_, Align.seg rfl rfl ?_ ?_ (Align.ev₁ ?_ (Align.seg ?_ ?_ ?_ ?_ (Align.nil ?_ ?_))), ?_, ?_⟩
  · show ((false : Bool), curve (DSetup.relTime 1 (1 / 2) 1)) = (false, 5)
    norm_num [DSetup.relTime, curve]
  · show curve (DSetup.relTime 1 (1 / 2) 1) = 5
    norm_num [DSetup.relTime, curve]
  · show ((false : Bool), (25 / 4 : ℝ)) = (false, curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2)))
    norm_num [DSetup.relTime, curve]
  · norm_num
  · norm_num
  · show ((true : Bool), ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) (1 + 1 / 2 + 0))) = (true, 25 / 4)
    norm_num [DSetup.relTime, ramp2]
  · show ramp2 (DSetup.relTime (1 + 1 / 2) (7 / 10) (1 + 1 / 2 + 0)) = curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2))
    norm_num [DSetup.relTime, ramp2, curve]
  · show ((true : Bool), ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) (1 + 1 / 2 + 0 + 7 / 10))) = (true, 8)
    norm_num [DSetup.relTime, ramp2]
  · show ramp2 (DSetup.relTime (1 + 1 / 2) (7 / 10) (1 + 1 / 2 + 0 + 7 / 10)) = 8
    norm_num [DSetup.relTime, ramp2]
  · refine ⟨fun t _ _ => rfl, rfl, ?_, fun t _ _ => ?_, trivial⟩
    · show (25 / 4 : ℝ) = curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2))
      norm_num [DSetup.relTime, curve]
    · show ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) t) = ramp2 (DSetup.relTime (1 + 1 / 2) (7 / 10) t)
      rw [add_zero]
  · refine ⟨fun h => ?_, trivial⟩
    have := congrArg (fun z : (Bool × ℝ) × ℝ => z.1.1) h
    simp at this

/-! ## The joint timed history -/

/-- **The heated interface and the heater, realized jointly on one clock.**  From EVERY formed class start at
hot end `5` (any member data of the class) with the heater at `5`: the whole's log on the schedule `1/2, 0, 7/10` and
the heater's own log are realized (words, junctions and profiles retained) by ONE joint realization of the aligned
pieces and one joint run over `[1, 11/5]`, ending with path 2 admitted, hot end `8` and heater `8`. -/
theorem thermal_joint_run (x₁ : OPres spec.whole) (hx₁ : rS.ctx.Φ x₁) (hk : rS.key x₁ = (false, 5)) :
    ∃ (m : List (KPiece ℝ ((Bool × ℝ) × ℝ))) (y : OPres spec.whole × ℝ),
      JCompat hC m ∧ TReal rS.plan 1 (false, 5) wLog jDur x₁ y.1 ∧ TReal hPlan 1 (5 : ℝ) hLog hDur 5 y.2 ∧
      Realizes jD (pairKey rS.key id) m (x₁, 5) y ∧ Run jD 1 (11 / 5) (x₁, 5) y ∧
      pairKey rS.key id y = ((true, 8), 8) := by
  obtain ⟨m, hal, hc, -⟩ := th_align
  have hx : jD.Φ (x₁, 5) :=
    ⟨hx₁, show (0 : ℝ) ≤ 5 by norm_num, show (rS.key x₁).2 = 5 from congrArg Prod.snd hk⟩
  obtain ⟨y, h1, h2, hJ, hr, hy⟩ := joint_of_hists rS.plan hPlan rS.segFit rS.evFit
    (env_segFit 2 3 _) (env_evFit 2 3 _) wLog_hist hLog_hist wLog_sched_joint hLog_sched
    (by norm_num [jDur, hDur]) hal hc (x₁, 5) hx hk rfl
  have e : (1 : ℝ) + jDur.sum = 11 / 5 := by norm_num [jDur]
  rw [e] at hr
  exact ⟨m, y, hc, h1, h2, hJ, hr, hy⟩

/-- **The heater restricts the whole.**  Alone, the whole runs from hot end `25/4` to `8` (path 2 admitted) over
`[3/2, 2]` (rate `7/2`, inside its own corridor `[2, 4]`); jointly with the heater (rate at most `3`) no joint run goes
between those keys over that span. -/
theorem thermal_env_excludes :
    (∃ x y : OPres spec.whole, rS.key x = (true, 25 / 4) ∧ rS.key y = (true, 8) ∧ Run rS.ctx (3 / 2) 2 x y) ∧
      ¬ ∃ X Y : OPres spec.whole × ℝ, pairKey rS.key id X = ((true, 25 / 4), 25 / 4) ∧
        pairKey rS.key id Y = ((true, 8), 8) ∧ Run jD (3 / 2) 2 X Y := by
  constructor
  · obtain ⟨x, hx, hxk⟩ := rS.exists_formed_start true (show (0 : ℝ) ≤ 25 / 4 by norm_num)
    have hh : Hist (DSetup.profAcc rS.Dr) (true, 25 / 4) [(DSetup.PCmd.follow ramp2, (true, 8))] := by
      refine ⟨?_, ⟨rfl, ?_, ?_⟩, ?_⟩
      · show (0 : ℝ) ≤ 25 / 4; norm_num
      · show ramp2 0 = 25 / 4; norm_num [ramp2]
      · show (8 : ℝ) = ramp2 1; norm_num [ramp2]
      · show (0 : ℝ) ≤ 8; norm_num
    have hsch : Sched rS.plan (3 / 2) (true, 25 / 4) [(DSetup.PCmd.follow ramp2, (true, 8))] [1 / 2] := by
      refine ⟨⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
      · show (0 : ℝ) ≤ ramp2 θ
        simp only [ramp2]; nlinarith
      · show (2 : ℝ) * (1 / 2 * (θ' - θ)) ≤ ramp2 θ' - ramp2 θ ∧ ramp2 θ' - ramp2 θ ≤ 4 * (1 / 2 * (θ' - θ))
        simp only [ramp2]; constructor <;> nlinarith
    obtain ⟨y, -, hr, -, hy⟩ := rS.prof_timed_run hh hsch x hx hxk
    have e : (3 / 2 : ℝ) + [1 / 2].sum = 2 := by norm_num
    rw [e] at hr
    exact ⟨x, y, hxk, hy, hr⟩
  · rintro ⟨X, Y, hX, hY, r⟩
    have hb := Setup.extDyn_run_bounds (pair_run_proj r).2
    have h1 : X.2 = 25 / 4 := congrArg Prod.snd hX
    have h2 : Y.2 = 8 := congrArg Prod.snd hY
    rw [h1, h2] at hb
    norm_num at hb

/-! ## The response-reading context -/

/-- Along the standard data with path 2 absent, the interface temperature is half the hot end. -/
theorem sigma_dat1 (q : OPres spec.whole) (hv : q.Valid) (hb : q.bearer = ⟨false, fun b _ => dat1 b⟩) :
    q.σ = q.x / 2 := by
  rcases q with ⟨G, x, a, σ, r⟩
  simp only [OPres.bearer, Sigma.mk.injEq] at hb
  obtain ⟨rfl, ha⟩ := hb
  have ha := eq_of_heq ha
  subst ha
  have := ((chanOk_false _ _ _).1 (tFun.chanOk_of_valid hv)).2.2
  simp only [dat1] at this
  show σ = x / 2
  linarith

/-- The response-reading context: the interface temperature stays at most `θ` at every instant. -/
def respCtx (θ : ℝ) : Dyn ℝ (OPres spec.whole) :=
  rS.ctx.within (fun q => q.σ ≤ θ) (Throughout (fun _ => True)) (fun _ _ _ _ => fun _ _ _ => trivial)

theorem curve_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 5 ≤ curve θ ∧ curve θ ≤ 25 / 4 := by
  simp only [curve]; constructor <;> nlinarith

/-- **The realized first command, response-read.**  From the standard data, the realized first command's segment
has interface temperature `curve/2` at every instant of `[1, 3/2]` (`5/2` at the start, `25/8` at the end: a changing
response over a positive interval); it is a segment of the response context `σ ≤ 25/8` (the bound is attained at
`t = 3/2`), and that context fits at the bearer key (`segFit_bkey_within`).  The bearer key determines the whole
present (`ctx_determined`): fitting there hides nothing and substitutes no other member data. -/
theorem thermal_response_context {x y : OPres spec.whole}
    (hR : TReal rS.plan 1 (false, 5) wLog wDur x y) (hb : x.bearer = ⟨false, fun b _ => dat1 b⟩) :
    ∃ p : ℝ → OPres spec.whole, p 1 = x ∧ (respCtx (25 / 8)).L.Adm 1 (3 / 2) p ∧
      (∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → (p τ).σ = curve (DSetup.relTime 1 (1 / 2) τ) / 2) ∧
      (p 1).σ = 5 / 2 ∧ (p (3 / 2)).σ = 25 / 8 ∧ SegFit (respCtx (25 / 8)) rS.bkey := by
  obtain ⟨-, z, hz, -⟩ := hR
  obtain ⟨p, -, hp, hpa, hag, -⟩ := hz
  have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [e] at hp hag
  have hσ : ∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → (p τ).σ = curve (DSetup.relTime 1 (1 / 2) τ) / 2 := by
    intro τ h1 h2
    have hbt : (p τ).bearer = ⟨false, fun b _ => dat1 b⟩ := by rw [hp.1.2.1 τ h1 h2, hpa, hb]
    have hx : (p τ).x = curve (DSetup.relTime 1 (1 / 2) τ) := congrArg Prod.snd (hag τ h1 h2)
    rw [sigma_dat1 _ (hp.1.1 τ h1 h2) hbt, hx]
  refine ⟨p, hpa, ⟨hp, fun τ h1 h2 => ?_, fun _ _ _ => trivial⟩, hσ, ?_, ?_,
    rS.segFit_bkey_within (fun q => q.σ ≤ 25 / 8)⟩
  · have hm := DSetup.relTime_mem (t := 1) (d := 1 / 2) (by norm_num) h1 (by linarith)
    show (p τ).σ ≤ 25 / 8
    rw [hσ τ h1 h2]
    linarith [(curve_mem hm.1 hm.2).2]
  · rw [hσ 1 (le_refl 1) (by norm_num)]; norm_num [DSetup.relTime, curve]
  · rw [hσ (3 / 2) (by norm_num) (le_refl _)]; norm_num [DSetup.relTime, curve]

/-- **The limit: the driver-level key cannot carry a response question.**  The response context `σ ≤ 3` does not fit
the key *(organization, hot end)*: the inherited segment from the other data `xC` stays in it, the inherited start
`seg1 1` has the same key and is in it, but every segment from `seg1 1` with the same hot-end profile is the standard
family, whose interface temperature reaches `25/8 > 3` at `t = 3/2`. -/
theorem thermal_driver_key_inadequate : ¬ SegFit (respCtx 3) rS.key := by
  intro hs
  obtain ⟨p, hp, hp0, hag, -, -⟩ := thermal_data_changes_settlement
  have hpb : ∀ t, 1 ≤ t → t ≤ 3 / 2 → (p t).bearer = xC.bearer := fun t h1 h2 => by
    rw [hp.1.2.1 t h1 h2, hp0]
  have hpw : (respCtx 3).L.Adm 1 (3 / 2) p := by
    refine ⟨hp, fun t h1 h2 => ?_, fun _ _ _ => trivial⟩
    show (p t).σ ≤ 3
    rw [sigma_C (p t) (hp.1.1 t h1 h2) (hpb t h1 h2)]
    have hx : (p t).x = 4 + t ^ 2 := congrArg Prod.snd (hag t h1 h2)
    rw [hx]; nlinarith
  have hx' : (respCtx 3).Φ (seg1 1) :=
    ⟨⟨seg1_valid 1, κt_dat1 false⟩, show (seg1 1).σ ≤ 3 by norm_num [seg1, Opt3Spec.pres]⟩
  have hkey : rS.key (seg1 1) = rS.key (p 1) := by
    rw [hp0]; rfl
  obtain ⟨p', hp', hp'1, hag'⟩ := hs (by norm_num : (1 : ℝ) ≤ 3 / 2) hpw (seg1 1) hx' hkey
  have h1 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hb' : (p' (3 / 2)).bearer = ⟨false, fun b _ => dat1 b⟩ := by
    rw [hp'.1.1.2.1 (3 / 2) h1 (le_refl _), hp'1]; rfl
  have hx2 : (p' (3 / 2)).x = 4 + (3 / 2) ^ 2 :=
    (congrArg Prod.snd (hag' (3 / 2) h1 (le_refl _))).trans (congrArg Prod.snd (hag (3 / 2) h1 (le_refl _)))
  have hσ := sigma_dat1 _ (hp'.1.1.1 (3 / 2) h1 (le_refl _)) hb'
  have hle : (p' (3 / 2)).σ ≤ 3 := hp'.2.1 (3 / 2) h1 (le_refl _)
  rw [hσ, hx2] at hle
  norm_num at hle

/-- **One response question, two boundaries.**  The context `σ ≤ 3` fits the bearer key and does not fit the driver
key; composed with the heater, the response-reading joint fits at *(bearer key, heater)*. -/
theorem thermal_same_question :
    SegFit (respCtx 3) rS.bkey ∧ EvFit (respCtx 3) rS.bkey ∧ ¬ SegFit (respCtx 3) rS.key ∧
      SegFit (pairDyn (respCtx 3) heater rS.bkey id (fun k e => k.2 = e)) (pairKey rS.bkey id) ∧
      EvFit (pairDyn (respCtx 3) heater rS.bkey id (fun k e => k.2 = e)) (pairKey rS.bkey id) :=
  ⟨rS.segFit_bkey_within _, rS.evFit_bkey_within _, thermal_driver_key_inadequate,
    segFit_pair (rS.segFit_bkey_within _) (env_segFit 2 3 _),
    evFit_pair (rS.evFit_bkey_within _) (env_evFit 2 3 _)⟩

/-- **The response-reading context inside the composed system, on the joint schedule.**  From a standard-data start
at hot end `5` with the heater at `5`, the realized joint history's first common segment is a segment of the
RESPONSE-READING JOINT (interface temperature at most `25/8` at every instant, coupled to the heater at the bearer key):
a realized joint run over `[1, 3/2]` ending with interface temperature `25/8` and heater `25/4`. -/
theorem thermal_joint_response_run (x₁ : OPres spec.whole) (hx₁ : rS.ctx.Φ x₁) (hk : rS.key x₁ = (false, 5))
    (hb : x₁.bearer = ⟨false, fun b _ => dat1 b⟩) :
    ∃ w : OPres spec.whole × ℝ,
      Run (pairDyn (respCtx (25 / 8)) heater rS.bkey id (fun k e => k.2 = e)) 1 (3 / 2) (x₁, 5) w ∧
        w.1.σ = 25 / 8 ∧ w.2 = 25 / 4 := by
  obtain ⟨m, y, -, h1, h2, -, -, -⟩ := thermal_joint_run x₁ hx₁ hk
  obtain ⟨-, z, hz, -⟩ := h1
  obtain ⟨p, -, hp, hpa, hag, -⟩ := hz
  obtain ⟨-, z', hz', -⟩ := h2
  obtain ⟨h, -, hh, hha, hagh, -⟩ := hz'
  have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [e] at hp hag hh hagh
  have hx : ∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → (p τ).x = curve (DSetup.relTime 1 (1 / 2) τ) :=
    fun τ h1 h2 => congrArg Prod.snd (hag τ h1 h2)
  have hσ : ∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → (p τ).σ = curve (DSetup.relTime 1 (1 / 2) τ) / 2 := by
    intro τ h1 h2
    have hbt : (p τ).bearer = ⟨false, fun b _ => dat1 b⟩ := by rw [hp.1.2.1 τ h1 h2, hpa, hb]
    rw [sigma_dat1 _ (hp.1.1 τ h1 h2) hbt, hx τ h1 h2]
  have hjoint : (pairDyn (respCtx (25 / 8)) heater rS.bkey id (fun k e => k.2 = e)).L.Adm 1 (3 / 2)
      (fun t => (p t, h t)) := by
    refine ⟨⟨hp, fun τ h1 h2 => ?_, fun _ _ _ => trivial⟩, hh, fun τ h1 h2 => ?_⟩
    · have hm := DSetup.relTime_mem (t := 1) (d := 1 / 2) (by norm_num) h1 (by linarith)
      show (p τ).σ ≤ 25 / 8
      rw [hσ τ h1 h2]
      linarith [(curve_mem hm.1 hm.2).2]
    · show (p τ).x = h τ
      rw [hx τ h1 h2]
      exact (hagh τ h1 h2).symm
  have r := Run.seg (by norm_num : (1 : ℝ) ≤ 3 / 2) hjoint
  refine ⟨(p (3 / 2), h (3 / 2)), by simpa [hpa, hha] using r, ?_, ?_⟩
  · rw [hσ (3 / 2) (by norm_num) (le_refl _)]; norm_num [DSetup.relTime, curve]
  · have e4 : h (3 / 2) = curve (DSetup.relTime 1 (1 / 2) (3 / 2)) := hagh (3 / 2) (by norm_num) (le_refl _)
    show h (3 / 2) = 25 / 4
    rw [e4]
    norm_num [DSetup.relTime, curve]

/-! ## Substitution and replacement with the heater kept -/

/-- **Member-data substitution, heater kept exactly, word kept.**  From a standard-data start (interface temperature
`5/2`), the joint realization of the two logs transfers to the start `xC` with OTHER member data (path 1 conductance
`3`; same key; interface temperature `5/4`): the heater's start and end presents are identical — the heater cannot
tell — and the substituted whole's realization is a timed realization of the SAME input word and schedule. -/
theorem thermal_substitute_member_data (x₁ : OPres spec.whole) (hx₁ : rS.ctx.Φ x₁) (hk : rS.key x₁ = (false, 5))
    (hb : x₁.bearer = ⟨false, fun b _ => dat1 b⟩) :
    ∃ (m : List (KPiece ℝ ((Bool × ℝ) × ℝ))) (y : OPres spec.whole × ℝ) (y₁' : OPres spec.whole),
      Realizes jD (pairKey rS.key id) m (x₁, 5) y ∧ Realizes jD (pairKey rS.key id) m (xC, 5) (y₁', y.2) ∧
      TReal rS.plan 1 (false, 5) wLog jDur xC y₁' ∧ rS.key y₁' = rS.key y.1 ∧
      x₁.σ = 5 / 2 ∧ xC.σ = 5 / 4 := by
  obtain ⟨m, hal, hc, hev⟩ := th_align
  have hx : jD.Φ (x₁, 5) :=
    ⟨hx₁, show (0 : ℝ) ≤ 5 by norm_num, show (rS.key x₁).2 = 5 from congrArg Prod.snd hk⟩
  obtain ⟨y, -, -, hJ, -, -⟩ := joint_of_hists rS.plan hPlan rS.segFit rS.evFit
    (env_segFit 2 3 _) (env_evFit 2 3 _) wLog_hist hLog_hist wLog_sched_joint hLog_sched
    (by norm_num [jDur, hDur]) hal hc (x₁, 5) hx hk rfl
  have hkC : rS.key xC = (false, 5) := by
    show ((false : Bool), (4 + 1 ^ 2 : ℝ)) = (false, 5); norm_num
  obtain ⟨y₁', ht, hJ', hy'⟩ := joint_lift_words rS.plan hPlan rS.segFit rS.evFit wLog_hist wLog_sched_joint
    hal hev hJ hk rfl xC ⟨xC_valid, κt_datC⟩ hkC
  have hx5 : x₁.x = 5 := congrArg Prod.snd hk
  refine ⟨m, y, y₁', hJ, hJ', ht, hy', ?_, ?_⟩
  · rw [sigma_dat1 x₁ hx₁.1 hb, hx5]
  · rw [sigma_C xC xC_valid rfl]; show (4 + 1 ^ 2 : ℝ) / 4 = 5 / 4; norm_num

/-- **Exact replacement of the whole by its trace machine, heater concrete** (driver-level key: endpoint/run relation
only; it does not carry response questions — see `thermal_same_question`). -/
theorem thermal_exact_replacement (a c : ℝ) (X Y : (Bool × ℝ) × ℝ) :
    PRun rS.ctx heater rS.key id hC a c X Y ↔ Run (pairR rS.ctx heater rS.key id hC rS.segFit) a c X Y :=
  pRun_iff_pairR rS.segFit rS.evFit a c X Y

end

end ASIInterp.TimedInputCompositionThermal
