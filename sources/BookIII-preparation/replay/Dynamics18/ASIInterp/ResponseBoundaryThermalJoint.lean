import ASIInterp.ResponseBoundaryThermal

/-!
# ASIInterp.ResponseBoundaryThermalJoint — the heated interface and the heater through admission, response-read

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Sections C–D (thermal use).  Uses the MathDev17 heater, logs and schedules of
`ASIInterp.TimedInputCompositionThermal` (`heater`, `hPlan`, `wLog`, `jDur`, `hLog`, `hDur`, `curve`, `ramp2`, `hC`) and
the response summary `tR` of `ASIInterp.ResponseBoundaryThermal`, without change.

## The history (explicit, constructed from the generic constructors)

From the standard start `seg1 1` (installed data `(1,0)` on every path, path 2 absent, hot end `5`, interface `5/2`):

* `[1, 3/2]`: the hot end follows the NON-AFFINE `curve` `5 → 25/4` (`p1`, built by `exists_seg_from`); the interface
  temperature is `curve/2`, rising `5/2 → 25/8`;
* `t = 3/2`: path 2 is admitted with the fixed entrant `(1, 0)` (`y2`, built by `exists_admit_with`); the hot end is
  kept at `25/4`, the interface temperature jumps `25/8 → 25/12`, the summary goes `(1,2,0) → (1,3,0)`;
* `[3/2, 11/5]`: the hot end ramps `25/4 → 8` (`p2`); the interface temperature is `ramp2/3`, rising to `8/3`.

The heater follows its own log (`curve`, then `ramp2`) and idles at the admission.

## Results

* `thermal_joint_response` (**Section D**): the response-key pieces of this history, paired with the heater's, are ONE
  realization inside the response-reading joint context `Bσ` (interface temperature at most `25/8`, coupling
  `hot end = heater`), an actual run over `[1, 11/5]`; the whole realizes its MathDev17 word `wLog` on `jDur` and the
  heater its own log; both side responses of the admission are explicit.
* `thermal_full_replacement` (**C-join, full history; a machinery exercise, not a member substitution**): from the
  response-key-equivalent start `x0'` (other installed datum on path 0 — its far-end field, which enters no flow or
  balance, only a sign condition), the SAME pieces are realized in the SAME context, the SAME word and schedule are
  realized, the heater's presents are kept, through the admission (the event is re-constructed from the new start's
  own data and the actual entrant).
* `thermal_substitution` (**C-join, after admission; genuine substitution**): the post-admission continuation is
  realized from `pS` — other installed data `(1, 3/2, 1/2)` (an `ini`-admissible but non-fixed entrant; see the
  disclosure in `ASIInterp.ResponseBoundaryThermal`), the same summary `(1,3,0)` — inside the same context, with
  the same suffix word and schedule and the heater kept; its installed path-1 conductance and path-1 heat flow differ
  from the actual history's (`3/2`, `−25/8` against `1`, `−25/12`).
* `thermal_cut_after_admission`: the actual history passes through ONE joint present at the admission boundary,
  the actual admitted present `y2` with the heater at `25/4` (reuse of `realizes_append`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ResponseBoundaryThermalJoint

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput ASIMath.ResponseBoundary
open ASIInterp.ThermalR ASIInterp.ThermalTrace ASIInterp.TimedInputCompositionThermal
open ASIInterp.ResponseBoundaryThermal

noncomputable section

/-! ## The response-reading joint -/

/-- The response key of the whole. -/
abbrev RK : Type := ((Bool × ℝ) × (ℝ × ℝ × ℝ)) × ℝ

/-- The coupling read through the projection to the old key: hot end equals heater temperature. -/
abbrev hCR (k : RK) (e : ℝ) : Prop := hC (tR.toKey k) e

/-- **The response-reading context**: the interface temperature stays at most `25/8`. -/
def Bσ : BCtx RK ℝ where
  κ := fun k => k.1.2 ≤ 25 / 8
  J := Throughout (fun _ => True)
  unit := fun _ _ _ => fun _ _ _ => trivial

/-- The response-reading joint inside the context. -/
abbrev ctxJ : Dyn ℝ (OPres spec.whole × ℝ) := ctxC rS.ctx heater tR.key id hCR Bσ

/-! ## The whole's history, constructed -/

abbrev dat1F : Asg spec.whole.St (spec.whole.mem false) := fun b _ => dat1 b

theorem x0_formed : rS.ctx.Φ (seg1 1) := ⟨seg1_valid 1, κt_dat1 false⟩

theorem x0_u : rS.u (seg1 1) = 5 := by
  show (4 + (1 : ℝ) ^ 2) = 5; norm_num

theorem curve_dr (τ : ℝ) (h1 : 1 ≤ τ) (h2 : τ ≤ 1 + 1 / 2) : 0 ≤ curve (DSetup.relTime 1 (1 / 2) τ) := by
  have hm := DSetup.relTime_mem (t := 1) (d := 1 / 2) (by norm_num) h1 h2
  linarith [(curve_mem hm.1 hm.2).1]

theorem ex_p1 : ∃ p : ℝ → OPres spec.whole, rS.ctx.L.Adm 1 (1 + 1 / 2) p ∧ p 1 = seg1 1 ∧
    ∀ τ, 1 ≤ τ → τ ≤ 1 + 1 / 2 → (p τ).bearer = (seg1 1).bearer ∧ rS.u (p τ) = curve (DSetup.relTime 1 (1 / 2) τ) :=
  exists_seg_from x0_formed (by norm_num) _ (by rw [x0_u]; norm_num [DSetup.relTime, curve]) curve_dr
    (fun s τ hs hst ht => rS.prof_corridor (by norm_num) (curve_ok 1 (false, 25 / 4)).2.2 s τ hs hst ht)

def p1 : ℝ → OPres spec.whole := Classical.choose ex_p1

theorem p1_spec : rS.ctx.L.Adm 1 (1 + 1 / 2) p1 ∧ p1 1 = seg1 1 ∧
    ∀ τ, 1 ≤ τ → τ ≤ 1 + 1 / 2 → (p1 τ).bearer = (seg1 1).bearer ∧ rS.u (p1 τ) = curve (DSetup.relTime 1 (1 / 2) τ) :=
  Classical.choose_spec ex_p1

def z1 : OPres spec.whole := p1 (1 + 1 / 2)

theorem z1_formed : rS.ctx.Φ z1 := rS.ctx.formed p1_spec.1 _ (by norm_num) (le_refl _)

theorem z1_bearer : z1.bearer = ⟨false, dat1F⟩ := (p1_spec.2.2 _ (by norm_num) (le_refl _)).1

theorem z1_u : rS.u z1 = 25 / 4 := by
  rw [z1, (p1_spec.2.2 _ (by norm_num) (le_refl _)).2]; norm_num [DSetup.relTime, curve]

theorem ex_y2 : ∃ y : OPres spec.whole, rS.ctx.E z1 y ∧ y.bearer = ⟨true, spec.extend dat1F ((1 : ℝ), (0 : ℝ))⟩ ∧
    rS.u y = rS.u z1 :=
  exists_admit_with tR z1_formed dat1F z1_bearer (show ini ((1 : ℝ), (0 : ℝ)) by simp [ini])

def y2 : OPres spec.whole := Classical.choose ex_y2

theorem y2_spec : rS.ctx.E z1 y2 ∧ y2.bearer = ⟨true, spec.extend dat1F ((1 : ℝ), (0 : ℝ))⟩ ∧ rS.u y2 = rS.u z1 :=
  Classical.choose_spec ex_y2

theorem y2_formed : rS.ctx.Φ y2 := (rS.ctx.ev_valid y2_spec.1).2

theorem y2_u : rS.u y2 = 25 / 4 := y2_spec.2.2.trans z1_u

theorem ramp2_dr (τ : ℝ) (h1 : 1 + 1 / 2 + 0 ≤ τ) (h2 : τ ≤ 1 + 1 / 2 + 0 + 7 / 10) :
    0 ≤ ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) τ) := by
  have hm := DSetup.relTime_mem (t := 1 + 1 / 2 + 0) (d := 7 / 10) (by norm_num) h1 h2
  simp only [ramp2]; nlinarith [hm.1]

theorem ex_p2 : ∃ p : ℝ → OPres spec.whole, rS.ctx.L.Adm (1 + 1 / 2 + 0) (1 + 1 / 2 + 0 + 7 / 10) p ∧ p (1 + 1 / 2 + 0) = y2 ∧
    ∀ τ, 1 + 1 / 2 + 0 ≤ τ → τ ≤ 1 + 1 / 2 + 0 + 7 / 10 →
      (p τ).bearer = y2.bearer ∧ rS.u (p τ) = ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) τ) :=
  exists_seg_from y2_formed (by norm_num) _ (by rw [y2_u]; norm_num [DSetup.relTime, ramp2]) ramp2_dr
    (fun s τ hs hst ht => rS.prof_corridor (by norm_num) wLog_sched_joint.2.2.1.2.2 s τ hs hst ht)

def p2 : ℝ → OPres spec.whole := Classical.choose ex_p2

theorem p2_spec : rS.ctx.L.Adm (1 + 1 / 2 + 0) (1 + 1 / 2 + 0 + 7 / 10) p2 ∧ p2 (1 + 1 / 2 + 0) = y2 ∧
    ∀ τ, 1 + 1 / 2 + 0 ≤ τ → τ ≤ 1 + 1 / 2 + 0 + 7 / 10 →
      (p2 τ).bearer = y2.bearer ∧ rS.u (p2 τ) = ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) τ) :=
  Classical.choose_spec ex_p2

def yE : OPres spec.whole := p2 (1 + 1 / 2 + 0 + 7 / 10)

/-! ## The response along the history (from the balance) -/

theorem tsm_y2 : tsm y2.bearer = (1, 3, 0) := by
  rw [y2_spec.2.1]
  simp only [tsm, Opt3Spec.extend, dat1F, dat1]
  norm_num

theorem sigma_p1 (τ : ℝ) (h1 : 1 ≤ τ) (h2 : τ ≤ 1 + 1 / 2) : (p1 τ).σ = curve (DSetup.relTime 1 (1 / 2) τ) / 2 := by
  rw [sigma_dat1 _ (rS.ctx.formed p1_spec.1 τ h1 h2).1 (p1_spec.2.2 τ h1 h2).1]
  rw [← rS_u, (p1_spec.2.2 τ h1 h2).2]

theorem sigma_z1 : z1.σ = 25 / 8 := by
  rw [z1, sigma_p1 _ (by norm_num) (le_refl _)]; norm_num [DSetup.relTime, curve]

theorem sigma_post {q : OPres spec.whole} (hv : q.Valid) (hb : q.bearer = y2.bearer) : q.σ = q.x / 3 := by
  have hκ : κt q.bearer := by rw [hb]; exact y2_formed.2
  rw [sigma_of_tsm q hv hκ, hb, tsm_y2]
  ring

theorem sigma_y2 : y2.σ = 25 / 12 := by
  rw [sigma_post y2_formed.1 rfl, ← rS_u, y2_u]; norm_num

theorem sigma_p2 (τ : ℝ) (h1 : 1 + 1 / 2 + 0 ≤ τ) (h2 : τ ≤ 1 + 1 / 2 + 0 + 7 / 10) :
    (p2 τ).σ = ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) τ) / 3 := by
  rw [sigma_post (rS.ctx.formed p2_spec.1 τ h1 h2).1 (p2_spec.2.2 τ h1 h2).1, ← rS_u, (p2_spec.2.2 τ h1 h2).2]

/-! ## Pieces -/

/-- The whole's response-key pieces before and at the admission. -/
def W1 : List (KPiece ℝ RK) :=
  [KPiece.seg 1 (1 + 1 / 2) (fun τ => tR.key (p1 τ)), KPiece.evt (1 + 1 / 2) (tR.key z1) (tR.key y2)]

/-- The whole's response-key pieces after the admission. -/
def W2 : List (KPiece ℝ RK) :=
  [KPiece.seg (1 + 1 / 2 + 0) (1 + 1 / 2 + 0 + 7 / 10) (fun τ => tR.key (p2 τ))]

theorem W1_real : Realizes rS.ctx tR.key W1 (seg1 1) y2 :=
  ⟨p1, by norm_num, p1_spec.1, p1_spec.2.1, fun _ _ _ => rfl, y2, y2_spec.1, rfl, rfl, rfl, y2_formed⟩

theorem W2_real : Realizes rS.ctx tR.key W2 y2 yE :=
  ⟨p2, by norm_num, p2_spec.1, p2_spec.2.1, fun _ _ _ => rfl, rfl,
    rS.ctx.formed p2_spec.1 _ (by norm_num) (le_refl _)⟩

/-- The heater's pieces of its two commands. -/
def H1 : List (KPiece ℝ ℝ) := envPieces 1 (1 / 2) 5 curve (25 / 4)

def H2 : List (KPiece ℝ ℝ) := envPieces (1 + 1 / 2) (7 / 10) (25 / 4) ramp2 8

theorem H1_real : Realizes heater id H1 5 (25 / 4) := by
  have hk := envKrun 2 3 (fun d : ℝ => 0 ≤ d) (t := 1) (d := 1 / 2) (u := 5) (f := curve) (v := 25 / 4)
    hLog_hist.2.1 hLog_sched.1
  obtain ⟨y, hy, hyk⟩ := krun_lift (env_segFit 2 3 _) (env_evFit 2 3 _) _ _ _ (5 : ℝ) hk
    (show (0 : ℝ) ≤ 5 by norm_num) rfl
  have : y = 25 / 4 := hyk
  rw [this] at hy
  exact hy

theorem H2_real : Realizes heater id H2 (25 / 4) 8 := by
  have hk := envKrun 2 3 (fun d : ℝ => 0 ≤ d) (t := 1 + 1 / 2) (d := 7 / 10) (u := 25 / 4) (f := ramp2) (v := 8)
    hLog_hist.2.2.2.1 hLog_sched.2.1
  obtain ⟨y, hy, hyk⟩ := krun_lift (env_segFit 2 3 _) (env_evFit 2 3 _) _ _ _ (25 / 4 : ℝ) hk
    (show (0 : ℝ) ≤ 25 / 4 by norm_num) rfl
  have : y = 8 := hyk
  rw [this] at hy
  exact hy

/-- The joint pieces of the prefix: common segment `[1, 3/2]`, then the admission with the heater idle. -/
def J1 : List (KPiece ℝ (RK × ℝ)) :=
  [KPiece.seg 1 (1 + 1 / 2) (fun t => (tR.key (p1 t), curve (DSetup.relTime 1 (1 / 2) t))),
    KPiece.evt (1 + 1 / 2) (tR.key z1, curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2)))
      (tR.key y2, curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2)))]

/-- The joint pieces of the suffix: common segment `[3/2, 11/5]`. -/
def J2 : List (KPiece ℝ (RK × ℝ)) :=
  [KPiece.seg (1 + 1 / 2 + 0) (1 + 1 / 2 + 0 + 7 / 10)
    (fun t => (tR.key (p2 t), ramp2 (DSetup.relTime (1 + 1 / 2) (7 / 10) t)))]

theorem J1_align : Align (tR.key (seg1 1)) (5 : ℝ) (tR.key y2) (25 / 4 : ℝ) W1 H1 J1 :=
  Align.seg rfl rfl (by rw [p1_spec.2.1]) (by norm_num [DSetup.relTime, curve])
    (Align.ev₁ rfl (Align.nil rfl (by norm_num [DSetup.relTime, curve])))

theorem J1_compat : JCompat hCR J1 := by
  refine ⟨fun t h1 h2 => ?_, ?_, ?_, trivial⟩
  · show rS.u (p1 t) = curve (DSetup.relTime 1 (1 / 2) t)
    exact (p1_spec.2.2 t h1 h2).2
  · show rS.u z1 = curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2))
    rw [z1_u]; norm_num [DSetup.relTime, curve]
  · show rS.u y2 = curve (DSetup.relTime 1 (1 / 2) (1 + 1 / 2))
    rw [y2_u]; norm_num [DSetup.relTime, curve]

theorem J1_ctx : PieceCtx Bσ.κ Bσ.J (tR.key (seg1 1), (5 : ℝ)) J1 := by
  refine ⟨fun t h1 h2 => ?_, fun _ _ _ => trivial, ?_, ?_, ?_⟩
  · show (p1 t).σ ≤ 25 / 8
    rw [sigma_p1 t h1 h2]
    have hm := DSetup.relTime_mem (t := 1) (d := 1 / 2) (by norm_num) h1 h2
    linarith [(curve_mem hm.1 hm.2).2]
  · show z1.σ ≤ 25 / 8
    rw [sigma_z1]
  · show y2.σ ≤ 25 / 8
    rw [sigma_y2]; norm_num
  · show y2.σ ≤ 25 / 8
    rw [sigma_y2]; norm_num

theorem J2_align : Align (tR.key y2) (25 / 4 : ℝ) (tR.key yE) (8 : ℝ) W2 H2 J2 :=
  Align.seg (by norm_num) (by norm_num) (by rw [p2_spec.2.1]) (by norm_num [DSetup.relTime, ramp2])
    (Align.nil rfl (by norm_num [DSetup.relTime, ramp2]))

theorem J2_compat : JCompat hCR J2 := by
  refine ⟨fun t h1 h2 => ?_, trivial⟩
  show rS.u (p2 t) = ramp2 (DSetup.relTime (1 + 1 / 2) (7 / 10) t)
  rw [(p2_spec.2.2 t h1 h2).2, add_zero]

theorem J2_ctx : PieceCtx Bσ.κ Bσ.J (tR.key y2, (25 / 4 : ℝ)) J2 := by
  refine ⟨fun t h1 h2 => ?_, fun _ _ _ => trivial, ?_⟩
  · show (p2 t).σ ≤ 25 / 8
    rw [sigma_p2 t h1 h2]
    have hm := DSetup.relTime_mem (t := 1 + 1 / 2 + 0) (d := 7 / 10) (by norm_num) h1 h2
    simp only [ramp2]; nlinarith [hm.2]
  · show yE.σ ≤ 25 / 8
    rw [yE, sigma_p2 _ (by norm_num) (le_refl _)]; norm_num [DSetup.relTime, ramp2]

theorem J1_real : Realizes ctxJ (pairKey tR.key id) J1 (seg1 1, 5) (y2, 25 / 4) := by
  have hJ := pair_assemble J1_align J1_compat W1_real H1_real rfl rfl
    (show rS.u (seg1 1) = 5 from x0_u)
  exact (ctxC_realizes_iff Bσ J1 _ _).2 ⟨hJ, J1_ctx⟩

theorem J2_real : Realizes ctxJ (pairKey tR.key id) J2 (y2, 25 / 4) (yE, 8) := by
  have hJ := pair_assemble J2_align J2_compat W2_real H2_real rfl rfl
    (show rS.u y2 = 25 / 4 from y2_u)
  exact (ctxC_realizes_iff Bσ J2 _ _).2 ⟨hJ, J2_ctx⟩

/-! ## Section D: the response-read joint history through admission -/

theorem chain_J1 : KChain 1 J1 (1 + 1 / 2) := by
  have hc : KChain 1 W1 (1 + 1 / 2) := ⟨rfl, rfl, rfl⟩
  exact align_chain J1_align hc ⟨rfl, rfl⟩

theorem chain_J2 : KChain (1 + 1 / 2) J2 (1 + 1 / 2 + 0 + 7 / 10) := by
  have hc : KChain (1 + 1 / 2) W2 (1 + 1 / 2 + 0 + 7 / 10) := by
    show (1 : ℝ) + 1 / 2 = 1 + 1 / 2 + 0 ∧ (1 : ℝ) + 1 / 2 + 0 + 7 / 10 = 1 + 1 / 2 + 0 + 7 / 10
    exact ⟨by norm_num, rfl⟩
  exact align_chain J2_align hc (by
    show (1 : ℝ) + 1 / 2 = 1 + 1 / 2 ∧ (1 : ℝ) + 1 / 2 + 7 / 10 = 1 + 1 / 2 + 0 + 7 / 10
    exact ⟨rfl, by norm_num⟩)

/-- The whole's refined pieces project to the pieces of its MathDev17 word `wLog` on `jDur`. -/
theorem W_pagree : PAgree ((W1 ++ W2).map (KPiece.map tR.toKey)) (flat rS.plan 1 (false, 5) wLog jDur) := by
  refine ⟨rfl, rfl, fun t h1 h2 => ?_, rfl, ?_, ?_, rfl, rfl, fun t h1 h2 => ?_, trivial⟩
  · show rS.key (p1 t) = (false, curve (DSetup.relTime 1 (1 / 2) t))
    refine Prod.ext ?_ (p1_spec.2.2 t h1 h2).2
    exact congrArg Sigma.fst (p1_spec.2.2 t h1 h2).1
  · show rS.key z1 = (false, 25 / 4)
    exact Prod.ext (congrArg Sigma.fst z1_bearer) z1_u
  · show rS.key y2 = (true, 25 / 4)
    exact Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u
  · show rS.key (p2 t) = (true, ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) t))
    refine Prod.ext ?_ (p2_spec.2.2 t h1 h2).2
    exact (congrArg Sigma.fst (p2_spec.2.2 t h1 h2).1).trans (congrArg Sigma.fst y2_spec.2.1)

/-- **The heated interface and the heater, response-read, through the admission (Section D).**  ONE realization of
the joint response-key pieces inside the response-reading context (interface temperature at most `25/8`) and an actual
run of the contextual joint over `[1, 11/5]`; the whole realizes its MathDev17 word `wLog` on `jDur`, the heater its own
log.  Along it: the curved first command (`curve` non-affine) with interface temperature `curve/2`; at the admission the
hot end and heater are kept at `25/4` while the interface temperature jumps `25/8 → 25/12` and the summary
`(1,2,0) → (1,3,0)`; after it the interface temperature is `ramp2/3` up to `8/3`. -/
theorem thermal_joint_response :
    Realizes ctxJ (pairKey tR.key id) (J1 ++ J2) (seg1 1, 5) (yE, 8) ∧
      Run ctxJ 1 (11 / 5) (seg1 1, 5) (yE, 8) ∧
      TReal rS.plan 1 (false, 5) wLog jDur (seg1 1) yE ∧ TReal hPlan 1 (5 : ℝ) hLog hDur 5 8 ∧
      curve (1 / 2) ≠ (curve 0 + curve 1) / 2 ∧
      (∀ τ, 1 ≤ τ → τ ≤ 3 / 2 → (p1 τ).σ = curve (DSetup.relTime 1 (1 / 2) τ) / 2) ∧
      z1.σ = 25 / 8 ∧ y2.σ = 25 / 12 ∧ rS.u z1 = rS.u y2 ∧ tsm z1.bearer = (1, 2, 0) ∧ tsm y2.bearer = (1, 3, 0) ∧
      (∀ τ, 3 / 2 ≤ τ → τ ≤ 11 / 5 → (p2 τ).σ = ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) τ) / 3) ∧
      yE.σ = 8 / 3 := by
  have hR := (realizes_append J1 J2 _ _).2 ⟨_, J1_real, J2_real⟩
  have hch : KChain 1 (J1 ++ J2) (11 / 5) := by
    have := kchain_append J1 J2 1 (1 + 1 / 2) _ chain_J1 chain_J2
    rwa [show (1 : ℝ) + 1 / 2 + 0 + 7 / 10 = 11 / 5 by norm_num] at this
  have hW : Realizes rS.ctx tR.key (W1 ++ W2) (seg1 1) yE := (realizes_append W1 W2 _ _).2 ⟨y2, W1_real, W2_real⟩
  have hT := treal_refine_sound rS.plan tR.toKey tR.key_proj wLog_hist wLog_sched_joint W_pagree hW (Prod.ext rfl x0_u)
  obtain ⟨yh, hyh⟩ := treal_of_hist hPlan (env_segFit 2 3 _) (env_evFit 2 3 _) hLog hDur 1 (5 : ℝ) hLog_hist
    hLog_sched 5 (show (0 : ℝ) ≤ 5 by norm_num) rfl
  have hyh8 : yh = 8 := (TReal.ends hPlan hyh).2.2.2
  rw [hyh8] at hyh
  refine ⟨hR, realizes_run _ 1 (11 / 5) _ _ hch hR, hT, hyh, curve_nonaffine, fun τ h1 h2 => sigma_p1 τ h1
    (by linarith), sigma_z1, sigma_y2, by rw [z1_u, y2_u], ?_, tsm_y2, fun τ h1 h2 => sigma_p2 τ (by linarith)
    (by linarith), ?_⟩
  · rw [z1_bearer]; simp only [tsm, dat1F, dat1]; norm_num
  · rw [yE, sigma_p2 _ (by norm_num) (le_refl _)]; norm_num [DSetup.relTime, ramp2]

/-- **The history passes through ONE joint present at the admission boundary**, the actual admitted present `y2`
with the heater at `25/4` (prefix/suffix through the same intermediate present, by `realizes_append`). -/
theorem thermal_cut_after_admission :
    Realizes ctxJ (pairKey tR.key id) J1 (seg1 1, 5) (y2, 25 / 4) ∧
      Realizes ctxJ (pairKey tR.key id) J2 (y2, 25 / 4) (yE, 8) ∧ tR.key y2 = (((true, 25 / 4), (1, 3, 0)), 25 / 12) :=
  ⟨J1_real, J2_real, by
    show ((rS.key y2, tsm y2.bearer), rS.sg y2.chan) = _
    rw [tsm_y2, rS_sg, sigma_y2]
    exact congrArg (fun k => ((k, ((1 : ℝ), (3 : ℝ), (0 : ℝ))), (25 / 12 : ℝ)))
      (Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u)⟩

/-! ## The C-join, used: full history and genuine post-admission substitution -/

theorem map_key (p : OPres spec.whole) (e : ℝ) : Prod.map tR.toKey id (tR.key p, e) = (rS.key p, e) := rfl

/-- The coarse joint pieces of the full history, aligned from the two MathDev17 words; the response-key joint pieces
project onto them. -/
theorem full_align : ∃ m : List (KPiece ℝ ((Bool × ℝ) × ℝ)),
    Align (rS.plan.enc (false, 5)) (hPlan.enc (5 : ℝ)) (rS.plan.enc (endOf (false, 5) wLog))
      (hPlan.enc (endOf (5 : ℝ) hLog)) (flat rS.plan 1 (false, 5) wLog jDur) (flat hPlan 1 (5 : ℝ) hLog hDur) m ∧
    PAgree ((J1 ++ J2).map (KPiece.map (Prod.map tR.toKey id))) m ∧ JEvChange m := by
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
  · refine ⟨rfl, rfl, fun t h1 h2 => ?_, rfl, ?_, ?_, rfl, rfl, fun t h1 h2 => ?_, trivial⟩
    · exact Prod.ext (Prod.ext (congrArg Sigma.fst (p1_spec.2.2 t h1 h2).1) (p1_spec.2.2 t h1 h2).2) rfl
    · exact Prod.ext (Prod.ext (congrArg Sigma.fst z1_bearer) (z1_u.trans (by norm_num [DSetup.relTime, curve]))) rfl
    · exact Prod.ext (Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u) rfl
    · exact Prod.ext (Prod.ext ((congrArg Sigma.fst (p2_spec.2.2 t h1 h2).1).trans (congrArg Sigma.fst y2_spec.2.1))
        (p2_spec.2.2 t h1 h2).2) rfl
  · refine ⟨fun h => ?_, trivial⟩
    have := congrArg (fun z : (Bool × ℝ) × ℝ => z.1.1) h
    simp at this

/-- A start equivalent to `seg1 1` at the response key: path 0's far-end field is `7` (it enters no flow or balance;
only its sign is constrained). -/
def datT : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (1, 7) else (1, 0)

def x0' : OPres spec.whole := spec.pres false datT 5 (5 / 2) (fun b => if b = 0 then 5 / 2 else -(5 / 2))

theorem x0'_formed : rS.ctx.Φ x0' := by
  refine ⟨?_, ?_⟩
  · show OPres.Valid _
    unfold x0'
    rw [Opt3Spec.valid_false_iff]
    simp [spec, datT]
    norm_num
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun h => ?_⟩ <;> simp [x0', Opt3Spec.pres, OPres.bearer, datT] <;>
      norm_num

theorem x0'_key : tR.key x0' = tR.key (seg1 1) := by
  show ((rS.key x0', tsm x0'.bearer), rS.sg x0'.chan) = ((rS.key (seg1 1), tsm (seg1 1).bearer), rS.sg (seg1 1).chan)
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) ?_
  · show (5 : ℝ) = 4 + 1 ^ 2; norm_num
  · show tsm ⟨false, fun b _ => datT b⟩ = tsm ⟨false, fun b _ => dat1 b⟩
    simp only [tsm, datT, dat1]; norm_num
  · show (5 / 2 : ℝ) = (4 + 1 ^ 2) / 2; norm_num

/-- **The C-join through the whole history, used.**  From the response-key-equivalent start `x0'` (heater at `5`):
the SAME response-key joint pieces are realized inside the SAME response-reading context, as an actual contextual run
over `[1, 11/5]`; the substituted whole realizes the MathDev17 word `wLog` on `jDur` (through the admission, with the
event lifted from the new start's own data and the actual entrant); the heater's start and end presents are kept and
it realizes its own log; the response-key end value is kept. -/
theorem thermal_full_replacement :
    ∃ y' : OPres spec.whole, Realizes ctxJ (pairKey tR.key id) (J1 ++ J2) (x0', 5) (y', 8) ∧
      Run ctxJ 1 (1 + jDur.sum) (x0', 5) (y', 8) ∧ TReal rS.plan 1 (false, 5) wLog jDur x0' y' ∧
      TReal hPlan 1 (5 : ℝ) hLog hDur 5 8 ∧ tR.key y' = tR.key yE := by
  obtain ⟨m, hal, hA, hev⟩ := full_align
  have hk : rS.key (seg1 1) = rS.plan.enc (false, 5) := Prod.ext rfl x0_u
  exact ctx_lift_words_refined (C := hC) rS.plan hPlan tR.toKey tR.key_proj tR.segFit tR.evFit Bσ wLog_hist
    hLog_hist wLog_sched_joint hLog_sched (by norm_num [jDur, hDur]) hA hal hev thermal_joint_response.1 hk rfl x0'
    x0'_formed x0'_key

/-! ### Genuine member-data substitution after admission -/

theorem suffix_hist : Hist (DSetup.profAcc rS.Dr) (true, 25 / 4) [(DSetup.PCmd.follow ramp2, ((true : Bool), (8 : ℝ)))] :=
  ((hist_cons _ _ _ _ _).1 ((hist_cons _ _ _ _ _).1 wLog_hist).2.2).2.2

theorem heater_suffix_hist : Hist (envAcc (fun d : ℝ => 0 ≤ d)) (25 / 4 : ℝ) [(ramp2, (8 : ℝ))] :=
  ((hist_cons _ _ _ _ _).1 hLog_hist).2.2

theorem suffix_align : ∃ m : List (KPiece ℝ ((Bool × ℝ) × ℝ)),
    Align (rS.plan.enc (true, 25 / 4)) (hPlan.enc (25 / 4 : ℝ))
      (rS.plan.enc (endOf (true, 25 / 4) [(DSetup.PCmd.follow ramp2, ((true : Bool), (8 : ℝ)))]))
      (hPlan.enc (endOf (25 / 4 : ℝ) [(ramp2, (8 : ℝ))]))
      (flat rS.plan (1 + 1 / 2 + 0) (true, 25 / 4) [(DSetup.PCmd.follow ramp2, ((true : Bool), (8 : ℝ)))] [7 / 10])
      (flat hPlan (1 + 1 / 2 + 0) (25 / 4 : ℝ) [(ramp2, (8 : ℝ))] [7 / 10]) m ∧
    PAgree (J2.map (KPiece.map (Prod.map tR.toKey id))) m ∧ JEvChange m := by
  refine ⟨_, Align.seg (by norm_num) (by norm_num) ?_ ?_ (Align.nil ?_ ?_), ?_, trivial⟩
  · show ((true : Bool), ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) (1 + 1 / 2 + 0))) = (true, 25 / 4)
    norm_num [DSetup.relTime, ramp2]
  · show ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) (1 + 1 / 2 + 0)) = 25 / 4
    norm_num [DSetup.relTime, ramp2]
  · show ((true : Bool), ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) (1 + 1 / 2 + 0 + 7 / 10))) = (true, 8)
    norm_num [DSetup.relTime, ramp2]
  · show ramp2 (DSetup.relTime (1 + 1 / 2 + 0) (7 / 10) (1 + 1 / 2 + 0 + 7 / 10)) = 8
    norm_num [DSetup.relTime, ramp2]
  · refine ⟨rfl, rfl, fun t h1 h2 => ?_, trivial⟩
    exact Prod.ext (Prod.ext ((congrArg Sigma.fst (p2_spec.2.2 t h1 h2).1).trans (congrArg Sigma.fst y2_spec.2.1))
      (p2_spec.2.2 t h1 h2).2) (by show ramp2 _ = ramp2 _; rw [add_zero])

/-- Post-admission substitute: installed data `(1, 3/2, 1/2)` (far ends `0`) at hot end `25/4`, interface `25/12`, flows
`(25/6, −25/8, −25/24)`. -/
def pS : OPres spec.whole :=
  spec.pres true datB (25 / 4) (25 / 12) (fun b => if b = 0 then 25 / 6 else if b = 1 then -(25 / 8) else -(25 / 24))

theorem pS_formed : rS.ctx.Φ pS := by
  refine ⟨?_, κt_datB true⟩
  show OPres.Valid _
  unfold pS
  rw [Opt3Spec.valid_true_iff]
  simp [spec, datB]
  norm_num

theorem pS_key : tR.key pS = tR.key y2 := by
  show ((rS.key pS, tsm pS.bearer), rS.sg pS.chan) = ((rS.key y2, tsm y2.bearer), rS.sg y2.chan)
  rw [tsm_y2, rS_sg y2, sigma_y2]
  have hk : rS.key y2 = (true, 25 / 4) := Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u
  rw [hk]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  show tsm ⟨true, fun b _ => datB b⟩ = (1, 3, 0)
  simp only [tsm, datB]; norm_num

theorem a1_of_bearer {p : OPres spec.whole} {G : Bool} {a : Asg spec.whole.St (spec.whole.mem G)}
    (h : p.bearer = ⟨G, a⟩) : p.a 1 (Or.inl Opt3Spec.fin3_ne_12) = a 1 (Or.inl Opt3Spec.fin3_ne_12) := by
  rcases p with ⟨G', x, a', σ, r⟩
  simp only [OPres.bearer, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

theorem flow1 {p : OPres spec.whole} (hv : p.Valid) :
    p.r 1 (Or.inl Opt3Spec.fin3_ne_12) =
      (p.a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * ((p.a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 - p.σ) := by
  have := ((tFun.law_iff _ _ _ _ _).1 (hv.1 1 (Or.inl Opt3Spec.fin3_ne_12))).2
  simpa [tFun, treaction] using this

/-- **Genuine member-data substitution after admission, by the C-join.**  The post-admission continuation of the
actual history (from the admitted present `y2`, heater at `25/4`) is realized from `pS` — other installed data with the
same summary `(1, 3, 0)` — inside the SAME response-reading context, with the SAME suffix word and schedule, the heater's
presents kept and the same response-key end value; the installed path-1 conductance (`3/2` against `1`) and the path-1
heat flow (`−25/8` against `−25/12`) of the substitute differ from those of the actual admitted present. -/
theorem thermal_substitution :
    ∃ y' : OPres spec.whole, Realizes ctxJ (pairKey tR.key id) J2 (pS, 25 / 4) (y', 8) ∧
      Run ctxJ (1 + 1 / 2 + 0) (1 + 1 / 2 + 0 + [7 / 10].sum) (pS, 25 / 4) (y', 8) ∧
      TReal rS.plan (1 + 1 / 2 + 0) (true, 25 / 4) [(DSetup.PCmd.follow ramp2, ((true : Bool), (8 : ℝ)))] [7 / 10] pS y' ∧
      TReal hPlan (1 + 1 / 2 + 0) (25 / 4 : ℝ) [(ramp2, (8 : ℝ))] [7 / 10] (25 / 4) 8 ∧ tR.key y' = tR.key yE ∧
      pS.a 1 (Or.inl Opt3Spec.fin3_ne_12) ≠ y2.a 1 (Or.inl Opt3Spec.fin3_ne_12) ∧
      pS.r 1 (Or.inl Opt3Spec.fin3_ne_12) ≠ y2.r 1 (Or.inl Opt3Spec.fin3_ne_12) := by
  obtain ⟨m, hal, hA, hev⟩ := suffix_align
  have hk : rS.key y2 = rS.plan.enc (true, 25 / 4) := Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u
  have hya : y2.a 1 (Or.inl Opt3Spec.fin3_ne_12) = (1, 0) := by
    rw [a1_of_bearer y2_spec.2.1]; simp [Opt3Spec.extend, dat1]
  obtain ⟨y', h1, h2, h3, h4, h5⟩ := ctx_lift_words_refined (C := hC) rS.plan hPlan tR.toKey tR.key_proj tR.segFit
    tR.evFit Bσ suffix_hist heater_suffix_hist wLog_sched_joint.2.2 (by rw [add_zero]; exact hLog_sched.2) rfl hA hal hev
    J2_real hk rfl pS
    pS_formed pS_key
  refine ⟨y', h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [hya]
    show datB 1 ≠ (1, 0)
    simp [datB]
    norm_num
  · rw [flow1 y2_formed.1, hya, sigma_y2]
    show -(25 / 8 : ℝ) ≠ 1 * (0 - 25 / 12)
    norm_num


end

end ASIInterp.ResponseBoundaryThermalJoint
