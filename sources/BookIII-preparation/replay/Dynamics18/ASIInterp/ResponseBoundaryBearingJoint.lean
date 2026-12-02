import ASIInterp.ResponseBoundaryBearing

/-!
# ASIInterp.ResponseBoundaryBearingJoint — the footing and its supply through admission, settlement-read

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Sections C–D (bearing use).  Uses the MathDev17 supply, logs and schedules of
`ASIInterp.TimedInputCompositionBearing` (`supply`, `sPlan`, `pLog`, `bDur'`, `sLog`, `sDur`, `sr1`, `sr2`, `bC`), the
inherited families `bpres1`, `bpres2` (settlements `bs1`, `bs2`) of `ASIInterp.BearingFeedback`, and the response summary
`bR` of `ASIInterp.ResponseBoundaryBearing`, without change.

## The history (explicit, from the generic constructors)

From the standard start `b0` (base `1`, contact `(1,1)`, drive `0`):

* `[0, 8]`: the drive ramps `0 → 2` (`p1`); the present is `bpres1 (τ/4)`: settlement `2u/3` until the contact engages at
  drive `3/2` (`τ = 6`, settlement `1`), then `(2u+2)/5` — the **contact kink**; settlement `6/5` at drive `2`;
* `t = 8`: member 2 is admitted with the fixed entrant `(1, 0)` (`y2`); the drive is kept at `2`, the settlement drops
  `6/5 → 4/5`, the pooled law gains the linear term `σ`;
* `[8, 12]`: the drive ramps `2 → 3` (`p2`); the present is `bpres2`: settlement `2u/5` until the contact engages again at
  drive `5/2` (`τ = 10`, settlement `1`), then `(2u+2)/7`; settlement `8/7` at drive `3` — a second kink.

The supply follows its own log (`sr1`, then `sr2`) and idles at the admission.

## Results

* `bearing_joint_response` (**Section D**): the response-key joint pieces are ONE realization inside the
  settlement-reading context `Bσ` (settlement at most `6/5`, coupling `drive = supply`) and an actual contextual run over
  `[0, 12]`; the footing realizes its MathDev17 word `pLog` on `bDur'`, the supply its own log; both side responses of the
  admission and both kinks are explicit.
* `bearing_full_replacement` (**C-join, full history; a machinery exercise, not a member substitution**) from a
  response-key-equivalent start whose only difference is member 0's second field, which no member law reads.
* `bearing_cut_after_admission`: the history passes through ONE joint present at the admission boundary.
* `bearing_substitution` (**C-join, after admission; genuine substitution**): the post-admission continuation is realized
  from `bB` — base `3/2`, contacts `(1,1)`, `(1/2, 0)`, the same pooled law — with the same suffix word, the supply kept;
  base stiffness and base reaction differ (`3/2`, `6/5` against `1`, `4/5`), and the substituted footing ALSO engages
  the contact at drive `5/2` (settlement `1` at `τ = 10`, a present ON the substituted run: it starts the remaining
  suffix piece that ends at the substituted end `y'`): the kink is a consequence of the retained summary.  `bB` carries
  member-2 datum `(1/2, 0)`, an `ini`-admissible but non-fixed entrant (see the entrant disclosure in
  `ASIInterp.ResponseBoundaryBearing`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ResponseBoundaryBearingJoint

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput ASIMath.ResponseBoundary
open ASIInterp.BearingR ASIInterp.BearingTrace ASIInterp.BearingFeedback ASIInterp.TimedInputBearing
open ASIInterp.TimedInputCompositionBearing ASIInterp.ResponseBoundaryBearing

noncomputable section

abbrev RK : Type := ((Bool × ℝ) × (ℝ → ℝ)) × ℝ

abbrev bCR (k : RK) (e : ℝ) : Prop := bC (bR.toKey k) e

/-- **The settlement-reading context**: settlement at most `6/5`. -/
def Bσ : BCtx RK ℝ where
  κ := fun k => k.1.2 ≤ 6 / 5
  J := Throughout (fun _ => True)
  unit := fun _ _ _ => fun _ _ _ => trivial

abbrev ctxJ : Dyn ℝ (OPres spec.whole × ℝ) := ctxC bFeed.ctx supply bR.key id bCR Bσ

abbrev datF : Asg spec.whole.St (spec.whole.mem false) := fun b _ => dat b

/-! ## The footing's history, constructed -/

theorem b0_u : bFeed.u b0 = 0 := by rw [bFeed_u]; simp [b0, Opt3Spec.pres]

/-- The supply-side (relative-time) profiles read in absolute time. -/
theorem prof1 (τ : ℝ) : 0 + (2 - 0) * DSetup.relTime 0 8 τ = τ / 4 := by
  simp only [DSetup.relTime]; ring

theorem prof2 (τ : ℝ) : 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 τ = 2 + (τ - 8) / 4 := by
  simp only [DSetup.relTime]; ring

theorem ex_p1 : ∃ p : ℝ → OPres spec.whole, bFeed.ctx.L.Adm 0 (0 + 8) p ∧ p 0 = b0 ∧
    ∀ τ, 0 ≤ τ → τ ≤ 0 + 8 → (p τ).bearer = b0.bearer ∧ bFeed.u (p τ) = 0 + (2 - 0) * DSetup.relTime 0 8 τ :=
  exists_seg_from b0_formed (by norm_num) _ (by rw [prof1, bFeed_u]; simp [b0, Opt3Spec.pres])
    (fun τ h1 _ => show (0 : ℝ) ≤ _ by rw [prof1]; linarith)
    (fun s τ hs hst ht => bFeed.prof_corridor (by norm_num) pLog_sched'.1.2.2 s τ hs hst ht)

def p1 : ℝ → OPres spec.whole := Classical.choose ex_p1

theorem p1_spec : bFeed.ctx.L.Adm 0 (0 + 8) p1 ∧ p1 0 = b0 ∧
    ∀ τ, 0 ≤ τ → τ ≤ 0 + 8 → (p1 τ).bearer = b0.bearer ∧ bFeed.u (p1 τ) = 0 + (2 - 0) * DSetup.relTime 0 8 τ :=
  Classical.choose_spec ex_p1

/-- The constructed first segment IS the inherited family `bpres1` at drive `τ/4`. -/
theorem p1_eq (τ : ℝ) (h1 : 0 ≤ τ) (h2 : τ ≤ 0 + 8) : p1 τ = bpres1 (τ / 4) := by
  have hbt : (p1 τ).bearer = ⟨false, fun b _ => dat b⟩ := (p1_spec.2.2 τ h1 h2).1
  refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1) (Λ := 1)
    (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (bFeed.ctx.formed p1_spec.1 τ h1 h2).1
    (bpres1_valid (by linarith)) (by rw [hbt]; rfl) (by rw [hbt]; exact κb_dat false) ?_
  have := (p1_spec.2.2 τ h1 h2).2
  rw [prof1] at this
  exact this.trans (bpres1_drive _).symm

def z1 : OPres spec.whole := p1 (0 + 8)

theorem z1_formed : bFeed.ctx.Φ z1 := bFeed.ctx.formed p1_spec.1 _ (by norm_num) (le_refl _)

theorem z1_bearer : z1.bearer = ⟨false, datF⟩ := (p1_spec.2.2 _ (by norm_num) (le_refl _)).1

theorem z1_u : bFeed.u z1 = 2 := by
  rw [z1, (p1_spec.2.2 _ (by norm_num) (le_refl _)).2, prof1]; norm_num

theorem ex_y2 : ∃ y : OPres spec.whole, bFeed.ctx.E z1 y ∧ y.bearer = ⟨true, spec.extend datF ((1 : ℝ), (0 : ℝ))⟩ ∧
    bFeed.u y = bFeed.u z1 :=
  exists_admit_with bR z1_formed datF z1_bearer (show ini ((1 : ℝ), (0 : ℝ)) by simp [ini])

def y2 : OPres spec.whole := Classical.choose ex_y2

theorem y2_spec : bFeed.ctx.E z1 y2 ∧ y2.bearer = ⟨true, spec.extend datF ((1 : ℝ), (0 : ℝ))⟩ ∧
    bFeed.u y2 = bFeed.u z1 :=
  Classical.choose_spec ex_y2

theorem y2_formed : bFeed.ctx.Φ y2 := (bFeed.ctx.ev_valid y2_spec.1).2

theorem y2_u : bFeed.u y2 = 2 := y2_spec.2.2.trans z1_u

theorem y2_bearer : y2.bearer = ⟨true, fun b _ => dat b⟩ := by rw [y2_spec.2.1, bearing_extend_dat]

theorem ex_p2 : ∃ p : ℝ → OPres spec.whole, bFeed.ctx.L.Adm (0 + 8 + 0) (0 + 8 + 0 + 4) p ∧ p (0 + 8 + 0) = y2 ∧
    ∀ τ, 0 + 8 + 0 ≤ τ → τ ≤ 0 + 8 + 0 + 4 →
      (p τ).bearer = y2.bearer ∧ bFeed.u (p τ) = 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 τ :=
  exists_seg_from y2_formed (by norm_num) _ (by rw [prof2, y2_u]; norm_num)
    (fun τ h1 _ => show (0 : ℝ) ≤ _ by rw [prof2]; linarith)
    (fun s τ hs hst ht => bFeed.prof_corridor (by norm_num) pLog_sched'.2.2.1.2.2 s τ hs hst ht)

def p2 : ℝ → OPres spec.whole := Classical.choose ex_p2

theorem p2_spec : bFeed.ctx.L.Adm (0 + 8 + 0) (0 + 8 + 0 + 4) p2 ∧ p2 (0 + 8 + 0) = y2 ∧
    ∀ τ, 0 + 8 + 0 ≤ τ → τ ≤ 0 + 8 + 0 + 4 →
      (p2 τ).bearer = y2.bearer ∧ bFeed.u (p2 τ) = 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 τ :=
  Classical.choose_spec ex_p2

/-- The constructed post-admission segment IS the inherited family `bpres2`. -/
theorem p2_eq (τ : ℝ) (h1 : 0 + 8 + 0 ≤ τ) (h2 : τ ≤ 0 + 8 + 0 + 4) : p2 τ = bpres2 (2 + (τ - 8) / 4) := by
  have hbt : (p2 τ).bearer = ⟨true, fun b _ => dat b⟩ := (p2_spec.2.2 τ h1 h2).1.trans y2_bearer
  refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1) (Λ := 1)
    (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (bFeed.ctx.formed p2_spec.1 τ h1 h2).1
    (bpres2_valid (by norm_num at h1; linarith)) (by rw [hbt]; rfl) (by rw [hbt]; exact κb_dat true) ?_
  have := (p2_spec.2.2 τ h1 h2).2
  rw [prof2] at this
  exact this.trans (bpres2_drive _).symm

theorem y2_eq : y2 = bpres2 2 := by
  have := p2_eq (0 + 8 + 0) (le_refl _) (by norm_num)
  rw [p2_spec.2.1] at this
  rw [this]; norm_num

def yE : OPres spec.whole := p2 (0 + 8 + 0 + 4)

/-! ## The settlement along the history -/

theorem sigma_bpres1 (u : ℝ) : (bpres1 u).σ = bs1 u := rfl

theorem sigma_bpres2 (u : ℝ) : (bpres2 u).σ = bs2 u := rfl

theorem sigma_p1 (τ : ℝ) (h1 : 0 ≤ τ) (h2 : τ ≤ 0 + 8) : (p1 τ).σ = bs1 (τ / 4) := by
  rw [p1_eq τ h1 h2]; rfl

theorem sigma_p2 (τ : ℝ) (h1 : 0 + 8 + 0 ≤ τ) (h2 : τ ≤ 0 + 8 + 0 + 4) : (p2 τ).σ = bs2 (2 + (τ - 8) / 4) := by
  rw [p2_eq τ h1 h2]; rfl

theorem sigma_z1 : z1.σ = 6 / 5 := by
  rw [z1, sigma_p1 _ (by norm_num) (le_refl _)]; norm_num [bs1]

theorem sigma_y2 : y2.σ = 4 / 5 := by
  rw [y2_eq, sigma_bpres2]; norm_num [bs2]

theorem sigma_yE : yE.σ = 8 / 7 := by
  rw [yE, sigma_p2 _ (by norm_num) (le_refl _)]; norm_num [bs2]

theorem bs2_le {u : ℝ} (h3 : u ≤ 3) : bs2 u ≤ 6 / 5 := by
  unfold bs2
  split_ifs with h
  · linarith
  · linarith

/-! ## Pieces -/

def W1 : List (KPiece ℝ RK) :=
  [KPiece.seg 0 (0 + 8) (fun τ => bR.key (p1 τ)), KPiece.evt (0 + 8) (bR.key z1) (bR.key y2)]

def W2 : List (KPiece ℝ RK) :=
  [KPiece.seg (0 + 8 + 0) (0 + 8 + 0 + 4) (fun τ => bR.key (p2 τ))]

theorem W1_real : Realizes bFeed.ctx bR.key W1 b0 y2 :=
  ⟨p1, by norm_num, p1_spec.1, p1_spec.2.1, fun _ _ _ => rfl, y2, y2_spec.1, rfl, rfl, rfl, y2_formed⟩

theorem W2_real : Realizes bFeed.ctx bR.key W2 y2 yE :=
  ⟨p2, by norm_num, p2_spec.1, p2_spec.2.1, fun _ _ _ => rfl, rfl,
    bFeed.ctx.formed p2_spec.1 _ (by norm_num) (le_refl _)⟩

def S1 : List (KPiece ℝ ℝ) := envPieces 0 8 0 sr1 2

def S2 : List (KPiece ℝ ℝ) := envPieces (0 + 8) 4 2 sr2 3

theorem S1_real : Realizes supply id S1 0 2 := by
  have hk := envKrun (1 / 4) (1 / 2) (fun d : ℝ => 0 ≤ d) (t := 0) (d := 8) (u := 0) (f := sr1) (v := 2)
    sLog_hist.2.1 sLog_sched.1
  obtain ⟨y, hy, hyk⟩ := krun_lift (env_segFit (1 / 4) (1 / 2) _) (env_evFit (1 / 4) (1 / 2) _) _ _ _ (0 : ℝ) hk
    (show (0 : ℝ) ≤ 0 by norm_num) rfl
  have : y = 2 := hyk
  rw [this] at hy
  exact hy

theorem S2_real : Realizes supply id S2 2 3 := by
  have hk := envKrun (1 / 4) (1 / 2) (fun d : ℝ => 0 ≤ d) (t := 0 + 8) (d := 4) (u := 2) (f := sr2) (v := 3)
    sLog_hist.2.2.2.1 sLog_sched.2.1
  obtain ⟨y, hy, hyk⟩ := krun_lift (env_segFit (1 / 4) (1 / 2) _) (env_evFit (1 / 4) (1 / 2) _) _ _ _ (2 : ℝ) hk
    (show (0 : ℝ) ≤ 2 by norm_num) rfl
  have : y = 3 := hyk
  rw [this] at hy
  exact hy

def J1 : List (KPiece ℝ (RK × ℝ)) :=
  [KPiece.seg 0 (0 + 8) (fun t => (bR.key (p1 t), sr1 (DSetup.relTime 0 8 t))),
    KPiece.evt (0 + 8) (bR.key z1, sr1 (DSetup.relTime 0 8 (0 + 8))) (bR.key y2, sr1 (DSetup.relTime 0 8 (0 + 8)))]

def J2 : List (KPiece ℝ (RK × ℝ)) :=
  [KPiece.seg (0 + 8 + 0) (0 + 8 + 0 + 4) (fun t => (bR.key (p2 t), sr2 (DSetup.relTime (0 + 8) 4 t)))]

theorem J1_align : Align (bR.key b0) (0 : ℝ) (bR.key y2) (2 : ℝ) W1 S1 J1 :=
  Align.seg rfl rfl (by rw [p1_spec.2.1]) (by norm_num [DSetup.relTime, sr1])
    (Align.ev₁ rfl (Align.nil rfl (by norm_num [DSetup.relTime, sr1])))

theorem J1_compat : JCompat bCR J1 := by
  refine ⟨fun t h1 h2 => ?_, ?_, ?_, trivial⟩
  · show bFeed.u (p1 t) = sr1 (DSetup.relTime 0 8 t)
    rw [(p1_spec.2.2 t h1 h2).2]; simp only [sr1]; ring
  · show bFeed.u z1 = sr1 (DSetup.relTime 0 8 (0 + 8))
    rw [z1_u]; norm_num [DSetup.relTime, sr1]
  · show bFeed.u y2 = sr1 (DSetup.relTime 0 8 (0 + 8))
    rw [y2_u]; norm_num [DSetup.relTime, sr1]

theorem J1_ctx : PieceCtx Bσ.κ Bσ.J (bR.key b0, (0 : ℝ)) J1 := by
  refine ⟨fun t h1 h2 => ?_, fun _ _ _ => trivial, ?_, ?_, ?_⟩
  · show (p1 t).σ ≤ 6 / 5
    rw [sigma_p1 t h1 h2]
    exact bs1_le (by linarith) (by norm_num at h2; linarith)
  · show z1.σ ≤ 6 / 5
    rw [sigma_z1]
  · show y2.σ ≤ 6 / 5
    rw [sigma_y2]; norm_num
  · show y2.σ ≤ 6 / 5
    rw [sigma_y2]; norm_num

theorem J2_align : Align (bR.key y2) (2 : ℝ) (bR.key yE) (3 : ℝ) W2 S2 J2 :=
  Align.seg (by norm_num) (by norm_num) (by rw [p2_spec.2.1]) (by norm_num [DSetup.relTime, sr2])
    (Align.nil rfl (by norm_num [DSetup.relTime, sr2]))

theorem J2_compat : JCompat bCR J2 := by
  refine ⟨fun t h1 h2 => ?_, trivial⟩
  show bFeed.u (p2 t) = sr2 (DSetup.relTime (0 + 8) 4 t)
  rw [(p2_spec.2.2 t h1 h2).2, add_zero]; simp only [sr2]; ring

theorem J2_ctx : PieceCtx Bσ.κ Bσ.J (bR.key y2, (2 : ℝ)) J2 := by
  refine ⟨fun t h1 h2 => ?_, fun _ _ _ => trivial, ?_⟩
  · show (p2 t).σ ≤ 6 / 5
    rw [sigma_p2 t h1 h2]
    exact bs2_le (by norm_num at h2; linarith)
  · show yE.σ ≤ 6 / 5
    rw [sigma_yE]; norm_num

theorem J1_real : Realizes ctxJ (pairKey bR.key id) J1 (b0, 0) (y2, 2) := by
  have hJ := pair_assemble J1_align J1_compat W1_real S1_real rfl rfl
    (show bFeed.u b0 = 0 by rw [bFeed_u]; simp [b0, Opt3Spec.pres])
  exact (ctxC_realizes_iff Bσ J1 _ _).2 ⟨hJ, J1_ctx⟩

theorem J2_real : Realizes ctxJ (pairKey bR.key id) J2 (y2, 2) (yE, 3) := by
  have hJ := pair_assemble J2_align J2_compat W2_real S2_real rfl rfl (show bFeed.u y2 = 2 from y2_u)
  exact (ctxC_realizes_iff Bσ J2 _ _).2 ⟨hJ, J2_ctx⟩

theorem chain_J1 : KChain 0 J1 (0 + 8) := by
  have hc : KChain 0 W1 (0 + 8) := ⟨rfl, rfl, rfl⟩
  exact align_chain J1_align hc ⟨rfl, rfl⟩

theorem chain_J2 : KChain (0 + 8) J2 (0 + 8 + 0 + 4) := by
  have hc : KChain (0 + 8) W2 (0 + 8 + 0 + 4) := by
    show (0 : ℝ) + 8 = 0 + 8 + 0 ∧ (0 : ℝ) + 8 + 0 + 4 = 0 + 8 + 0 + 4
    exact ⟨by norm_num, rfl⟩
  exact align_chain J2_align hc (by
    show (0 : ℝ) + 8 = 0 + 8 ∧ (0 : ℝ) + 8 + 4 = 0 + 8 + 0 + 4
    exact ⟨rfl, by norm_num⟩)

theorem W_pagree : PAgree ((W1 ++ W2).map (KPiece.map bR.toKey)) (flat bFeed.plan 0 (false, 0) pLog bDur') := by
  refine ⟨rfl, rfl, fun t h1 h2 => ?_, rfl, ?_, ?_, rfl, rfl, fun t h1 h2 => ?_, trivial⟩
  · show bFeed.key (p1 t) = (false, 0 + (2 - 0) * DSetup.relTime 0 8 t)
    exact Prod.ext (congrArg Sigma.fst (p1_spec.2.2 t h1 h2).1) (p1_spec.2.2 t h1 h2).2
  · show bFeed.key z1 = (false, 2)
    exact Prod.ext (congrArg Sigma.fst z1_bearer) z1_u
  · show bFeed.key y2 = (true, 2)
    exact Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u
  · show bFeed.key (p2 t) = (true, 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 t)
    exact Prod.ext ((congrArg Sigma.fst (p2_spec.2.2 t h1 h2).1).trans (congrArg Sigma.fst y2_spec.2.1))
      (p2_spec.2.2 t h1 h2).2

/-! ## Section D: the settlement-read joint history through admission -/

/-- **The footing and its supply, settlement-read, through the admission (Section D).**  ONE realization of the joint
response-key pieces inside the settlement-reading context (settlement at most `6/5`) and an actual run of the contextual
joint over `[0, 12]`; the footing realizes its MathDev17 word `pLog` on `bDur'`, the supply its own log.  Along it: the
contact kink before admission (settlement `1` at drive `3/2`, `τ = 6`; not affine on `[0, 8]`); at the admission the
drive and supply are kept at `2` while the settlement drops `6/5 → 4/5`; after it the second kink (settlement `1` at drive
`5/2`, `τ = 10`; not affine on `[8, 12]`), ending at `8/7`. -/
theorem bearing_joint_response :
    Realizes ctxJ (pairKey bR.key id) (J1 ++ J2) (b0, 0) (yE, 3) ∧ Run ctxJ 0 12 (b0, 0) (yE, 3) ∧
      TReal bFeed.plan 0 (false, 0) pLog bDur' b0 yE ∧ TReal sPlan 0 (0 : ℝ) sLog sDur 0 3 ∧
      (p1 0).σ = 0 ∧ (p1 6).σ = 1 ∧ (p1 8).σ ≠ (8 / 6) * (p1 6).σ ∧
      z1.σ = 6 / 5 ∧ y2.σ = 4 / 5 ∧ bFeed.u z1 = bFeed.u y2 ∧
      (p2 10).σ = 1 ∧ 2 * (p2 10).σ ≠ y2.σ + yE.σ ∧ yE.σ = 8 / 7 := by
  have hR := (realizes_append J1 J2 _ _).2 ⟨_, J1_real, J2_real⟩
  have hch : KChain 0 (J1 ++ J2) 12 := by
    have := kchain_append J1 J2 0 (0 + 8) _ chain_J1 chain_J2
    rwa [show (0 : ℝ) + 8 + 0 + 4 = 12 by norm_num] at this
  have hW : Realizes bFeed.ctx bR.key (W1 ++ W2) b0 yE := (realizes_append W1 W2 _ _).2 ⟨y2, W1_real, W2_real⟩
  have hk0 : bFeed.key b0 = bFeed.plan.enc (false, 0) := Prod.ext rfl b0_u
  have hT := treal_refine_sound bFeed.plan bR.toKey bR.key_proj pLog_hist pLog_sched' W_pagree hW hk0
  obtain ⟨ys, hys⟩ := treal_of_hist sPlan (env_segFit (1 / 4) (1 / 2) _) (env_evFit (1 / 4) (1 / 2) _) sLog sDur 0
    (0 : ℝ) sLog_hist sLog_sched 0 (show (0 : ℝ) ≤ 0 by norm_num) rfl
  have hys3 : ys = 3 := (TReal.ends sPlan hys).2.2.2
  rw [hys3] at hys
  have e6 : (p1 6).σ = 1 := by rw [sigma_p1 6 (by norm_num) (by norm_num)]; norm_num [bs1]
  have e10 : (p2 10).σ = 1 := by rw [sigma_p2 10 (by norm_num) (by norm_num)]; norm_num [bs2]
  have e0 : (p1 0).σ = 0 := by rw [sigma_p1 0 (le_refl 0) (by norm_num)]; norm_num [bs1]
  refine ⟨hR, realizes_run _ 0 12 _ _ hch hR, hT, hys, e0, e6, ?_, sigma_z1, sigma_y2, by rw [z1_u, y2_u], e10, ?_,
    sigma_yE⟩
  · rw [sigma_p1 8 (by norm_num) (by norm_num), e6]; norm_num [bs1]
  · rw [e10, sigma_y2, sigma_yE]; norm_num

/-! ## The C-join, used -/

theorem full_align : ∃ m : List (KPiece ℝ ((Bool × ℝ) × ℝ)),
    Align (bFeed.plan.enc (false, 0)) (sPlan.enc (0 : ℝ)) (bFeed.plan.enc (endOf (false, 0) pLog))
      (sPlan.enc (endOf (0 : ℝ) sLog)) (flat bFeed.plan 0 (false, 0) pLog bDur') (flat sPlan 0 (0 : ℝ) sLog sDur) m ∧
    PAgree ((J1 ++ J2).map (KPiece.map (Prod.map bR.toKey id))) m ∧ JEvChange m := by
  refine ⟨_, Align.seg rfl rfl ?_ ?_ (Align.ev₁ ?_ (Align.seg ?_ ?_ ?_ ?_ (Align.nil ?_ ?_))), ?_, ?_⟩
  · show ((false : Bool), 0 + (2 - 0) * DSetup.relTime 0 8 0) = (false, 0)
    norm_num [DSetup.relTime]
  · show sr1 (DSetup.relTime 0 8 0) = 0
    norm_num [DSetup.relTime, sr1]
  · show ((false : Bool), (2 : ℝ)) = (false, 0 + (2 - 0) * DSetup.relTime 0 8 (0 + 8))
    norm_num [DSetup.relTime]
  · norm_num
  · norm_num
  · show ((true : Bool), 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 (0 + 8 + 0)) = (true, 2)
    norm_num [DSetup.relTime]
  · show sr2 (DSetup.relTime (0 + 8) 4 (0 + 8 + 0)) = sr1 (DSetup.relTime 0 8 (0 + 8))
    norm_num [DSetup.relTime, sr1, sr2]
  · show ((true : Bool), 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 (0 + 8 + 0 + 4)) = (true, 3)
    norm_num [DSetup.relTime]
  · show sr2 (DSetup.relTime (0 + 8) 4 (0 + 8 + 0 + 4)) = 3
    norm_num [DSetup.relTime, sr2]
  · refine ⟨rfl, rfl, fun t h1 h2 => ?_, rfl, ?_, ?_, rfl, rfl, fun t h1 h2 => ?_, trivial⟩
    · exact Prod.ext (Prod.ext (congrArg Sigma.fst (p1_spec.2.2 t h1 h2).1) (p1_spec.2.2 t h1 h2).2)
        (by show sr1 _ = sr1 _; rfl)
    · exact Prod.ext (Prod.ext (congrArg Sigma.fst z1_bearer) (p1_spec.2.2 _ (by norm_num) (le_refl _)).2) rfl
    · exact Prod.ext (Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u) rfl
    · exact Prod.ext (Prod.ext ((congrArg Sigma.fst (p2_spec.2.2 t h1 h2).1).trans (congrArg Sigma.fst y2_spec.2.1))
        (p2_spec.2.2 t h1 h2).2) rfl
  · refine ⟨fun h => ?_, trivial⟩
    have := congrArg (fun z : (Bool × ℝ) × ℝ => z.1.1) h
    simp at this

/-- A start equivalent to `b0` at the response key: member 0's second field (read by no law) is `5`. -/
def datT : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (1, 5) else dat b

def b0' : OPres spec.whole := spec.pres false datT 0 0 (fun _ => 0)

theorem b0'_formed : bFeed.ctx.Φ b0' := by
  refine ⟨?_, ⟨?_, ⟨?_, ?_⟩, fun h => ?_⟩, ?_⟩
  · show OPres.Valid _
    unfold b0'
    rw [Opt3Spec.valid_false_iff]
    simp [spec, datT, dat]
  · show (1 : ℝ) ≤ (datT 0).1; simp [datT]
  · show (0 : ℝ) < (datT 1).1; simp [datT, dat]
  · show (0 : ℝ) ≤ (datT 1).2; simp [datT, dat]
  · exact absurd h spec.not_mem_false_two
  · show (0 : ℝ) ≤ 0 + bh * 0; norm_num

theorem b0'_key : bR.key b0' = bR.key b0 := by
  show ((bFeed.key b0', bsm b0'.bearer), bFeed.sg b0'.chan) = ((bFeed.key b0, bsm b0.bearer), bFeed.sg b0.chan)
  have : bsm b0'.bearer = bsm b0.bearer := by
    funext σ
    simp only [bsm, b0', b0, Opt3Spec.pres, OPres.bearer, datT, dat]
    norm_num
  rw [this]
  rfl

/-- **The C-join through the whole history, used** (bearing). -/
theorem bearing_full_replacement :
    ∃ y' : OPres spec.whole, Realizes ctxJ (pairKey bR.key id) (J1 ++ J2) (b0', 0) (y', 3) ∧
      Run ctxJ 0 (0 + bDur'.sum) (b0', 0) (y', 3) ∧ TReal bFeed.plan 0 (false, 0) pLog bDur' b0' y' ∧
      TReal sPlan 0 (0 : ℝ) sLog sDur 0 3 ∧ bR.key y' = bR.key yE := by
  obtain ⟨m, hal, hA, hev⟩ := full_align
  have hk0 : bFeed.key b0 = bFeed.plan.enc (false, 0) := Prod.ext rfl b0_u
  exact ctx_lift_words_refined (C := bC) bFeed.plan sPlan bR.toKey bR.key_proj bR.segFit bR.evFit Bσ pLog_hist
    sLog_hist pLog_sched' sLog_sched (by norm_num [bDur', sDur]) hA hal hev bearing_joint_response.1 hk0 rfl b0'
    b0'_formed b0'_key

/-! ### Genuine member-data substitution after admission -/

theorem suffix_hist : Hist (DSetup.profAcc bFeed.Dr) (true, 2)
    [(DSetup.PCmd.follow (fun θ => 2 + (3 - 2) * θ), ((true : Bool), (3 : ℝ)))] :=
  ((hist_cons _ _ _ _ _).1 ((hist_cons _ _ _ _ _).1 pLog_hist).2.2).2.2

theorem supply_suffix_hist : Hist (envAcc (fun d : ℝ => 0 ≤ d)) (2 : ℝ) [(sr2, (3 : ℝ))] :=
  ((hist_cons _ _ _ _ _).1 sLog_hist).2.2

theorem suffix_align : ∃ m : List (KPiece ℝ ((Bool × ℝ) × ℝ)),
    Align (bFeed.plan.enc (true, 2)) (sPlan.enc (2 : ℝ))
      (bFeed.plan.enc (endOf (true, 2) [(DSetup.PCmd.follow (fun θ => 2 + (3 - 2) * θ), ((true : Bool), (3 : ℝ)))]))
      (sPlan.enc (endOf (2 : ℝ) [(sr2, (3 : ℝ))]))
      (flat bFeed.plan (0 + 8 + 0) (true, 2) [(DSetup.PCmd.follow (fun θ => 2 + (3 - 2) * θ), ((true : Bool), (3 : ℝ)))]
        [4])
      (flat sPlan (0 + 8 + 0) (2 : ℝ) [(sr2, (3 : ℝ))] [4]) m ∧
    PAgree (J2.map (KPiece.map (Prod.map bR.toKey id))) m ∧ JEvChange m := by
  refine ⟨_, Align.seg (by norm_num) (by norm_num) ?_ ?_ (Align.nil ?_ ?_), ?_, trivial⟩
  · show ((true : Bool), 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 (0 + 8 + 0)) = (true, 2)
    norm_num [DSetup.relTime]
  · show sr2 (DSetup.relTime (0 + 8 + 0) 4 (0 + 8 + 0)) = 2
    norm_num [DSetup.relTime, sr2]
  · show ((true : Bool), 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 (0 + 8 + 0 + 4)) = (true, 3)
    norm_num [DSetup.relTime]
  · show sr2 (DSetup.relTime (0 + 8 + 0) 4 (0 + 8 + 0 + 4)) = 3
    norm_num [DSetup.relTime, sr2]
  · refine ⟨rfl, rfl, fun t h1 h2 => ?_, trivial⟩
    exact Prod.ext (Prod.ext ((congrArg Sigma.fst (p2_spec.2.2 t h1 h2).1).trans
      (congrArg Sigma.fst y2_spec.2.1)) (p2_spec.2.2 t h1 h2).2) (by show sr2 _ = sr2 _; rw [add_zero])

theorem bB_key : bR.key bB = bR.key y2 := by
  have hA := (bearing_info_loss).2.2.1
  rw [← hA]
  show ((bFeed.key bA, bsm bA.bearer), bFeed.sg bA.chan) = ((bFeed.key y2, bsm y2.bearer), bFeed.sg y2.chan)
  rw [y2_bearer, bFeed_sg, bFeed_sg, sigma_y2]
  have hk : bFeed.key y2 = (true, 2) := Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u
  rw [hk]
  show (((true, 8 / 5 + bh * (4 / 5)), bsm ⟨true, fun b _ => dat b⟩), (4 / 5 : ℝ)) = _
  unfold bh
  norm_num

theorem a0_of_bearer {p : OPres spec.whole} {G : Bool} {a : Asg spec.whole.St (spec.whole.mem G)}
    (h : p.bearer = ⟨G, a⟩) : p.a 0 (Or.inl Opt3Spec.fin3_ne_02) = a 0 (Or.inl Opt3Spec.fin3_ne_02) := by
  rcases p with ⟨G', x, a', σ, r⟩
  simp only [OPres.bearer, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

theorem reaction0 {p : OPres spec.whole} (hv : p.Valid) :
    p.r 0 (Or.inl Opt3Spec.fin3_ne_02) = (p.a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * p.σ := by
  have := ((bFun.law_iff _ _ _ _ _).1 (hv.1 0 (Or.inl Opt3Spec.fin3_ne_02))).2
  simpa [bFun, breaction] using this

/-- **Genuine member-data substitution after admission, by the C-join** (bearing).  The post-admission continuation of
the actual history (from the admitted present `y2 = bpres2 2`, supply at `2`) is realized from `bB` — base `3/2`, contacts
`(1,1)` and `(1/2, 0)`, the same pooled law — inside the SAME settlement-reading context, with the SAME suffix word and
schedule, the supply's presents kept and the same response-key end value.  Base stiffness (`3/2` against `1`) and base
reaction (`6/5` against `4/5`) differ; the substituted footing engages the contact at `τ = 10` (drive `5/2`, settlement
`1`) exactly as the actual one: the kink is a consequence of the retained summary. -/
theorem bearing_substitution :
    ∃ y' : OPres spec.whole, Realizes ctxJ (pairKey bR.key id) J2 (bB, 2) (y', 3) ∧
      Run ctxJ (0 + 8 + 0) (0 + 8 + 0 + [4].sum) (bB, 2) (y', 3) ∧
      TReal bFeed.plan (0 + 8 + 0) (true, 2) [(DSetup.PCmd.follow (fun θ => 2 + (3 - 2) * θ), ((true : Bool), (3 : ℝ)))]
        [4] bB y' ∧
      TReal sPlan (0 + 8 + 0) (2 : ℝ) [(sr2, (3 : ℝ))] [4] 2 3 ∧ bR.key y' = bR.key yE ∧
      bB.a 0 (Or.inl Opt3Spec.fin3_ne_02) ≠ y2.a 0 (Or.inl Opt3Spec.fin3_ne_02) ∧
      bB.r 0 (Or.inl Opt3Spec.fin3_ne_02) ≠ y2.r 0 (Or.inl Opt3Spec.fin3_ne_02) ∧
      ∃ w : OPres spec.whole × ℝ, Run ctxJ (0 + 8 + 0) 10 (bB, 2) w ∧
        Realizes ctxJ (pairKey bR.key id) [KPiece.seg 10 (0 + 8 + 0 + 4)
          (fun t => (bR.key (p2 t), sr2 (DSetup.relTime (0 + 8) 4 t)))] w (y', 3) ∧
        w.1.σ = 1 ∧ w.2 = 5 / 2 ∧ y'.σ = 8 / 7 ∧ 2 * w.1.σ ≠ bB.σ + y'.σ := by
  obtain ⟨m, hal, hA, hev⟩ := suffix_align
  have hk : bFeed.key y2 = bFeed.plan.enc (true, 2) := Prod.ext (congrArg Sigma.fst y2_spec.2.1) y2_u
  have hya : y2.a 0 (Or.inl Opt3Spec.fin3_ne_02) = (1, 0) := by
    rw [a0_of_bearer y2_bearer]; simp [dat]
  obtain ⟨y', h1, h2, h3, h4, h5⟩ := ctx_lift_words_refined (C := bC) bFeed.plan sPlan bR.toKey bR.key_proj bR.segFit
    bR.evFit Bσ suffix_hist supply_suffix_hist pLog_sched'.2.2 (by rw [add_zero]; exact sLog_sched.2) rfl hA hal hev
    J2_real hk rfl bB
    bB_formed bB_key
  refine ⟨y', h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · rw [hya]
    show datL 0 ≠ (1, 0)
    simp [datL]
    norm_num
  · rw [reaction0 y2_formed.1, hya, sigma_y2]
    show (if (0 : Fin 3) = 0 then (6 / 5 : ℝ) else if (0 : Fin 3) = 1 then 0 else 2 / 5) ≠ 1 * (4 / 5)
    norm_num
  · have hyE : y'.σ = 8 / 7 := by
      have h5' : (bR.key y').2 = (bR.key yE).2 := congrArg Prod.snd h5
      have e1 : y'.σ = (bR.key y').2 := rfl
      have e2 : yE.σ = (bR.key yE).2 := rfl
      rw [e1, h5', ← e2]
      exact sigma_yE
    obtain ⟨w, hw, hr, hrest⟩ := realizes_seg_cut h1 (τ := 10) (by norm_num) (by norm_num)
    have hw1 : w.1.σ = 1 := by
      have := congrArg (fun k : RK × ℝ => k.1.2) hw
      simp only [pairKey] at this
      rw [show w.1.σ = (bR.key w.1).2 from rfl, this]
      show (p2 10).σ = 1
      rw [sigma_p2 10 (by norm_num) (by norm_num)]; norm_num [bs2]
    refine ⟨w, hr, hrest, hw1, ?_, hyE, ?_⟩
    · have := congrArg Prod.snd hw
      simp only [pairKey, id] at this
      rw [this]; norm_num [DSetup.relTime, sr2]
    · rw [hw1, hyE, show bB.σ = 4 / 5 from rfl]
      norm_num

/-- **The bearing history passes through ONE joint present at the admission boundary**, the actual admitted present
`y2 = bpres2 2` with the supply at `2`. -/
theorem bearing_cut_after_admission :
    Realizes ctxJ (pairKey bR.key id) J1 (b0, 0) (y2, 2) ∧ Realizes ctxJ (pairKey bR.key id) J2 (y2, 2) (yE, 3) ∧
      y2 = bpres2 2 ∧ y2.σ = 4 / 5 :=
  ⟨J1_real, J2_real, y2_eq, sigma_y2⟩

end

end ASIInterp.ResponseBoundaryBearingJoint
