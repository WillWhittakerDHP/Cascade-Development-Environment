import ASIMath.TimedInput.Env
import ASIMath.TimedInput.ContextRegroup
import ASIInterp.TimedInputBearing

/-!
# ASIInterp.TimedInputCompositionBearing — the footing on a spring loading device (feedback adapter) with a supply

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Uses `ASIInterp.BearingFeedback` (`bCtx'`, `bπ'`, `bConnFits`, `bpres1`, `bs1`,
`bearing_conn_first_segment`) and the v3 `ASIInterp.TimedInputBearing` (`bSetup`, `bLog`, `bLog_hist`, `bDur`) without
change, and the generic `ASIMath.TimedInput` modules (`DSetup`, `envPlan`, `pairDyn`, `joint_of_hists`, `pRun_iff_pairR`,
`segFit_bkey_within` shared with the thermal use; `hrun_sound` used here).

## Interpretation (supplied premises; quasi-static; no actual-house warrant)

The whole is the inherited footing loaded through a spring device; its drive `load + bh σ` is the outer quantity
(the **feedback adapter**, `ConnFits.toDriven`: `bFeed = DSetup.ofSetup bSetup`, whose context and key are `bCtx'`,
`bπ'` by `rfl`).  The **supply** is a separately specified participant (`extDyn (1/4) (1/2) (0 ≤ ·)`: its state rises at a
rate in `[1/4, 1/2]`, stays nonnegative, has its own command account); its law is strictly narrower than the footing's.  The coupling is `drive = supply state`, at every
instant.  Quasi-static: no inertia, creep or friction.

## What is shown

* `bearing_v3_embeds`: the v3 supply log and its v3 realizations ARE profile-account realizations along `ofCmd`.
* `bearing_joint_run`: the whole's log (the embedded v3 log, on the slow v3 schedule: ramp `0 → 2` in 8, admit member
  2, ramp `2 → 3` in 4) and the supply's own log are realized jointly on one clock (the supply idles at admission) from
  EVERY formed class start at drive 0 with supply 0: one joint realization and one joint run over `[0, 12]`.
* `bearing_env_excludes`: a run the footing admits alone (drive `0 → 2` in 2, rate 1) has no joint run with the supply.
* `bearing_response_context`: from the standard data the realized first command (v3 schedule) IS the inherited family
  `bpres1` (settlement `bs1`, with the contact kink at drive `3/2`), it stays in the binding settlement context
  `σ ≤ 6/5`, and that context fits at the bearer key.
* `bearing_joint_response_run`: on the joint schedule, the realized first common segment IS `bpres1 (τ/4)` (contact kink
  at `τ = 6`) and is a realized run of the settlement-reading joint (settlement at most `6/5`, supply coupled at the
  bearer key) over `[0, 8]`.  (`bearing_response_context` is the same question on the whole's stand-alone v3 schedule,
  which the joint excludes.)
* `bearing_hidden_run`, `bearing_abstracted_run`: on the actual joint run, hiding the supply gives the footing's boundary
  run (`hrun_sound`), and the run is a run of the joint with the footing abstracted to its trace machine.
* `bearing_exact_replacement`: the public relation *(footing key, supply present)* is exactly the run relation of the
  joint with the footing abstracted to its trace machine.

Scope.  Class `κb`, stiffness, corridor, entrant, supply law and compatibility are supplied; one admission; linear
profiles here (the curved use is thermal).  The inherited discriminator `bearing_old_interface_insufficient` still
applies to the `(organization, load)` interface.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.TimedInputCompositionBearing

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput
open ASIInterp.BearingR ASIInterp.BearingTrace ASIInterp.BearingFeedback ASIInterp.TimedInputBearing

noncomputable section

/-- **The bearing whole through the feedback adapter.** -/
abbrev bFeed : DSetup spec := DSetup.ofSetup bSetup

theorem bFeed_ctx : bFeed.ctx = bCtx' := rfl

theorem bFeed_key : bFeed.key = bπ' := rfl

/-- The v3 supply log, translated into profile commands along `ofCmd`. -/
def pLog : List (DSetup.PCmd × (Bool × ℝ)) := simSteps id DSetup.ofCmd (false, 0) bLog

/-- **The v3 account embeds**: every v3 scheduled realization of `bLog` is a profile-account realization of
`pLog` for the same context, presents and span. -/
theorem bearing_v3_embeds {x y : OPres spec.whole} (hR : TReal bSetup.plan 0 (false, 0) bLog bDur x y) :
    Hist (DSetup.profAcc bDr) (false, 0) pLog ∧ Sched bFeed.plan 0 (false, 0) pLog bDur ∧
      TReal bFeed.plan 0 (false, 0) pLog bDur x y :=
  DSetup.v3_embeds bSetup bLog_hist bLog_sched hR

theorem pLog_hist : Hist (DSetup.profAcc bDr) (false, 0) pLog := sim_hist (DSetup.cmd_sim bDr) bLog (false, 0) bLog_hist

theorem pLog_sched : Sched bFeed.plan 0 (false, 0) pLog bDur := by
  refine ⟨⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, rfl,
    ⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
  · show (0 : ℝ) ≤ 0 + (2 - 0) * θ; nlinarith
  · show (1 / 4 : ℝ) * (2 * (θ' - θ)) ≤ 0 + (2 - 0) * θ' - (0 + (2 - 0) * θ) ∧
      0 + (2 - 0) * θ' - (0 + (2 - 0) * θ) ≤ 1 * (2 * (θ' - θ))
    constructor <;> nlinarith
  · show (0 : ℝ) ≤ 2 + (3 - 2) * θ; nlinarith
  · show (1 / 4 : ℝ) * (1 * (θ' - θ)) ≤ 2 + (3 - 2) * θ' - (2 + (3 - 2) * θ) ∧
      2 + (3 - 2) * θ' - (2 + (3 - 2) * θ) ≤ 1 * (1 * (θ' - θ))
    constructor <;> nlinarith

/-! ## The supply and the joint -/

/-- The supply's own law: its state rises at a rate in `[1/4, 1/2]` — strictly narrower than the footing's own corridor
`[1/4, 1]` (`bJ'`), so the coupling restricts the whole (`bearing_env_excludes`). -/
abbrev supply : Dyn ℝ ℝ := extDyn (1 / 4) (1 / 2) (fun d => 0 ≤ d)

abbrev sPlan : Plan (envAcc (fun d : ℝ => 0 ≤ d)) supply id := envPlan (1 / 4) (1 / 2) (fun d => 0 ≤ d)

/-- The whole's v3 log on the slow v3 schedule `8, 0, 4` (rates `1/4`), admissible for the supply. -/
theorem pLog_sched' : Sched bFeed.plan 0 (false, 0) pLog bDur' := by
  refine ⟨⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, rfl,
    ⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
  · show (0 : ℝ) ≤ 0 + (2 - 0) * θ; nlinarith
  · show (1 / 4 : ℝ) * (8 * (θ' - θ)) ≤ 0 + (2 - 0) * θ' - (0 + (2 - 0) * θ) ∧
      0 + (2 - 0) * θ' - (0 + (2 - 0) * θ) ≤ 1 * (8 * (θ' - θ))
    constructor <;> nlinarith
  · show (0 : ℝ) ≤ 2 + (3 - 2) * θ; nlinarith
  · show (1 / 4 : ℝ) * (4 * (θ' - θ)) ≤ 2 + (3 - 2) * θ' - (2 + (3 - 2) * θ) ∧
      2 + (3 - 2) * θ' - (2 + (3 - 2) * θ) ≤ 1 * (4 * (θ' - θ))
    constructor <;> nlinarith

def sr1 (θ : ℝ) : ℝ := 2 * θ

def sr2 (θ : ℝ) : ℝ := 2 + θ

def sLog : List ((ℝ → ℝ) × ℝ) := [(sr1, 2), (sr2, 3)]

def sDur : List ℝ := [8, 4]

/-- The coupling: drive equals supply state. -/
def bC (k : Bool × ℝ) (e : ℝ) : Prop := k.2 = e

abbrev jB : Dyn ℝ (OPres spec.whole × ℝ) := pairDyn bFeed.ctx supply bFeed.key id bC

theorem sLog_hist : Hist (envAcc (fun d : ℝ => 0 ≤ d)) (0 : ℝ) sLog := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ 0; norm_num
  · show sr1 0 = 0; norm_num [sr1]
  · show (2 : ℝ) = sr1 1; norm_num [sr1]
  · show (0 : ℝ) ≤ 2; norm_num
  · show sr2 0 = 2; norm_num [sr2]
  · show (3 : ℝ) = sr2 1; norm_num [sr2]
  · show (0 : ℝ) ≤ 3; norm_num

theorem sLog_sched : Sched sPlan 0 (0 : ℝ) sLog sDur := by
  refine ⟨⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩,
    ⟨by norm_num, fun θ h0 _ => ?_, fun θ θ' h0 hθ h1 => ?_⟩, trivial⟩
  · show (0 : ℝ) ≤ sr1 θ; simp only [sr1]; nlinarith
  · show (1 / 4 : ℝ) * (8 * (θ' - θ)) ≤ sr1 θ' - sr1 θ ∧ sr1 θ' - sr1 θ ≤ 1 / 2 * (8 * (θ' - θ))
    simp only [sr1]; constructor <;> nlinarith
  · show (0 : ℝ) ≤ sr2 θ; simp only [sr2]; nlinarith
  · show (1 / 4 : ℝ) * (4 * (θ' - θ)) ≤ sr2 θ' - sr2 θ ∧ sr2 θ' - sr2 θ ≤ 1 / 2 * (4 * (θ' - θ))
    simp only [sr2]; constructor <;> nlinarith

/-- **The supplied alignment on one clock**: intervals `[0, 8]`, `[8, 12]`; the supply idles at admission; the admission
changes the joint key. -/
theorem b_align : ∃ m : List (KPiece ℝ ((Bool × ℝ) × ℝ)),
    Align (bFeed.plan.enc (false, 0)) (sPlan.enc (0 : ℝ)) (bFeed.plan.enc (endOf (false, 0) pLog))
      (sPlan.enc (endOf (0 : ℝ) sLog)) (flat bFeed.plan 0 (false, 0) pLog bDur') (flat sPlan 0 (0 : ℝ) sLog sDur) m ∧
    JCompat bC m ∧ JEvChange m := by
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
  · refine ⟨fun t _ _ => ?_, ?_, ?_, fun t _ _ => ?_, trivial⟩
    · show 0 + (2 - 0) * DSetup.relTime 0 8 t = sr1 (DSetup.relTime 0 8 t)
      simp only [sr1]; ring
    · show 0 + (2 - 0) * DSetup.relTime 0 8 (0 + 8) = sr1 (DSetup.relTime 0 8 (0 + 8))
      simp only [sr1]; ring
    · show (2 : ℝ) = sr1 (DSetup.relTime 0 8 (0 + 8))
      norm_num [DSetup.relTime, sr1]
    · show 2 + (3 - 2) * DSetup.relTime (0 + 8 + 0) 4 t = sr2 (DSetup.relTime (0 + 8) 4 t)
      simp only [sr2, add_zero]; ring
  · refine ⟨fun h => ?_, trivial⟩
    have := congrArg (fun z : (Bool × ℝ) × ℝ => z.1.1) h
    simp at this

/-- **The footing and its supply, realized jointly on one clock**, from EVERY formed class start at drive `0` with
supply `0`: the whole's (embedded v3) log on the schedule `8, 0, 4` and the supply's own log are realized, as one joint
realization and one joint run over `[0, 12]`, ending with member 2 admitted, drive `3` and supply `3`. -/
theorem bearing_joint_run (x₁ : OPres spec.whole) (hx₁ : bCtx'.Φ x₁) (hk : bπ' x₁ = (false, 0)) :
    ∃ (m : List (KPiece ℝ ((Bool × ℝ) × ℝ))) (y : OPres spec.whole × ℝ),
      JCompat bC m ∧ TReal bFeed.plan 0 (false, 0) pLog bDur' x₁ y.1 ∧ TReal sPlan 0 (0 : ℝ) sLog sDur 0 y.2 ∧
      Realizes jB (pairKey bFeed.key id) m (x₁, 0) y ∧ Run jB 0 12 (x₁, 0) y ∧
      pairKey bFeed.key id y = ((true, 3), 3) := by
  obtain ⟨m, hal, hc, -⟩ := b_align
  have hx : jB.Φ (x₁, 0) :=
    ⟨hx₁, show (0 : ℝ) ≤ 0 by norm_num, show (bFeed.key x₁).2 = 0 from congrArg Prod.snd hk⟩
  obtain ⟨y, h1, h2, hJ, hr, hy⟩ := joint_of_hists bFeed.plan sPlan bFeed.segFit bFeed.evFit
    (env_segFit (1 / 4) (1 / 2) _) (env_evFit (1 / 4) (1 / 2) _) pLog_hist sLog_hist pLog_sched' sLog_sched
    (by norm_num [bDur', sDur]) hal hc (x₁, 0) hx hk rfl
  have e : (0 : ℝ) + bDur'.sum = 12 := by norm_num [bDur']
  rw [e] at hr
  exact ⟨m, y, hc, h1, h2, hJ, hr, hy⟩

theorem s3_key : bSetup.key = bπ' := rfl
theorem s3_ctx : bSetup.ctx = bCtx' := rfl

/-- **The supply restricts the whole.**  Alone, the footing runs from drive `0` to `2` (member 2 absent) over
`[0, 2]` (rate `1`, inside its own corridor `[1/4, 1]`, inherited `ramp_realizable_iff`); jointly with the supply (rate
at most `1/2`) no joint run goes between those keys over that span. -/
theorem bearing_env_excludes :
    (∃ x y : OPres spec.whole, bπ' x = (false, 0) ∧ bπ' y = (false, 2) ∧ Run bCtx' 0 2 x y) ∧
      ¬ ∃ X Y : OPres spec.whole × ℝ, pairKey bFeed.key id X = ((false, 0), 0) ∧
        pairKey bFeed.key id Y = ((false, 2), 2) ∧ Run jB 0 2 X Y := by
  constructor
  · have := (bSetup.ramp_realizable_iff false (t := 0) (d := 2) (u₀ := 0) (v := 2) (by norm_num)
      (show (0 : ℝ) ≤ 0 from le_refl 0)).2 (by simp only [bSetup]; norm_num)
    rw [s3_key, s3_ctx] at this
    simpa using this
  · rintro ⟨X, Y, hX, hY, r⟩
    have hb := Setup.extDyn_run_bounds (pair_run_proj r).2
    have h1 : X.2 = 0 := congrArg Prod.snd hX
    have h2 : Y.2 = 2 := congrArg Prod.snd hY
    rw [h1, h2] at hb
    norm_num at hb

/-! ## The settlement-reading context -/

/-- The settlement-reading context: settlement at most `θ` at every instant. -/
def respB (θ : ℝ) : Dyn ℝ (OPres spec.whole) :=
  bFeed.ctx.within (fun q => q.σ ≤ θ) (Throughout (fun _ => True)) (fun _ _ _ _ => fun _ _ _ => trivial)

theorem bs1_le {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : bs1 t ≤ 6 / 5 := by
  unfold bs1
  split_ifs with h
  · linarith
  · linarith

/-- **The realized first command, settlement-read.**  From the standard data, the realized first command's segment IS
the inherited family `bpres1` on `[0, 2]` (settlement `bs1`: `2u/3` up to drive `3/2`, then `(2u+2)/5` — the contact
kink), it stays in the settlement context `σ ≤ 6/5` (attained at drive `2`), and that context fits at the bearer key
(which determines the whole present: it hides nothing). -/
theorem bearing_response_context {x y : OPres spec.whole}
    (hR : TReal bFeed.plan 0 (false, 0) pLog bDur x y) (hb : x.bearer = ⟨false, fun b _ => dat b⟩) :
    ∃ p : ℝ → OPres spec.whole, p 0 = x ∧ (respB (6 / 5)).L.Adm 0 2 p ∧
      (∀ τ, 0 ≤ τ → τ ≤ 2 → p τ = bpres1 τ) ∧ (p 0).σ = 0 ∧ (p 2).σ = 6 / 5 ∧ SegFit (respB (6 / 5)) bFeed.bkey := by
  obtain ⟨-, z, hz, -⟩ := hR
  obtain ⟨p, -, hp, hpa, hag, -⟩ := hz
  have e : (0 : ℝ) + 2 = 2 := by norm_num
  rw [e] at hp hag
  have hp' : bCtx'.L.Adm 0 2 p := hp
  have hdrive : ∀ τ, 0 ≤ τ → τ ≤ 2 → bu (p τ) = τ := by
    intro τ h1 h2
    have := congrArg Prod.snd (hag τ h1 h2)
    have e2 : bu (p τ) = 0 + (2 - 0) * DSetup.relTime 0 2 τ := this
    rw [e2]; simp only [DSetup.relTime]; ring
  have hfam := bearing_conn_first_segment (a := 0) (c := 2) (le_refl 0) hp' (by rw [hpa]; exact hb)
    hdrive (by norm_num)
  refine ⟨p, hpa, ⟨hp, fun τ h1 h2 => ?_, fun _ _ _ => trivial⟩, hfam, ?_, ?_,
    bFeed.segFit_bkey_within (fun q => q.σ ≤ 6 / 5)⟩
  · show (p τ).σ ≤ 6 / 5
    rw [hfam τ h1 h2]
    exact bs1_le h1 h2
  · rw [hfam 0 (le_refl 0) (by norm_num)]
    simp only [bpres1, Functional.assemble, bs1]; norm_num
  · rw [hfam 2 (by norm_num) (le_refl _)]
    simp only [bpres1, Functional.assemble, bs1]; norm_num

/-- **The settlement-reading context inside the composed system, on the joint schedule.**  From a standard-data start at
drive `0` with supply `0`, the realized joint history's first common segment (drive `τ/4` on `[0, 8]`) IS the inherited
family `bpres1 (τ/4)` — settlement `bs1 (τ/4)`, with the contact kink at `τ = 6` (drive `3/2`, settlement `1`) — and it
is a segment of the SETTLEMENT-READING JOINT (settlement at most `6/5`, coupled to the supply at the bearer key): a
realized joint run over `[0, 8]` ending at `bpres1 2` (settlement `6/5`) with supply `2`. -/
theorem bearing_joint_response_run (x₁ : OPres spec.whole) (hx₁ : bCtx'.Φ x₁) (hk : bπ' x₁ = (false, 0))
    (hb : x₁.bearer = ⟨false, fun b _ => dat b⟩) :
    ∃ p : ℝ → OPres spec.whole, (∀ τ, 0 ≤ τ → τ ≤ 8 → p τ = bpres1 (τ / 4)) ∧ (p 6).σ = 1 ∧
      Run (pairDyn (respB (6 / 5)) supply bFeed.bkey id (fun k e => k.2 = e)) 0 8 (x₁, 0) (p 8, 2) ∧
      (p 8).σ = 6 / 5 := by
  obtain ⟨m, y, -, h1, h2, -, -, -⟩ := bearing_joint_run x₁ hx₁ hk
  obtain ⟨-, z, hz, -⟩ := h1
  obtain ⟨p, -, hp, hpa, hag, -⟩ := hz
  obtain ⟨-, z', hz', -⟩ := h2
  obtain ⟨h, -, hh, hha, hagh, -⟩ := hz'
  have e : (0 : ℝ) + 8 = 8 := by norm_num
  rw [e] at hp hag hh hagh
  have hp' : bCtx'.L.Adm 0 8 p := hp
  have hdrive : ∀ τ, 0 ≤ τ → τ ≤ 8 → bu (p τ) = τ / 4 := by
    intro τ h1 h2
    have := congrArg Prod.snd (hag τ h1 h2)
    have e2 : bu (p τ) = 0 + (2 - 0) * DSetup.relTime 0 8 τ := this
    rw [e2]; simp only [DSetup.relTime]; ring
  have hfam : ∀ τ, 0 ≤ τ → τ ≤ 8 → p τ = bpres1 (τ / 4) := by
    intro τ h1 h2
    have hbt : (p τ).bearer = ⟨false, fun b _ => dat b⟩ := (hp'.1.2.1 τ h1 h2).trans (by rw [hpa]; exact hb)
    refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1) (Λ := 1)
      (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (hp'.1.1 τ h1 h2)
      (bpres1_valid (by linarith)) (by rw [hbt]; rfl) (by rw [hbt]; exact κb_dat false) ?_
    exact (hdrive τ h1 h2).trans (bpres1_drive _).symm
  have hsup : ∀ τ, 0 ≤ τ → τ ≤ 8 → h τ = τ / 4 := by
    intro τ h1 h2
    have := (hagh τ h1 h2)
    have e3 : h τ = sr1 (DSetup.relTime 0 8 τ) := this
    rw [e3]; simp only [sr1, DSetup.relTime]; ring
  have hjoint : (pairDyn (respB (6 / 5)) supply bFeed.bkey id (fun k e => k.2 = e)).L.Adm 0 8
      (fun t => (p t, h t)) := by
    refine ⟨⟨hp, fun τ h1 h2 => ?_, fun _ _ _ => trivial⟩, hh, fun τ h1 h2 => ?_⟩
    · show (p τ).σ ≤ 6 / 5
      rw [hfam τ h1 h2]
      exact bs1_le (by linarith) (by linarith)
    · show bu (p τ) = h τ
      rw [hdrive τ h1 h2, hsup τ h1 h2]
  have r := Run.seg (by norm_num : (0 : ℝ) ≤ 8) hjoint
  have h8 : h 8 = 2 := by rw [hsup 8 (by norm_num) (le_refl _)]; norm_num
  refine ⟨p, hfam, ?_, by simpa [hpa, hha, h8] using r, ?_⟩
  · rw [hfam 6 (by norm_num) (by norm_num)]
    simp only [bpres1, Functional.assemble, bs1]; norm_num
  · rw [hfam 8 (by norm_num) (le_refl _)]
    simp only [bpres1, Functional.assemble, bs1]; norm_num

/-! ## Hiding and replacement -/

/-- **Hiding the supply after joining, on the actual joint run**: from every formed class start, the realized joint
history gives a hidden-supply boundary run of the footing `(false, 0) → (true, 3)` over `[0, 12]`, and (soundness) a
boundary run of the footing alone. -/
theorem bearing_hidden_run (x₁ : OPres spec.whole) (hx₁ : bCtx'.Φ x₁) (hk : bπ' x₁ = (false, 0)) :
    HRun bFeed.ctx supply bFeed.key id bC 0 12 (false, 0) (true, 3) ∧ BRun bCtx' bπ' 0 12 (false, 0) (true, 3) := by
  obtain ⟨m, y, -, -, -, -, hr, hy⟩ := bearing_joint_run x₁ hx₁ hk
  have h : HRun bFeed.ctx supply bFeed.key id bC 0 12 (false, 0) (true, 3) :=
    ⟨(x₁, 0), y, hk, congrArg Prod.fst hy, hr⟩
  exact ⟨h, hrun_sound h⟩

/-- **The footing abstracted to its trace machine, on the actual joint run**: the realized joint history is a run of the
abstracted joint from *(key (false, 0), supply 0)* to *(key (true, 3), supply 3)* over `[0, 12]`. -/
theorem bearing_abstracted_run (x₁ : OPres spec.whole) (hx₁ : bCtx'.Φ x₁) (hk : bπ' x₁ = (false, 0)) :
    Run (pairR bFeed.ctx supply bFeed.key id bC bFeed.segFit) 0 12 ((false, 0), 0) ((true, 3), 3) := by
  obtain ⟨m, y, -, -, -, -, hr, hy⟩ := bearing_joint_run x₁ hx₁ hk
  have hy2 : y.2 = 3 := congrArg Prod.snd hy
  refine (pRun_iff_pairR bFeed.segFit bFeed.evFit 0 12 _ _).1 ⟨x₁, y.1, hk, congrArg Prod.fst hy, ?_⟩
  rw [← hy2]
  exact hr

/-- **Hiding the supply after joining is sound** for the footing's boundary runs. -/
theorem bearing_hidden_sound {a c : ℝ} {k l : Bool × ℝ}
    (h : HRun bFeed.ctx supply bFeed.key id bC a c k l) : BRun bCtx' bπ' a c k l :=
  hrun_sound h

/-- **Exact replacement of the footing by its trace machine, supply concrete** (driver-level key: endpoint/run relation
only; it does not carry settlement questions). -/
theorem bearing_exact_replacement (a c : ℝ) (X Y : (Bool × ℝ) × ℝ) :
    PRun bFeed.ctx supply bFeed.key id bC a c X Y ↔ Run (pairR bFeed.ctx supply bFeed.key id bC bFeed.segFit) a c X Y :=
  pRun_iff_pairR bFeed.segFit bFeed.evFit a c X Y

end

end ASIInterp.TimedInputCompositionBearing
