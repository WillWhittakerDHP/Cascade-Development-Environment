import ASIMath.FeedbackRun
import ASIInterp.BearingTrace

/-!
# ASIInterp.BearingFeedback — bearing on a spring loading device: a connection that reads the settlement

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-07 construction, with MathDev-08 consolidation onto `ASIMath.Realization`.  Real numbers (Mathlib, pinned `v4.35.0`).  Uses the interpreted laws of
`ASIInterp.BearingR`/`BearingTrace` (`spec`, `bFun`, `κb`, `dat`, `ini`) without change.

## Interpretation (supplied premises; quasi-static; no actual-house warrant)

The beam is no longer loaded by an exogenous load `P(t) = t`.  It is loaded **through a loading
device**: a linear spring of stiffness `bh = 1/2` in series with a controlled supply.  The supply state is the
**drive** `u` (a displacement-like quantity in load units, exogenous, supplied as a profile); the load
carried by the footing is the drive minus what the device gives up as the footing settles,

    load = u − bh · σ       (σ the shared settlement),

i.e. `load + bh σ = u`.  So the inner reference (the load) is endogenous, `σ` is jointly determined with it,
and the environment's own quantity `u` — not the load — is what the outer law reads.  Quasi-static: no
inertia, creep or friction; the device is linear; the supply state obeys a rate corridor
`(1/4)(t − s) ≤ u t − u s ≤ (t − s)` (it forbids rest) and stays nonnegative.  Member responses, the contact
kink, the class `κb` and the admission premise `ini` are those of `BearingTrace`.

## What is shown here

* `bConnFits`: the generic `ConnFits` structure is **discharged from the member laws** on the class `κb` for
  every positive stiffness `h` (pooled slope `≥ 1`, target the load — `1`-Lipschitz and monotone — floor `0`,
  drive set `0 ≤ u`): manual discharge, as in MathDev-06; the solvability of the *coupled* equation is then
  derived by the generic `feed_solve`.
* `bhSegFit`, `bhEvFit`: profile-preserving fitting for the retained trace `bπ' = (organization, drive)` in
  the connected loading context, and event fitting with the entrant `(1, 0)` — its admissibility under the
  connection is **derived** (`bhent`: attaching `(1,0)` keeps the bearer in `κb`; the new channel exists at the
  kept drive by `ConnFits.exists_chan`).
* `bhKRun`, `bearing_conn_realization`, `bearing_conn_run`: the retained pieces *drive rising on `[0,2]` with
  member 2 absent ; admission at drive `2` ; drive rising on `[2,3]`* are realized, from every formed start of
  the class in organization `false` at drive `0`, as an **actual `Run`** of the connected context through
  shared intermediate presents (`KChain`, `realizes_run`).  The base witnesses are *constructed* (generic
  `exists_conn_seg`, `exists_conn_attach'`), not supplied.
* `bearing_conn_first_segment`, `bearing_conn_response_changes`, `bearing_conn_event`: from the standard data `dat` the
  connected settlement is explicit: it rises with
  a **contact kink** at drive `3/2` (`σ = 2u/3` up to `1`, then `(2u+2)/5`); across the admission event at
  drive `2` the settlement **drops** `6/5 → 4/5` while the **inner load jumps up** `7/5 → 8/5` and the drive
  stays `2` (`bearing_conn_event`).  Any segment of the context from the standard bearer with drive `t` equals
  this family (`bearing_conn_first_segment`).
* `bearing_conn_member_histories`, `bearing_conn_external`: every realized segment agrees with the assembly
  of its bearer and channel history (member responses are `breaction` of the datum and `σ`), and every run
  of the context projects to a run of the external supply's account.
* `bearing_old_interface_insufficient` (**the discriminator**): two formed presents of the class with the
  same retained MathDev-06 description `(organization, load)` have different settlements, hence different
  drives; a surroundings law that reads the drive (the point law `u ≤ 11/8`) accepts one and rejects the other.
  So `(organization, load)` does not determine what this external connection reads.

Scope.  The class `κb`, the stiffness, the corridor and the entrant are supplied; the construction is the
restricted affine negative-feedback family of `ASIMath.Feedback`.  Necessity of any hypothesis is not claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.BearingFeedback

open ASIMath ASIMath.Move ASIInterp.BearingR ASIInterp.BearingTrace

noncomputable section

theorem contact_nonneg {k g σ : ℝ} (hk : 0 < k) : 0 ≤ contact k g σ :=
  mul_nonneg hk.le (le_max_right _ _)

/-- **The stiffness of the loading device spring.** -/
def bh : ℝ := 1 / 2

theorem bh_pos : 0 < bh := by unfold bh; norm_num

/-- **The bearing whole has the coupled compatibility structure on the class `κb`**, for every positive
stiffness `h`: pooled slope `≥ 1`, target the load (`1`-Lipschitz, monotone), floor `0`, drive set `0 ≤ u`. -/
theorem bConnFits {h : ℝ} (hh : 0 < h) :
    bFun.ConnFits (Equiv.refl ℝ) (Equiv.refl ℝ) κb h 1 1 (fun d => 0 ≤ d) := by
  rintro ⟨G, a⟩ hκ
  obtain ⟨hk0, ⟨hk1, hg1⟩, hk2⟩ := hκ
  cases G
  · -- organization false
    refine ⟨fun σ => (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * σ +
      contact (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 σ,
      id, 0, slope_pool _ hk0 _ (contact_cont _ _) (fun s t h => contact_mono hk1 h),
      fun x y => by simp, monotone_id, ?_, ?_, ?_, ?_⟩
    · intro x σ hok
      obtain ⟨⟨_, hx, _⟩, _, hb⟩ := (chanOk_false a x σ).1 hok
      exact ⟨hx, hb⟩
    · intro x σ hx hσ hb
      refine (chanOk_false a x σ).2 ⟨⟨by linarith, hx, hσ⟩, ⟨hk1, hx, hσ⟩, hb⟩
    · intro y hy
      show (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * 0 +
        contact (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 0 ≤ y
      rw [contact_zero _ hg1]
      linarith
    · intro d hd
      refine ⟨by simpa using hd, ?_⟩
      show (0 : ℝ) ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * (d / h) +
        contact (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 (d / h)
      have h1 : 0 ≤ d / h := div_nonneg hd hh.le
      have h2 := contact_nonneg (g := (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2) (σ := d / h) hk1
      have h3 : 0 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * (d / h) :=
        mul_nonneg (by linarith) h1
      linarith
  · -- organization true
    obtain ⟨hk2', hg2⟩ := hk2 (Opt3Spec.memb_true 2)
    refine ⟨fun σ => (a 0 (Opt3Spec.memb_true 0)).1 * σ +
      (contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 σ +
        contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 σ),
      id, 0, slope_pool _ hk0 _ ((contact_cont _ _).add (contact_cont _ _))
        (fun s t h => add_le_add (contact_mono hk1 h) (contact_mono hk2' h)),
      fun x y => by simp, monotone_id, ?_, ?_, ?_, ?_⟩
    · intro x σ hok
      obtain ⟨⟨_, hx, _⟩, _, _, hb⟩ := (chanOk_true a x σ).1 hok
      refine ⟨hx, ?_⟩
      simp only [Equiv.refl_apply, id]
      linarith
    · intro x σ hx hσ hb
      simp only [Equiv.refl_apply] at hx hσ
      have hb' : (a 0 (Opt3Spec.memb_true 0)).1 * σ +
          contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 σ +
          contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 σ = x := by
        have := hb
        simp only [Equiv.refl_apply, id] at this
        linarith
      exact (chanOk_true a x σ).2 ⟨⟨by linarith, hx, hσ⟩, ⟨hk1, hx, hσ⟩, ⟨hk2', hx, hσ⟩, hb'⟩
    · intro y hy
      show (a 0 (Opt3Spec.memb_true 0)).1 * 0 +
        (contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 0 +
          contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 0) ≤ y
      rw [contact_zero _ hg1, contact_zero _ hg2]
      linarith
    · intro d hd
      refine ⟨by simpa using hd, ?_⟩
      show (0 : ℝ) ≤ (a 0 (Opt3Spec.memb_true 0)).1 * (d / h) +
        (contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 (d / h) +
          contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 (d / h))
      have h1 : 0 ≤ d / h := div_nonneg hd hh.le
      have h2 := contact_nonneg (g := (a 1 (Opt3Spec.memb_true 1)).2) (σ := d / h) hk1
      have h2' := contact_nonneg (g := (a 2 (Opt3Spec.memb_true 2)).2) (σ := d / h) hk2'
      have h3 : 0 ≤ (a 0 (Opt3Spec.memb_true 0)).1 * (d / h) :=
        mul_nonneg (by linarith) h1
      linarith

/-! ### The connected loading context and the retained trace -/

/-- The drive read from a bearing present: `load + bh · settlement`. -/
abbrev bu : OPres spec.whole → ℝ := driveOf (Equiv.refl ℝ) (Equiv.refl ℝ) bh

/-- The retained trace: organization and **drive**.  The installed data, the settlement and the endogenous
load are forgotten. -/
abbrev bπ' : OPres spec.whole → Bool × ℝ := fun p => (p.G, bu p)

/-- **The loading context's law on the supplied supply state**: its drive rises at a rate between `1/4` and
`1` (forbidding rest).  It reads only the drive. -/
def bJ' : ILaw ℝ (OPres spec.whole) := CorridorLaw bu (1 / 4) 1

/-- The admissible drive set. -/
def bDr : ℝ → Prop := fun d => 0 ≤ d

theorem bunit : ∀ (a : ℝ) (p : OPres spec.whole), p.Valid →
    (RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (1 : ℝ)).Adm a a (fun _ => p) :=
  fun a p _ => rbound_unit _ _ a p

/-- The connected dynamics of the bearing whole: the segments of the organized dynamics with settlement
rate `≤ 1`; the connected admission event keeps the drive. -/
def bCDyn : Dyn ℝ (OPres spec.whole) :=
  connDyn (spec.attachAllowed ini) bu (RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (1 : ℝ))
    bunit

/-- The connected loading context: connected dynamics in the class `κb` with the drive in `bDr`, under the
corridor law on the drive. -/
def bCtx' : Dyn ℝ (OPres spec.whole) :=
  bCDyn.within (connClass (Equiv.refl ℝ) (Equiv.refl ℝ) bh κb bDr) bJ'
    (fun a x _ _ => CorridorLaw.unit a x)

/-- **Profile-preserving segment fitting in the connected context.** -/
theorem bhSegFit : SegFit bCtx' bπ' :=
  connSegFit bFun (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1) (Λ := 1)
    (ρσ := 1) (ρu := 1) (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (by norm_num)
    (J := bJ')
    (fun {a c p p'} hag h => CorridorLaw.reads_trace
      (fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)) h)
    (fun {a c p} h s t hs hst ht => by
      simpa using CorridorLaw.abs_drift (by norm_num) h hs hst ht)

/-- **The admission premise** is the reference account's (`bent`): the same class `κb` and entrant. -/
theorem bhent (a' : Asg spec.whole.St (spec.whole.mem false)) (h : κb ⟨false, a'⟩) :
    κb ⟨true, spec.extend a' ((1 : ℝ), (0 : ℝ))⟩ := bent a' h

theorem ini_entrant : ini ((1 : ℝ), (0 : ℝ)) := by simp [ini]

/-- **Event fitting in the connected context.** -/
theorem bhEvFit : EvFit bCtx' bπ' :=
  connEvFit spec bFun (bConnFits bh_pos) (by norm_num) bh_pos ini ((1 : ℝ), (0 : ℝ)) ini_entrant bhent

/-! ### The composed run, with constructed base witnesses -/

theorem bhJ_of_id {a c : ℝ} {p : ℝ → OPres spec.whole} (hp : ∀ t, a ≤ t → t ≤ c → bu (p t) = t) :
    bJ'.Adm a c p := by
  intro s t hs hst ht
  rw [hp s hs (le_trans hst ht), hp t (le_trans hs hst) ht]
  constructor <;> nlinarith

/-- **A constructed segment with its bearer**: for a bearer of the class and the drive profile `t` on `[a, c]`
(`0 ≤ a`) the connected context has a segment of that bearer (constant on the segment) whose drive is `t`.  It is
the common `Driven.exists_seg` for the feedback realizer (`exists_conn_seg`). -/
theorem bh_seg_exists_bearer (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) (hκ : κb b) {a c : ℝ}
    (ha : 0 ≤ a) :
    ∃ p : ℝ → OPres spec.whole, bCtx'.L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → (p t).bearer = b ∧ bu (p t) = t := by
  obtain ⟨p, hp, hpb⟩ := bFun.exists_conn_seg (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb)
    (h := bh) (m := 1) (Λ := 1) (ρσ := 1) (ρu := 1) (Dr := bDr) (bConnFits bh_pos) (by norm_num)
    bh_pos (by norm_num) (al := spec.attachAllowed ini) bunit b hκ (a := a) (c := c) (fun t => t)
    (fun t h1 _ => le_trans ha h1) (fun s t _ hst _ => by
      rw [abs_of_nonneg (by linarith)]; linarith)
  have hdr : ∀ t, a ≤ t → t ≤ c → bu (p t) = t := fun t h1 h2 => (hpb t h1 h2).2
  refine ⟨p, ⟨hp, fun t h1 h2 => ⟨?_, ?_⟩, bhJ_of_id hdr⟩, fun t h1 h2 => ⟨(hpb t h1 h2).1, hdr t h1 h2⟩⟩
  · rw [(hpb t h1 h2).1]; exact hκ
  · show bDr (bu (p t))
    rw [hdr t h1 h2]; exact le_trans ha h1

/-- **A constructed segment**: for a bearer of the class and the drive profile `t` on `[a, c]` (`0 ≤ a`) the
connected context has a segment of that bearer whose retained trace is *(organization, drive `t`)*. -/
theorem bh_seg_exists (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) (hκ : κb b) {a c : ℝ}
    (ha : 0 ≤ a) :
    ∃ p : ℝ → OPres spec.whole, bCtx'.L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → bπ' (p t) = (b.1, t) := by
  obtain ⟨p, hp, hpb⟩ := bh_seg_exists_bearer b hκ (a := a) (c := c) ha
  exact ⟨p, hp, fun t h1 h2 => Prod.ext (congrArg Sigma.fst (hpb t h1 h2).1) (hpb t h1 h2).2⟩

/-- The retained pieces: drive rising on `[0,2]` with member 2 absent; admission at drive `2`; drive rising
on `[2,3]` with member 2 present. -/
def bhpieces : List (KPiece ℝ (Bool × ℝ)) :=
  [KPiece.seg 0 2 (fun t => (false, t)), KPiece.evt 2 (false, 2) (true, 2),
    KPiece.seg 2 3 (fun t => (true, t))]

/-- **The supplied pieces are realized by the connected context.**  Every base witness is constructed:
segments by `exists_conn_seg`, the event by `exists_conn_attach'`. -/
theorem bhKRun : KRun bCtx' bπ' bhpieces (false, 0) (true, 3) := by
  obtain ⟨p1, hp1, hp1π⟩ := bh_seg_exists ⟨false, fun b _ => dat b⟩ (κb_dat false) (a := 0) (c := 2)
    (le_refl 0)
  obtain ⟨p3, hp3, hp3π⟩ := bh_seg_exists ⟨true, fun b _ => dat b⟩ (κb_dat true) (a := 2) (c := 3)
    (by norm_num)
  -- the event, from the end of the first segment
  have hv2 : (p1 2).Valid := (bCtx'.formed hp1 2 (by norm_num) (le_refl 2)).1
  have hcl2 := (bCtx'.formed hp1 2 (by norm_num) (le_refl 2)).2
  have hG2 : (p1 2).G = false := congrArg Prod.fst (hp1π 2 (by norm_num) (le_refl 2))
  obtain ⟨y, hev, hcly, hyG, hdy, -⟩ := exists_conn_attach' spec bFun (bConnFits bh_pos) (by norm_num)
    bh_pos ini ((1 : ℝ), (0 : ℝ)) ini_entrant bhent hv2 hG2 hcl2
  have hd2 : bu (p1 2) = 2 := congrArg Prod.snd (hp1π 2 (by norm_num) (le_refl 2))
  refine ⟨by norm_num, ⟨p1, hp1, fun t h1 h2 => hp1π t h1 h2⟩, rfl, ?_⟩
  refine ⟨rfl, ⟨p1 2, y, ⟨hev, hcl2, hcly⟩, hp1π 2 (by norm_num) (le_refl 2), ?_⟩, ?_⟩
  · exact Prod.ext hyG (hdy.trans hd2)
  refine ⟨by norm_num, ⟨p3, hp3, fun t h1 h2 => hp3π t h1 h2⟩, rfl, ?_⟩
  exact ⟨rfl, p3 3, ⟨(bCtx'.formed hp3 3 (by norm_num) (le_refl 3)), hp3π 3 (by norm_num) (le_refl 3)⟩⟩

/-- **Composition through a changing external trace, realized from member data and the connection.**  From
EVERY formed present of the class in organization `false` at drive `0`, the retained run *drive rising on
`[0,2]` ; admission ; drive rising on `[2,3]`* is realized with the supplied drive profile on each segment and
the supplied two-sided readouts at the event (drive `2` on both sides), reaching organization `true` at drive
`3`.  The inner load and the settlement are derived from the connection, not retained. -/
theorem bearing_conn_realization (x' : OPres spec.whole) (hv : x'.Valid)
    (hκ : κb x'.bearer) (hG : x'.G = false) (hu : bu x' = 0) :
    ∃ y' : OPres spec.whole, Realizes bCtx' bπ' bhpieces x' y' ∧ bπ' y' = (true, 3) :=
  krun_lift bhSegFit bhEvFit bhpieces (false, 0) (true, 3) x' bhKRun
    ⟨hv, hκ, show bDr (bu x') by rw [hu]; exact le_refl 0⟩ (by simp [hG, hu])

/-- **The realization is an actual `Run` of the connected context**, through shared intermediate presents. -/
theorem bearing_conn_run (x' : OPres spec.whole) (hv : x'.Valid) (hκ : κb x'.bearer)
    (hG : x'.G = false) (hu : bu x' = 0) :
    ∃ y' : OPres spec.whole, Run bCtx' 0 3 x' y' ∧ bπ' y' = (true, 3) := by
  obtain ⟨y', hR, hy'⟩ := bearing_conn_realization x' hv hκ hG hu
  exact ⟨y', realizes_run bhpieces 0 3 x' y' ⟨rfl, rfl, rfl, rfl⟩ hR, hy'⟩

/-- **Maps to the inner and external accounts.**  A run of the connected context projects to a run of the
external supply's account (the drive) and each segment is, on its interval, the assembly of its bearer and its
channel history (the member responses are derived). -/
theorem bearing_conn_external {a c : ℝ} {x y : OPres spec.whole} (r : Run bCtx' a c x y) :
    Run (extDyn (1 / 4) 1 bDr) a c (bu x) (bu y) :=
  conn_run_external (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (h := bh) (lo := 1 / 4) (hi := 1)
    (κ := κb) (Dr := bDr) (al := spec.attachAllowed ini)
    (Lreg := RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (1 : ℝ)) (hunit := bunit) r

theorem bearing_conn_member_histories {a c : ℝ} {p : ℝ → OPres spec.whole} (hp : bCtx'.L.Adm a c p) :
    Agree a c p (bFun.fnSeg (p a).G (p a).a (fun t => (p t).chan)) :=
  bFun.agree_fnSeg (al := spec.attachAllowed ini)
    (Lreg := RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (1 : ℝ)) (hunit := bunit) hp.1

/-! ### The explicit connected history from the standard data -/

/-- Connected settlement from the standard data with member 2 absent, at drive `t`: contact engages at drive
`3/2`. -/
def bs1 (t : ℝ) : ℝ := if t ≤ 3 / 2 then 2 * t / 3 else (2 * t + 2) / 5

/-- Connected settlement with member 2 present, at drive `t`: contact engages at drive `5/2`. -/
def bs2 (t : ℝ) : ℝ := if t ≤ 5 / 2 then 2 * t / 5 else (2 * t + 2) / 7

/-- The explicit presents: the endogenous load is `t − bh · σ`. -/
def bpres1 (t : ℝ) : OPres spec.whole :=
  bFun.assemble false (fun b _ => dat b) ⟨t - bh * bs1 t, bs1 t⟩

def bpres2 (t : ℝ) : OPres spec.whole :=
  bFun.assemble true (fun b _ => dat b) ⟨t - bh * bs2 t, bs2 t⟩

theorem dat_0 : dat 0 = (1, 0) := by simp [dat]
theorem dat_1 : dat 1 = (1, 1) := by simp [dat]
theorem dat_2 : dat 2 = (1, 0) := by simp [dat]

theorem bpres1_valid {t : ℝ} (ht : 0 ≤ t) : (bpres1 t).Valid := by
  unfold bpres1
  rw [bFun.valid_assemble_iff, chanOk_false]
  by_cases h1 : t ≤ 3 / 2
  · have e : bs1 t = 2 * t / 3 := by unfold bs1; rw [if_pos h1]
    simp only [e, dat_0, dat_1, dat_2, bh, contact]
    refine ⟨⟨by norm_num, by linarith, by linarith⟩, ⟨by norm_num, by linarith, by linarith⟩, ?_⟩
    rw [max_eq_right (by linarith)]
    first | linarith | (norm_num <;> linarith)
  · have h1' : 3 / 2 < t := lt_of_not_ge h1
    have e : bs1 t = (2 * t + 2) / 5 := by unfold bs1; rw [if_neg h1]
    simp only [e, dat_0, dat_1, dat_2, bh, contact]
    refine ⟨⟨by norm_num, by linarith, by linarith⟩, ⟨by norm_num, by linarith, by linarith⟩, ?_⟩
    rw [max_eq_left (by linarith)]
    first | linarith | (norm_num <;> linarith)

theorem bpres2_valid {t : ℝ} (ht : 0 ≤ t) : (bpres2 t).Valid := by
  unfold bpres2
  rw [bFun.valid_assemble_iff, chanOk_true]
  by_cases h1 : t ≤ 5 / 2
  · have e : bs2 t = 2 * t / 5 := by unfold bs2; rw [if_pos h1]
    simp only [e, dat_0, dat_1, dat_2, bh, contact]
    refine ⟨⟨by norm_num, by linarith, by linarith⟩, ⟨by norm_num, by linarith, by linarith⟩,
      ⟨by norm_num, by linarith, by linarith⟩, ?_⟩
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    first | linarith | (norm_num <;> linarith)
  · have h1' : 5 / 2 < t := lt_of_not_ge h1
    have e : bs2 t = (2 * t + 2) / 7 := by unfold bs2; rw [if_neg h1]
    simp only [e, dat_0, dat_1, dat_2, bh, contact]
    refine ⟨⟨by norm_num, by linarith, by linarith⟩, ⟨by norm_num, by linarith, by linarith⟩,
      ⟨by norm_num, by linarith, by linarith⟩, ?_⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    first | linarith | (norm_num <;> linarith)

theorem bpres1_drive (t : ℝ) : bu (bpres1 t) = t := by
  simp only [bu, driveOf, bpres1, Functional.assemble, Equiv.refl_apply]
  ring

theorem bpres2_drive (t : ℝ) : bu (bpres2 t) = t := by
  simp only [bu, driveOf, bpres2, Functional.assemble, Equiv.refl_apply]
  ring

/-- **Any segment of the connected context from the standard bearer with drive `t` is the explicit family.** -/
theorem bearing_conn_first_segment {a c : ℝ} (ha : 0 ≤ a) {p : ℝ → OPres spec.whole}
    (hp : bCtx'.L.Adm a c p) (hb : (p a).bearer = ⟨false, fun b _ => dat b⟩)
    (hd : ∀ t, a ≤ t → t ≤ c → bu (p t) = t) (hac : a ≤ c) :
    ∀ t, a ≤ t → t ≤ c → p t = bpres1 t := by
  intro t h1 h2
  have hbt : (p t).bearer = ⟨false, fun b _ => dat b⟩ := (hp.1.2.1 t h1 h2).trans hb
  refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1) (Λ := 1)
    (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (hp.1.1 t h1 h2)
    (bpres1_valid (le_trans ha h1)) (by rw [hbt]; rfl) (by rw [hbt]; exact κb_dat false) ?_
  exact (hd t h1 h2).trans (bpres1_drive t).symm

/-- **The connected admission event, concretely**: at drive `2` the settlement drops `6/5 → 4/5`, the inner
load jumps up `7/5 → 8/5`, and the drive stays `2`.  The inner reference is *not* continuous through the
event; the outer drive is. -/
theorem bearing_conn_event :
    CEvent (spec.attachAllowed ini) bu (bpres1 2) (bpres2 2) ∧
      (bpres1 2).σ = 6 / 5 ∧ (bpres2 2).σ = 4 / 5 ∧ (bpres1 2).x = 7 / 5 ∧ (bpres2 2).x = 8 / 5 ∧
      bu (bpres1 2) = 2 ∧ bu (bpres2 2) = 2 := by
  have s1 : bs1 2 = 6 / 5 := by unfold bs1; rw [if_neg (by norm_num)]; norm_num
  have s2 : bs2 2 = 4 / 5 := by unfold bs2; rw [if_pos (by norm_num)]; norm_num
  have e1 : (bpres1 2).σ = 6 / 5 := by simp only [bpres1, Functional.assemble, s1]
  have e2 : (bpres2 2).σ = 4 / 5 := by simp only [bpres2, Functional.assemble, s2]
  refine ⟨?_, e1, e2, ?_, ?_, bpres1_drive 2, bpres2_drive 2⟩
  · have := bpres1_valid (t := 2) (by norm_num)
    have := bpres2_valid (t := 2) (by norm_num)
    unfold bpres1 bpres2
    refine (Opt3Spec.attach_cevent_iff' spec ini bu _ _ _ _ _ _ _ _).2 ?_
    refine ⟨bpres1_valid (by norm_num), bpres2_valid (by norm_num), ?_, ?_, ?_, ?_⟩
    · exact (bpres2_drive 2).trans (bpres1_drive 2).symm
    · simp [Functional.assemble]
    · simp [Functional.assemble]
    · simp [Functional.assemble, ini, dat]
  · simp only [bpres1, Functional.assemble, s1, bh]; norm_num
  · simp only [bpres2, Functional.assemble, s2, bh]; norm_num

/-- **The shared response changes with positive duration**: along the standard first segment the settlement is
`0` at drive `0` and `1` at drive `3/2` (the contact kink) and `6/5` at drive `2`. -/
theorem bearing_conn_response_changes :
    (bpres1 0).σ = 0 ∧ (bpres1 (3 / 2)).σ = 1 ∧ (bpres1 2).σ = 6 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bpres1, Functional.assemble, bs1]; norm_num
  · simp only [bpres1, Functional.assemble, bs1]; norm_num
  · simp only [bpres1, Functional.assemble, bs1]; rw [if_neg (by norm_num)]; norm_num

/-! ### The same-witness admission run

The theorems below expose the *actual* run together with the segments, the intermediate presents and the
event that compose it (`SegEvtSeg`): the first segment, the event and the second segment share the presents
`p 2`, `z`, `q 2` of one realization, and `w.run` is the `Run` assembled from exactly these pieces. -/

/-- **Same-witness admission run, from every class start.**  From EVERY formed present of the class in
organization `false` at drive `0` there is a realization `w` of *drive rising on `[0,2]` ; admission at drive
`2` ; drive rising on `[2,3]`*, with its segments, intermediate presents and event exposed: organization
`false` and drive `t` along the first segment, organization `true` and drive `2` just after the event, drive `t`
along the second, ending in organization `true` at drive `3`.  The actual run is `w.run`.  No claim is made here
that the shared response changes (it does for the standard data: `bearing_conn_standard_admission_run`). -/
theorem bearing_conn_admission_run (x' : OPres spec.whole) (hv : x'.Valid)
    (hκ : κb x'.bearer) (hG : x'.G = false) (hu : bu x' = 0) :
    ∃ (y' : OPres spec.whole) (w : SegEvtSeg bCtx' 0 2 3 x' y'),
      (∀ t, 0 ≤ t → t ≤ 2 → (w.p t).G = false ∧ bu (w.p t) = t) ∧
      (w.p 2).G = false ∧ bu (w.p 2) = 2 ∧ w.z.G = true ∧ bu w.z = 2 ∧
      (∀ t, 2 ≤ t → t ≤ 3 → (w.q t).G = true ∧ bu (w.q t) = t) ∧ bπ' y' = (true, 3) := by
  obtain ⟨y', hR, hy'⟩ := bearing_conn_realization x' hv hκ hG hu
  have hR' : Realizes bCtx' bπ' [KPiece.seg 0 2 (fun t => ((false : Bool), t)),
      KPiece.evt 2 ((false : Bool), (2 : ℝ)) ((true : Bool), (2 : ℝ)),
      KPiece.seg 2 3 (fun t => ((true : Bool), t))] x' y' := hR
  obtain ⟨w, h1, h2, h3, h4⟩ := SegEvtSeg.of_realizes hR'
  refine ⟨y', w, fun t ht0 ht2 => ?_, ?_, ?_, ?_, ?_, fun t ht2 ht3 => ?_, hy'⟩
  · have := h1 t ht0 ht2
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · exact congrArg Prod.fst h2
  · exact congrArg Prod.snd h2
  · exact congrArg Prod.fst h3
  · exact congrArg Prod.snd h3
  · have := h4 t ht2 ht3
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem bearing_extend_dat :
    spec.extend (fun b _ => dat b) ((1 : ℝ), (0 : ℝ)) = fun b _ => dat b := by
  funext b hb
  unfold Opt3Spec.extend
  split_ifs with h0 h1
  · subst h0; rfl
  · subst h1; rfl
  · have h2 : b = 2 := by
      exact Opt3Spec.fin3_cases (fun b => ¬b = 0 → ¬b = 1 → b = 2)
        (fun h _ => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => rfl) b h0 h1
    subst h2
    simp [dat_2]

/-- **Same-witness admission run with the changing response, standard data.**  From any formed present of the
standard bearer (organization `false`, the standard installed data) at drive `0` there is a realization `w` of
the same drive pieces whose first segment is the explicit family `bpres1`, whose intermediate present is the
explicit admitted present `bpres2 2` and whose second segment is `bpres2`; every piece is built by the common
constructors (`exists_conn_seg`, `exists_conn_attach'`).  On THIS realization the shared response is `0` at
drive `0`, `1` at drive `3/2`, `6/5` at the drive `2` of the event, and drops to `4/5` across it while the inner
load jumps `7/5 → 8/5` and the drive stays `2`.  This is the standard-data computation tied to the realized
admission; it is not a strict-change theorem for other class starts. -/
theorem bearing_conn_standard_admission_run (x' : OPres spec.whole) (hv : x'.Valid)
    (hb : x'.bearer = ⟨false, fun b _ => dat b⟩) (hu : bu x' = 0) :
    ∃ (y' : OPres spec.whole) (w : SegEvtSeg bCtx' 0 2 3 x' y'),
      (∀ t, 0 ≤ t → t ≤ 2 → w.p t = bpres1 t) ∧
      (w.p 0).σ = 0 ∧ (w.p (3 / 2)).σ = 1 ∧ (w.p 2).σ = 6 / 5 ∧ (w.p 2).x = 7 / 5 ∧
      bu (w.p 2) = 2 ∧ w.z = bpres2 2 ∧ w.z.σ = 4 / 5 ∧ w.z.x = 8 / 5 ∧ bu w.z = 2 ∧
      (∀ t, 2 ≤ t → t ≤ 3 → w.q t = bpres2 t) ∧ bπ' y' = (true, 3) := by
  have hκ : κb x'.bearer := by rw [hb]; exact κb_dat false
  -- first segment, from the standard bearer at drive t
  obtain ⟨p, hp, hpb⟩ := bh_seg_exists_bearer x'.bearer hκ (a := 0) (c := 2) (le_refl 0)
  have hp0 : p 0 = x' := by
    refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1)
      (Λ := 1) (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (hp.1.1 0 (le_refl 0) (by norm_num))
      hv (hpb 0 (le_refl 0) (by norm_num)).1 (by rw [(hpb 0 (le_refl 0) (by norm_num)).1]; exact hκ) ?_
    exact ((hpb 0 (le_refl 0) (by norm_num)).2).trans hu.symm
  have hp_eq : ∀ t, 0 ≤ t → t ≤ 2 → p t = bpres1 t := by
    refine bearing_conn_first_segment (a := 0) (c := 2) (le_refl 0) hp ?_
      (fun t h1 h2 => (hpb t h1 h2).2) (by norm_num)
    rw [(hpb 0 (le_refl 0) (by norm_num)).1, hb]
  -- the event, from the end of the first segment
  have hv2 : (p 2).Valid := (bCtx'.formed hp 2 (by norm_num) (le_refl 2)).1
  have hcl2 := (bCtx'.formed hp 2 (by norm_num) (le_refl 2)).2
  have hb2 : (p 2).bearer = ⟨false, fun b _ => dat b⟩ := (hpb 2 (by norm_num) (le_refl 2)).1.trans hb
  have hG2 : (p 2).G = false := congrArg Sigma.fst hb2
  obtain ⟨z, hev, hclz, hzG, hdz, hzb⟩ := exists_conn_attach' spec bFun (bConnFits bh_pos) (by norm_num)
    bh_pos ini ((1 : ℝ), (0 : ℝ)) ini_entrant bhent hv2 hG2 hcl2
  have hzbear : z.bearer = ⟨true, fun b _ => dat b⟩ := by
    rw [hzb (fun b _ => dat b) hb2, bearing_extend_dat]
  have hdp2 : bu (p 2) = 2 := (hpb 2 (by norm_num) (le_refl 2)).2
  have hz2 : bu z = 2 := hdz.trans hdp2
  have hzv : z.Valid := hev.2.1
  -- second segment, from the admitted bearer at drive t
  obtain ⟨q, hq, hqb⟩ := bh_seg_exists_bearer ⟨true, fun b _ => dat b⟩ (κb_dat true) (a := 2) (c := 3)
    (by norm_num)
  have hq2 : q 2 = z := by
    refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1)
      (Λ := 1) (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (hq.1.1 2 (le_refl 2) (by norm_num))
      hzv ((hqb 2 (le_refl 2) (by norm_num)).1.trans hzbear.symm)
      (by rw [(hqb 2 (le_refl 2) (by norm_num)).1]; exact κb_dat true) ?_
    exact ((hqb 2 (le_refl 2) (by norm_num)).2).trans hz2.symm
  have hq_eq : ∀ t, 2 ≤ t → t ≤ 3 → q t = bpres2 t := by
    intro t h1 h2
    refine bFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (h := bh) (m := 1)
      (Λ := 1) (Dr := bDr) (bConnFits bh_pos) (by norm_num) bh_pos (hq.1.1 t h1 h2)
      (bpres2_valid (by linarith)) ?_ (by rw [(hqb t h1 h2).1]; exact κb_dat true) ?_
    · rw [(hqb t h1 h2).1]; rfl
    · exact ((hqb t h1 h2).2).trans (bpres2_drive t).symm
  have hz_eq : z = bpres2 2 := by
    rw [← hq2]; exact hq_eq 2 (le_refl 2) (by norm_num)
  obtain ⟨hev', e1, e2, e3, e4, -, -⟩ := bearing_conn_event
  obtain ⟨c0, c1, c2⟩ := bearing_conn_response_changes
  refine ⟨q 3, ⟨p, q, z, by norm_num, by norm_num, hp, hp0, ⟨hev, hcl2, hclz⟩, hq, hq2, rfl⟩, hp_eq, ?_, ?_, ?_, ?_,
    hdp2, hz_eq, ?_, ?_, hz2, hq_eq, ?_⟩
  all_goals try dsimp only
  · rw [hp_eq 0 (le_refl 0) (by norm_num)]; exact c0
  · rw [hp_eq (3 / 2) (by norm_num) (by norm_num)]; exact c1
  · rw [hp_eq 2 (by norm_num) (le_refl 2)]; exact c2
  · rw [hp_eq 2 (by norm_num) (le_refl 2)]; exact e3
  · rw [hz_eq]; exact e2
  · rw [hz_eq]; exact e4
  · exact Prod.ext (congrArg Sigma.fst (hqb 3 (by norm_num) (le_refl 3)).1) (hqb 3 (by norm_num) (le_refl 3)).2

/-! ### The discriminator: the MathDev-06 description does not determine what the connection reads -/

/-- Standard data with the stiffness of member 0 doubled. -/
def dat2 : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (2, 0) else dat b

/-- **The old interface is insufficient for this external connection.**  Two formed presents of the class `κb`
with the same retained MathDev-06 description — organization `false` and load `1` — but different settlement
(`1` against `1/2`) have different drives (`3/2` against `5/4`); an external law that reads the drive (the point
law `u ≤ 11/8`) accepts one and rejects the other.  Hence no function of `(organization, load)` determines the
quantity this connection reads. -/
theorem bearing_old_interface_insufficient :
    ∃ p q : OPres spec.whole, p.Valid ∧ q.Valid ∧ κb p.bearer ∧ κb q.bearer ∧
      p.G = q.G ∧ p.x = q.x ∧ p.σ ≠ q.σ ∧ bu p ≠ bu q ∧ ¬ bu p ≤ 11 / 8 ∧ bu q ≤ 11 / 8 := by
  have hp : (bFun.assemble false (fun b _ => dat b) ⟨1, 1⟩).Valid := by
    rw [bFun.valid_assemble_iff, chanOk_false]
    simp [dat, contact]
  have hq : (bFun.assemble false (fun b _ => dat2 b) ⟨1, 1 / 2⟩).Valid := by
    rw [bFun.valid_assemble_iff, chanOk_false]
    simp only [dat2, dat, contact]
    norm_num
  have hκq : κb ⟨false, fun b _ => dat2 b⟩ := by
    refine ⟨?_, ⟨?_, ?_⟩, fun h => (((Opt3Spec.memb_false_iff 2).1 h) rfl).elim⟩ <;>
      norm_num [dat2, dat]
  refine ⟨_, _, hp, hq, κb_dat false, hκq, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Functional.assemble]
  · simp only [bu, driveOf, Functional.assemble, Equiv.refl_apply, bh]; norm_num
  · simp only [bu, driveOf, Functional.assemble, Equiv.refl_apply, bh]; norm_num
  · simp only [bu, driveOf, Functional.assemble, Equiv.refl_apply, bh]; norm_num

/-- No function of the retained MathDev-06 description `(organization, load)` determines the drive on formed
presents of the class. -/
theorem bearing_no_function_of_old_interface :
    ¬ ∃ f : Bool × ℝ → ℝ, ∀ p : OPres spec.whole, p.Valid → κb p.bearer → bu p = f (p.G, p.x) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, q, hpv, hqv, hpκ, hqκ, hG, hx, _, hne, _, _⟩ := bearing_old_interface_insufficient
  exact hne ((hf p hpv hpκ).trans (by rw [hG, hx]; exact (hf q hqv hqκ).symm))

/-! ### Cascade's formed-relative interface for the feedback context -/

/-- **The feedback bearing context, at Cascade's formed-relative interface.**  The fitting (the common `Driven`
principle for the feedback realizer) gives Cascade's `StepsLiftAtTargets` for the keyed timed trace
`(time, (organization, drive))` and the run relation of the connected context: the formed-relative `StepsLiftAtTargets` condition at the run-step targets: a formed start with the right retained
value continues a boundary-level run step to a run whose end has the same key (organization and drive) at the end.  This is
the endpoint-key statement; profile-preserving reconstruction (supplied segment profiles and two-sided event readouts) is the separate `krun_lift`.  Formed-relative, not
unrestricted `StepsLift`; the unkeyed output is not the criterion. -/
theorem bearing_conn_backAtTargets :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary bπ') (RunRel bCtx') :=
  driven_backAtTargets bhSegFit bhEvFit

end

end ASIInterp.BearingFeedback
