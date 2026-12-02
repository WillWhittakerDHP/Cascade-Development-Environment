import ASIMath.ChannelFit
import ASIMath.ChannelSeg
import ASIMath.Corridor
import ASIMath.OptionalAssembly
import ASIMath.OptionalRealization
import ASIInterp.BearingSolve

/-!
# ASIInterp.BearingTrace — bearing member data assembled into profile-preserving composition

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Real numbers (Mathlib, pinned `v4.35.0`).  Uses the interpreted laws of
`ASIInterp.BearingR` (`spec`, `contact`, `seg1`, `seg2`, `event_2`) without change.

## Interpretation (supplied premises as in `BearingR`; no actual-house warrant)

Same physical premises as `BearingR`: a rigid beam on a linear bearing (member 0) and unilateral contact
bearings (member 1, and the optional member 2 admitted by an event), shared settlement `σ`, exogenous
load `P`, reactions summing to the load, quasi-static, instantaneous admission.

## What is added

* `bFun`: the bearing whole is **functional** (`ASIMath.Functional`): each reaction is determined by the
  member's own datum and the shared settlement (`k σ` or `contact k g σ`).
* `bFits`: for every bearer in the class `κb` (member-0 stiffness `≥ 1`, positive stiffness of the others)
  the channel condition is the **pooled equation** `pool σ = P`, with pooled slope `≥ 1`
  (`SlopeAgg`), from the member laws; so existence, uniqueness and the rate bound of `σ` follow.
* `bCtx`: the bearing dynamics in the **loading context** `bJ` (load reading only: corridor
  `(1/4)(t−s) ≤ P t − P s ≤ (t−s)`, which forbids rest) and the class `κb`.
* `bSegFit`, `bEvFit`: **specified-trace fitting** for the interface trace `bπ = (organization, load)`
  (installed data and `σ` forgotten): from any formed start of the class with the same organization and
  load, a segment with the same load profile exists (`ChannelFit.segFit_pooled`); an admission event
  transfers (the admitted member enters with `ini`-data; the successor settlement exists by the IVT).
* `bearing_segment_from_member_data`, `bearing_segment_unique`: **a joint segment is constructed from the
  independently supplied member data and a load profile** (any bearer of the class, any load profile with
  drift at most `1`), with no previously formed behaviour assumed, and within the class it is unique
  (`ChannelSeg`).
* `bearing_trace_run`, `bearing_contSufficient`, `bearing_bRun_iff_tmach`, `bearing_realization_is_seg1`: the
  realization is an actual `Run` of `bCtx` (time-chained pieces), `bπ` is continuation-sufficient for the context
  (sufficiency only), boundary runs through `bπ` are the runs of the trace machine, and the realization from the
  interpreted start is `seg1` on the first segment `[0,2]` (not claimed for the whole composed run).
* `bearing_trace_realization`: the retained run *segment `[0,2]` (load rising, member 2 absent) ;
  admission at load `2` ; segment `[2,3]`* is **realized from every formed start of the class in organization `false` at load `0`**, with the
  load profile on each segment and the readouts of the event kept exactly (`Realizes`).
* `bearing_data_changes_settlement`: two different installed data give two different settlements along
  realizations of the SAME retained profile, so the realization is not a copy of `seg1`.
* `bearing_segfit_fails_outside_class`: the class is needed — with member-0 stiffness `1/4` (outside `κb`)
  a segment of the same load profile from that start does not exist, so `SegFit` for the lossy trace `bπ` FAILS
  when the class condition is dropped (the pooled slope no longer bounds the settlement rate by the load rate).
* `bearing_profile_discriminates`: two load profiles with the same endpoints, both formed behaviours of
  the bearing dynamics without the loading context, only one admitted in it; so the interval readout is
  material (not endpoint-checkable); `bearing_rest_forbidden`: rest is not admitted, so the
  constant-boundary-and-rest mechanism of `Contextual` does not apply.
* `bearing_member_histories`: every realized segment agrees on its interval with the assembly of its own
  bearer and channel history, so its member histories are the functional responses (`fnSeg`).

Scope.  The class `κb` and the loading context `bJ` are supplied; `σ`-reading contexts are NOT covered
by the retained trace.  `bπ` forgets installed data, so fitting needs a class: `bearing_segfit_fails_outside_class` shows `SegFit` fails at member-0 stiffness `1/4` (the threshold `1` is not
shown sharp); the gap condition (`0 ≤ gap`, used for the floor) and the positivity of the
other stiffnesses are used by the proof and NOT shown necessary.  The entering member always has datum `(1,0)`.
The realizations start from organization `false` at load `0` (retained start), and their base witnesses are the
inherited `seg1`, `event_2`, `seg2` of `BearingR` (`bKRun`); other starts are reached by the fitting transfer.
`bearing_realization_is_seg1` identifies the first-segment realization from the interpreted start with `seg1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.BearingTrace

open ASIMath ASIMath.Move ASIInterp.BearingR

noncomputable section

/-! ### The bearing whole is functional -/

/-- Reaction of member `b` with datum `d = (stiffness, gap)` at settlement `σ`. -/
def breaction (b : Fin 3) (d : ℝ × ℝ) (σ : ℝ) : ℝ :=
  if b = 0 then d.1 * σ else contact d.1 d.2 σ

/-- **The bearing whole is functional**: law = domain (positive stiffness, nonnegative load and
settlement) and the response is `breaction`. -/
def bFun : Functional spec.whole where
  resp := fun b d _ σ => breaction b d σ
  dom := fun _ d P σ => 0 < d.1 ∧ 0 ≤ P ∧ 0 ≤ σ
  law_iff := by
    intro b d P σ v
    show (0 < d.1 ∧ 0 ≤ P ∧ 0 ≤ σ ∧ (if b = 0 then v = d.1 * σ
        else (σ ≤ d.2 ∧ v = 0) ∨ (d.2 ≤ σ ∧ v = d.1 * (σ - d.2)))) ↔
      (0 < d.1 ∧ 0 ≤ P ∧ 0 ≤ σ) ∧ v = breaction b d σ
    by_cases hb : b = 0
    · simp [breaction, hb, and_assoc]
    · simp only [hb, ite_false, breaction]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, h2, h3⟩, contact_of_law h1 h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, h2, h3, by rw [h4]; exact law_of_contact _ _ _⟩

/-- The class of bearers: member-0 stiffness `≥ 1`, positive stiffness of member 1 and of member 2
when present. -/
def κb (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) : Prop :=
  1 ≤ (b.2 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧
    (0 < (b.2 1 (Or.inl Opt3Spec.fin3_ne_12)).1 ∧ 0 ≤ (b.2 1 (Or.inl Opt3Spec.fin3_ne_12)).2) ∧
    ∀ h : spec.whole.mem b.1 2, 0 < (b.2 2 h).1 ∧ 0 ≤ (b.2 2 h).2

theorem slope_pool (k0 : ℝ) (hk0 : 1 ≤ k0) (r : ℝ → ℝ) (hc : Continuous r) (hm : Monotone r) :
    SlopeAgg (fun σ => k0 * σ + r σ) 1 :=
  ⟨one_pos, (continuous_const.mul continuous_id).add hc, fun s t h => by
    have := hm h
    nlinarith [mul_nonneg (sub_nonneg.2 hk0) (sub_nonneg.2 h)]⟩

theorem contact_zero (k : ℝ) {g : ℝ} (hg : 0 ≤ g) : contact k g 0 = 0 := by
  unfold contact
  rw [zero_sub, max_eq_right (by linarith)]
  ring

theorem contact_cont (k g : ℝ) : Continuous (contact k g) := by
  unfold contact; fun_prop

/-- Reduction of channel-level formation, organization `false`. -/
theorem chanOk_false (a : Asg spec.whole.St (spec.whole.mem false)) (x σ : ℝ) :
    bFun.ChanOk false a ⟨x, σ⟩ ↔
      (0 < (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧ 0 ≤ x ∧ 0 ≤ σ) ∧
      (0 < (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 ∧ 0 ≤ x ∧ 0 ≤ σ) ∧
      (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * σ +
        contact (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 σ = x := by
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨hd 0 (Or.inl Opt3Spec.fin3_ne_02), hd 1 (Or.inl Opt3Spec.fin3_ne_12), hb⟩
  · rintro ⟨h0, h1, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact Opt3Spec.fin3_cases (fun b => ∀ h : spec.whole.mem false b, bFun.dom b (a b h) x σ)
      (fun _ => h0) (fun _ => h1) (fun h => (((Opt3Spec.memb_false_iff 2).1 h) rfl).elim) b hb'

/-- Reduction of channel-level formation, organization `true`. -/
theorem chanOk_true (a : Asg spec.whole.St (spec.whole.mem true)) (x σ : ℝ) :
    bFun.ChanOk true a ⟨x, σ⟩ ↔
      (0 < (a 0 (Opt3Spec.memb_true 0)).1 ∧ 0 ≤ x ∧ 0 ≤ σ) ∧
      (0 < (a 1 (Opt3Spec.memb_true 1)).1 ∧ 0 ≤ x ∧ 0 ≤ σ) ∧
      (0 < (a 2 (Opt3Spec.memb_true 2)).1 ∧ 0 ≤ x ∧ 0 ≤ σ) ∧
      (a 0 (Opt3Spec.memb_true 0)).1 * σ +
        contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 σ +
        contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 σ = x := by
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨hd 0 (Opt3Spec.memb_true 0), hd 1 (Opt3Spec.memb_true 1), hd 2 (Opt3Spec.memb_true 2), hb⟩
  · rintro ⟨h0, h1, h2, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact Opt3Spec.fin3_cases (fun b => ∀ h : spec.whole.mem true b, bFun.dom b (a b h) x σ)
      (fun _ => h0) (fun _ => h1) (fun _ => h2) b hb'

/-- **The bearing whole has the pooled compatibility structure on the class `κb`**: pooled slope `≥ 1`,
target the load itself (`1`-Lipschitz), floor `0`. -/
theorem bFits : bFun.Fits (Equiv.refl ℝ) (Equiv.refl ℝ) κb 1 1 := by
  rintro ⟨G, a⟩ hκ
  obtain ⟨hk0, ⟨hk1, hg1⟩, hk2⟩ := hκ
  cases G
  · -- organization false
    refine ⟨fun σ => (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * σ +
      contact (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 σ,
      id, 0, slope_pool _ hk0 _ (contact_cont _ _) (fun s t h => contact_mono hk1 h),
      fun x y => by simp, ?_, ?_, ?_⟩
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
  · -- organization true
    obtain ⟨hk2', hg2⟩ := hk2 (Opt3Spec.memb_true 2)
    refine ⟨fun σ => (a 0 (Opt3Spec.memb_true 0)).1 * σ +
      (contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 σ +
        contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 σ),
      id, 0, slope_pool _ hk0 _ ((contact_cont _ _).add (contact_cont _ _))
        (fun s t h => add_le_add (contact_mono hk1 h) (contact_mono hk2' h)),
      fun x y => by simp, ?_, ?_, ?_⟩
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

/-! ### The loading context and the interface trace -/

/-- The retained interface trace: organization and load (installed data and settlement forgotten). -/
abbrev bπ : OPres spec.whole → Bool × ℝ := fun p => (p.G, p.x)

/-- **The loading context**: the load rises at a rate between `1/4` and `1`.  It reads only the retained
load trace and it forbids rest. -/
def bJ : ILaw ℝ (OPres spec.whole) := CorridorLaw (fun p : OPres spec.whole => p.x) (1 / 4) 1

/-- The bearing dynamics in the loading context and the class `κb`. -/
def bCtx : Dyn ℝ (OPres spec.whole) :=
  bDyn.within (fun p => κb p.bearer) bJ (fun a x _ _ => CorridorLaw.unit a x)

/-- **Profile-preserving segment fitting for the bearing whole** (from member data, in the loading context). -/
theorem bSegFit : SegFit bCtx bπ :=
  bFun.segFit_pooled (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (m := 1) (Λ := 1)
    (ρσ := 1) (ρx := 1) bFits (by norm_num) (by norm_num)
    (J := bJ)
    (fun {a c p p'} hag h => CorridorLaw.reads_trace
      (fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)) h)
    (fun {a c p} h s t hs hst ht => by
      simpa using CorridorLaw.abs_drift (by norm_num) h hs hst ht)

/-- **The admission premise**: attaching an entrant of positive stiffness and zero gap to a bearer of the
class keeps it in the class. -/
theorem bent (a' : Asg spec.whole.St (spec.whole.mem false)) (h : κb ⟨false, a'⟩) :
    κb ⟨true, spec.extend a' ((1 : ℝ), (0 : ℝ))⟩ := by
  obtain ⟨hk0, ⟨hk1, hg1⟩, _⟩ := h
  refine ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · simpa [Opt3Spec.extend] using hk0
  · simpa [Opt3Spec.extend] using hk1
  · simpa [Opt3Spec.extend] using hg1
  · simp [Opt3Spec.extend]
  · simp [Opt3Spec.extend]

/-- **Event fitting for the bearing whole** — the common event-lifting principle (`Driven.evFit_ref`) for the
reference-driven bearing realizer `bFits.toDriven`: an admission event from a present of the class transfers
to every formed present of the class with the same organization and load, the admitted member entering with
the admission datum `(1, 0)` (`bent` is the entrant/class closure) and members `0, 1` keeping their data.  The
new settlement is the realizer's solution at the kept load.  The `OEvent` keeps the inner reference (the load),
unlike the feedback account's event, which keeps the drive. -/
theorem bEvFit : EvFit bCtx bπ :=
  refEvFit spec bFun bFits ini ((1 : ℝ), (0 : ℝ)) (by simp [ini]) bent

/-! ### The composed run, realized from member data -/

theorem κb_dat (G : Bool) : κb ⟨G, fun b _ => dat b⟩ := by
  refine ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [dat]

theorem bJ_of_id {a c : ℝ} {p : ℝ → OPres spec.whole} (hp : ∀ t, a ≤ t → t ≤ c → (p t).x = t) :
    bJ.Adm a c p := by
  intro s t hs hst ht
  simp only [hp s hs (le_trans hst ht), hp t (le_trans hs hst) ht]
  constructor <;> nlinarith

/-- The retained pieces: load rising on `[0,2]` with member 2 absent; admission at load `2`; load rising on
`[2,3]` with member 2 present. -/
def bpieces : List (KPiece ℝ (Bool × ℝ)) :=
  [KPiece.seg 0 2 (fun t => (false, t)), KPiece.evt 2 (false, 2) (true, 2),
    KPiece.seg 2 3 (fun t => (true, t))]

/-- **The supplied pieces are realized by the bearing dynamics in the loading context** (the interpreted
`seg1`, `event_2`, `seg2` of `BearingR` witness them). -/
theorem bKRun : KRun bCtx bπ bpieces (false, 0) (true, 3) := by
  refine ⟨by norm_num, ⟨seg1, ⟨seg1_adm (a := 0) (b := 2) (le_refl 0),
    fun t _ _ => κb_dat false, bJ_of_id (fun t _ _ => rfl)⟩, fun t _ _ => rfl⟩, rfl, ?_⟩
  refine ⟨rfl, ⟨seg1 2, seg2 2, ⟨event_2, κb_dat false, κb_dat true⟩, rfl, rfl⟩, ?_⟩
  refine ⟨by norm_num, ⟨seg2, ⟨seg2_adm (a := 2) (b := 3) (le_refl 2),
    fun t _ _ => κb_dat true, bJ_of_id (fun t _ _ => rfl)⟩, fun t _ _ => rfl⟩, rfl, ?_⟩
  exact ⟨rfl, seg2 3, ⟨seg2_valid (by norm_num), κb_dat true⟩, rfl⟩

/-- **Composition through a changing retained trace, realized from member data.**  From EVERY formed
present of the class, in organization `false` at load `0` (any installed data with member-0 stiffness `≥ 1`,
positive stiffness and nonnegative gaps elsewhere), the run *load rising on `[0,2]` ; admission ; load rising
on `[2,3]`* is realized with the supplied load profile on each segment and the supplied readouts at the event,
reaching organization `true` at load `3`. -/
theorem bearing_trace_realization (x' : OPres spec.whole) (hv : x'.Valid) (hκ : κb x'.bearer)
    (hG : x'.G = false) (hx : x'.x = 0) :
    ∃ y' : OPres spec.whole, Realizes bCtx bπ bpieces x' y' ∧ bπ y' = (true, 3) :=
  krun_lift bSegFit bEvFit bpieces (false, 0) (true, 3) x' bKRun ⟨hv, hκ⟩
    (by simp [bπ, hG, hx])

/-- **A joint segment built from member data and a load profile** (generic `ChannelSeg.exists_seg_pooled`):
for every bearer of the class and every nonnegative load profile on `[a,c]` with drift at most `1`, the bearing
dynamics has a segment with that bearer and that load trace. -/
theorem bearing_segment_from_member_data (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G))
    (hκ : κb b) {a c : ℝ} (y : ℝ → ℝ) (hy0 : ∀ t, a ≤ t → t ≤ c → 0 ≤ y t)
    (hdr : ∀ s t, a ≤ s → s ≤ t → t ≤ c → |y t - y s| ≤ 1 * (t - s)) :
    ∃ p : ℝ → OPres spec.whole, bDyn.L.Adm a c p ∧ ∀ t, a ≤ t → t ≤ c → (p t).bearer = b ∧ (p t).x = y t :=
  bFun.exists_seg_pooled (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (m := 1) (Λ := 1)
    (ρσ := 1) (ρx := 1) bFits (by norm_num) (by norm_num) (al := spec.attachAllowed ini)
    (fun a p _ => rbound_unit _ _ a p) b hκ y hy0 hdr

/-- **Uniqueness within the class**: two segments of the bearing dynamics with the same bearer (of the class)
and the same load trace agree on their interval; the joint history is determined by the member data and the load
profile. -/
theorem bearing_segment_unique {a c : ℝ} {p q : ℝ → OPres spec.whole} (hp : bDyn.L.Adm a c p)
    (hq : bDyn.L.Adm a c q) (hb : (p a).bearer = (q a).bearer) (hκ : κb (p a).bearer)
    (hx : ∀ t, a ≤ t → t ≤ c → (p t).x = (q t).x) (hac : a ≤ c) : Agree a c p q := by
  intro t h1 h2
  have hbp := hp.2.1 t h1 h2
  have hbq := hq.2.1 t h1 h2
  refine bFun.seg_unique_pooled (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κb) (m := 1) (Λ := 1)
    bFits (hp.1 t h1 h2) (hq.1 t h1 h2) (hbp.trans (hb.trans hbq.symm)) (hbp ▸ hκ) (hx t h1 h2)

/-- **Rest is not admitted in the loading context** (the context forbids rest): the constant-boundary-and-rest
mechanism of `Contextual` does not apply here. -/
theorem bearing_rest_forbidden {a b : ℝ} (hab : a < b) (x : OPres spec.whole) :
    ¬ bCtx.L.Adm a b (fun _ => x) := fun h =>
  CorridorLaw.not_rest (ch := fun p : OPres spec.whole => p.x) (lo := 1 / 4) (hi := 1)
    (by norm_num) hab x h.2.2

/-- **Member histories are the functional responses.**  Every segment of the bearing dynamics in the context
agrees on its interval with the assembly of its own bearer and its channel history; its member reactions are
`breaction` of the installed datum and the settlement. -/
theorem bearing_member_histories {s e : ℝ} {p : ℝ → OPres spec.whole} (hp : bCtx.L.Adm s e p) :
    Agree s e p (bFun.fnSeg (p s).G (p s).a (fun t => (p t).chan)) ∧
    ∀ t, s ≤ t → t ≤ e → ∀ (b : Fin 3) (h : spec.whole.mem (p t).G b),
      (p t).r b h = breaction b ((p t).a b h) (p t).σ := by
  refine ⟨bFun.agree_fnSeg hp.1, ?_⟩
  intro t h1 h2 b h
  exact ((bFun.law_iff _ _ _ _ _).1 ((hp.1.1 t h1 h2).1 b h)).2

/-! ### Different member data, same retained profile, different settlement -/

/-- Another installed datum family: member 0 stiffness `2`; member 1 stiffness `3`, gap `1/2`;
member 2 stiffness `1`, gap `0`. -/
def datB : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (2, 0) else if b = 1 then (3, 1 / 2) else (1, 0)

/-- The starting present of the other data: load `0`, settlement `0`, no reactions. -/
def xB : OPres spec.whole := spec.pres false datB 0 0 (fun _ => 0)

theorem xB_valid : xB.Valid := by
  unfold xB
  rw [Opt3Spec.valid_false_iff]
  simp [spec, datB]

theorem κb_datB : κb xB.bearer := by
  show κb ⟨false, fun b _ => datB b⟩
  refine ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [datB]

/-- With the other data, a formed present at load `1` has settlement `1/2` (member 1 is exactly at
contact). -/
theorem sigma_B (q : OPres spec.whole) (hv : q.Valid) (hb : q.bearer = xB.bearer) (hx : q.x = 1) :
    q.σ = 1 / 2 := by
  rcases q with ⟨G, x, a, σ, r⟩
  simp only [OPres.bearer, xB, Opt3Spec.pres, Sigma.mk.injEq] at hb
  obtain ⟨rfl, ha⟩ := hb
  have ha := eq_of_heq ha
  subst ha
  simp only at hx
  subst hx
  have := ((chanOk_false _ _ _).1 (bFun.chanOk_of_valid hv)).2.2
  simp only [datB, contact] at this
  norm_num at this
  rcases le_total σ (1 / 2) with h | h
  · rw [max_eq_right (by linarith)] at this
    linarith
  · rw [max_eq_left (by linarith)] at this
    linarith

/-- **The realization from different member data is not a copy of `seg1`.**  There is a realization of the
same retained load profile on `[0,2]`, starting from the present assembled from `datB`, whose settlement at
load `1` is `1/2`, while the interpreted family `seg1` of `BearingR` has settlement `1` there. -/
theorem bearing_data_changes_settlement :
    ∃ p : ℝ → OPres spec.whole, bCtx.L.Adm 0 2 p ∧ p 0 = xB ∧
      (∀ t, 0 ≤ t → t ≤ 2 → bπ (p t) = (false, t)) ∧ (p 1).σ = 1 / 2 ∧ (seg1 1).σ = 1 := by
  obtain ⟨y', hR, _⟩ := bearing_trace_realization xB xB_valid κb_datB rfl rfl
  simp only [bpieces, Realizes] at hR
  obtain ⟨p, _, hp, hp0, hag, _⟩ := hR
  refine ⟨p, hp, hp0, hag, ?_, by norm_num [seg1, σ1, Opt3Spec.pres]⟩
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  refine sigma_B (p 1) (hp.1.1 1 h01 h12) ?_ (congrArg Prod.snd (hag 1 h01 h12))
  rw [hp.1.2.1 1 h01 h12, hp0]

/-! ### The interval profile is material -/

/-- A present of the bearing whole with data `dat`, member 2 absent, load and settlement `x ∈ [0,1]`
(member 1 at rest, reactions `x` and `0`). -/
def sg (x : ℝ) : OPres spec.whole := spec.pres false dat x x (fun b => if b = 0 then x else 0)

theorem sg_valid {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (sg x).Valid := by
  unfold sg
  rw [Opt3Spec.valid_false_iff]
  simp [spec, dat, h0, h1]

theorem sg_adm (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ t → t ≤ 3 → 0 ≤ f t) (hf1 : ∀ t, 0 ≤ t → t ≤ 3 → f t ≤ 1)
    (hr : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 3 → f t - f s ≤ t - s ∧ f s - f t ≤ t - s) :
    bDyn.L.Adm 0 3 (fun t => sg (f t)) := by
  refine ⟨fun t h1 h2 => sg_valid (hf0 t h1 h2) (hf1 t h1 h2), fun t _ _ => rfl, ?_⟩
  intro s t hs hst ht
  have := hr s t hs hst ht
  simp only [sg, Opt3Spec.pres]
  constructor <;> linarith [this.1, this.2]

/-- **Same endpoints, different interval profile, different answer in the loading context.**  Two load
profiles on `[0,3]` from `0` to `1` (organization `false`): the steady rise `t/3` and the delayed rise
`max (t−2) 0`.  Both are formed behaviours of the bearing dynamics *without* the context; only the steady
rise is admitted in the loading context.  An endpoint check cannot separate them, and rest (the constant
profile) is not admitted either. -/
theorem bearing_profile_discriminates :
    ∃ qa qb : ℝ → Bool × ℝ, qa 0 = qb 0 ∧ qa 3 = qb 3 ∧
      (∃ p, bDyn.L.Adm 0 3 p ∧ ∀ t, 0 ≤ t → t ≤ 3 → bπ (p t) = qa t) ∧
      (∃ p, bDyn.L.Adm 0 3 p ∧ ∀ t, 0 ≤ t → t ≤ 3 → bπ (p t) = qb t) ∧
      (∃ p, bCtx.L.Adm 0 3 p ∧ ∀ t, 0 ≤ t → t ≤ 3 → bπ (p t) = qa t) ∧
      ¬ ∃ p, bCtx.L.Adm 0 3 p ∧ ∀ t, 0 ≤ t → t ≤ 3 → bπ (p t) = qb t := by
  have hA := sg_adm (fun t => t / 3) (fun t h _ => by linarith) (fun t _ h => by linarith)
    (fun s t _ h1 _ => by constructor <;> linarith)
  have hB := sg_adm (fun t => max (t - 2) 0) (fun t _ _ => le_max_right _ _)
    (fun t _ h => max_le (by linarith) (by norm_num))
    (fun s t _ h1 _ => by
      constructor
      · rcases le_total (t - 2) 0 with h | h <;> rcases le_total (s - 2) 0 with h' | h' <;>
          simp [max_eq_left, max_eq_right, *] <;> linarith
      · rcases le_total (t - 2) 0 with h | h <;> rcases le_total (s - 2) 0 with h' | h' <;>
          simp [max_eq_left, max_eq_right, *] <;> linarith)
  refine ⟨fun t => (false, t / 3), fun t => (false, max (t - 2) 0), by norm_num, by norm_num,
    ⟨_, hA, fun t _ _ => rfl⟩, ⟨_, hB, fun t _ _ => rfl⟩,
    ⟨_, ⟨hA, fun t _ _ => κb_dat false, ?_⟩, fun t _ _ => rfl⟩, ?_⟩
  · intro s t hs hst ht
    show (1 / 4 : ℝ) * (t - s) ≤ t / 3 - s / 3 ∧ t / 3 - s / 3 ≤ 1 * (t - s)
    constructor <;> linarith
  · rintro ⟨p, hp, hag⟩
    have h := (hp.2.2 0 2 (le_refl 0) (by norm_num) (by norm_num)).1
    have e0 : (p 0).x = max (0 - 2) 0 := congrArg Prod.snd (hag 0 (le_refl 0) (by norm_num))
    have e2 : (p 2).x = max (2 - 2) 0 := congrArg Prod.snd (hag 2 (by norm_num) (by norm_num))
    simp only at h
    rw [e0, e2] at h
    norm_num at h

/-! ### The class is needed: `SegFit` fails for the lossy trace without it -/

/-- The same context without the class condition. -/
def bCtxAll : Dyn ℝ (OPres spec.whole) :=
  bDyn.within (fun _ => True) bJ (fun a x _ _ => CorridorLaw.unit a x)

/-- A soft member-0 stiffness `1/4` (outside `κb`); member 1 as in `dat`; member 2 as in `dat`. -/
def datW : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (1 / 4, 0) else if b = 1 then (1, 1) else (1, 0)

def xW : OPres spec.whole := spec.pres false datW 0 0 (fun _ => 0)

theorem xW_valid : xW.Valid := by
  unfold xW
  rw [Opt3Spec.valid_false_iff]
  simp [spec, datW]

/-- With the soft data a formed present at load `1/4` has settlement `1` (member 1 exactly at contact). -/
theorem sigma_W (q : OPres spec.whole) (hv : q.Valid) (hb : q.bearer = xW.bearer) (hx : q.x = 1 / 4) :
    q.σ = 1 := by
  rcases q with ⟨G, x, a, σ, r⟩
  simp only [OPres.bearer, xW, Opt3Spec.pres, Sigma.mk.injEq] at hb
  obtain ⟨rfl, ha⟩ := hb
  have ha := eq_of_heq ha
  subst ha
  simp only at hx
  subst hx
  have := ((chanOk_false _ _ _).1 (bFun.chanOk_of_valid hv)).2.2
  simp only [datW, contact] at this
  norm_num at this
  rcases le_total σ 1 with h | h
  · rw [max_eq_right (by linarith)] at this
    linarith
  · rw [max_eq_left (by linarith)] at this
    linarith

/-- **`SegFit` for the lossy trace `bπ` fails without the class.**  The interpreted family `seg1` is a segment
(load `t`) in the unclassed context, and `xW` (member-0 stiffness `1/4`) is formed at the same organization and
load; but no segment from `xW` has that load profile: the settlement would have to reach `1` by load `1/4`,
faster than the rate bound `1`. -/
theorem bearing_segfit_fails_outside_class : ¬ SegFit bCtxAll bπ := by
  intro h
  have hseg : bCtxAll.L.Adm 0 2 seg1 :=
    ⟨seg1_adm (a := 0) (b := 2) (le_refl 0), fun _ _ _ => trivial, bJ_of_id (fun t _ _ => rfl)⟩
  obtain ⟨p', hp', hp0, hag⟩ := h (a := 0) (c := 2) (p := seg1) (by norm_num) hseg xW
    ⟨xW_valid, trivial⟩ (by simp [bπ, xW, seg1, Opt3Spec.pres])
  have hq : (1 / 4 : ℝ) ≤ 2 := by norm_num
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hσ : (p' (1 / 4)).σ = 1 := by
    refine sigma_W (p' (1 / 4)) (hp'.1.1 _ h0 hq) ?_ ?_
    · rw [hp'.1.2.1 _ h0 hq, hp0]
    · exact congrArg Prod.snd (hag (1 / 4) h0 hq)
  have hrate := (hp'.1.2.2 0 (1 / 4) (le_refl 0) h0 hq).1
  simp only at hrate
  have h00 : (p' 0).σ = 0 := by rw [hp0]; rfl
  rw [hσ, h00] at hrate
  norm_num at hrate

/-! ### From realization to a run, to continuation sufficiency, and the link to the interpreted `seg1` -/

theorem bpieces_chain : KChain 0 bpieces 3 := by simp [bpieces, KChain]

/-- **The realization is an actual run.**  From every formed start of the class (organization `false`, load `0`)
there is a `Run` of the loading-context dynamics, segment `[0,2]` ; admission ; segment `[2,3]`, ending in
organization `true` at load `3`; it realizes the supplied load profile on each segment (`bearing_trace_realization`). -/
theorem bearing_trace_run (x' : OPres spec.whole) (hv : x'.Valid) (hκ : κb x'.bearer)
    (hG : x'.G = false) (hx : x'.x = 0) :
    ∃ y' : OPres spec.whole, Run bCtx 0 3 x' y' ∧ bπ y' = (true, 3) := by
  obtain ⟨y', hR, hy⟩ := bearing_trace_realization x' hv hκ hG hx
  exact ⟨y', realizes_run bpieces 0 3 x' y' bpieces_chain hR, hy⟩

/-- **The trace `bπ` is continuation-sufficient for the loading context** (sufficiency from fitting; the converse
is not claimed). -/
theorem bearing_contSufficient : ContSufficient bCtx bπ := traceFit_contSufficient bSegFit bEvFit

/-- **The reference-driven bearing context, at Cascade's formed-relative interface.**  The fitting
`bSegFit`/`bEvFit` (both the common `Driven` principle for the reference realizer) give Cascade's
`StepsLiftAtTargets` for the keyed timed trace `(time, (organization, load))` and the run relation of the context:
every formed start with the right retained value continues every boundary-level run with the same targets.
This is the formed-relative statement, not unrestricted `StepsLift`. -/
theorem bearing_backAtTargets :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary bπ) (RunRel bCtx) :=
  driven_backAtTargets bSegFit bEvFit

/-- Boundary runs of the bearing context through `bπ` are exactly the runs of the trace machine. -/
theorem bearing_bRun_iff_tmach (a c : ℝ) (k l : Bool × ℝ) :
    BRun bCtx bπ a c k l ↔ BRun (bCtx.tmach bπ bSegFit) (fun k => k) a c k l :=
  bRun_tmach_iff bSegFit bEvFit a c k l

/-- **A realization from the interpreted start is the interpreted family.**  A segment of the context from
`seg1 0` with load trace `t` agrees on `[0,2]` with the inherited `seg1` of `BearingR`. -/
theorem bearing_realization_is_seg1 {p : ℝ → OPres spec.whole} (hp : bCtx.L.Adm 0 2 p)
    (h0 : p 0 = seg1 0) (hx : ∀ t, 0 ≤ t → t ≤ 2 → (p t).x = t) : Agree 0 2 p seg1 :=
  bearing_segment_unique hp.1 (seg1_adm (a := 0) (b := 2) (le_refl 0)) (by rw [h0])
    (by rw [h0]; exact κb_dat false) (fun t h1 h2 => hx t h1 h2) (by norm_num)

end

end ASIInterp.BearingTrace
