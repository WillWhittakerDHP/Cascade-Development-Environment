import ASIMath.FeedbackRun
import ASIInterp.ThermalTrace

/-!
# ASIInterp.ThermalFeedback — a heated interface under proportional droop control: a connection that reads the interface temperature

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-07 construction, with MathDev-08 consolidation onto `ASIMath.Realization`.  Real numbers (Mathlib, pinned `v4.35.0`).  Uses the interpreted laws of
`ASIInterp.ThermalR`/`ThermalTrace` (`spec`, `tFun`, `κt`, `dat1`, `ini`) without change.

## Interpretation (supplied premises; quasi-static; no actual-house warrant)

A hot end is joined by path 0 to an interface whose temperature `σ` is the shared assignment; path 1 joins the
interface to a far end; path 2, a parallel path, is admitted by an event (as in `ThermalTrace`).  Previously the
hot-end temperature was an exogenous profile.  Here the hot end is held by a **proportional droop
controller** that reads the interface temperature: the controller has a set point `u` (the **drive**,
exogenous, supplied as a profile) and lowers the hot-end temperature in proportion to the interface
temperature,

    hot end = u − th · σ        (th = 1, the controller gain),

i.e. `hot end + th σ = u`.  The hot end is endogenous, `σ` is jointly determined with it, and the controller's
own quantity `u` is what the outer law reads.  Quasi-static: no interface heat capacity, no transient, no
controller dynamics or delay, instantaneous admission.  The set point obeys a rate corridor
`2 (t − s) ≤ u t − u s ≤ 4 (t − s)` (it forbids rest) and stays above `th · tE` (`tE = 5`), and the far ends of
the class are at most `tE` — together these keep the endogenous hot end nonnegative (the law's domain).

## What is shown here

* `tConnFits`: the generic `ConnFits` structure is **discharged from the path laws** on the class
  `κtE` (`κt` with far ends at most `tE`): pooled slope `≥ 2`, target `g0 x + Σ g e` (monotone, `1`-Lipschitz),
  drive set `th tE ≤ u` (the bracket `tgt 0 ≤ pool (u / th)` is proved from the far-end bound).  The class still
  couples paths 0 and 1 (`g0 + g1 ≥ 2`); manual discharge as in MathDev-06.
* `thSegFit`, `thEvFit`, `thKRun`, `thermal_conn_realization`, `thermal_conn_run`: profile-preserving fitting for
  `tπ' = (organization, set point)` and the corresponding event fitting (entrant `(1,0)`; its admissibility under
  the connection is derived by `tent`); the retained pieces *set point `4 + t²` on `[1,3/2]`, path 2 absent ;
  admission at `t = 3/2` ; `4 + t²` on `[3/2,2]`* are realized as an **actual `Run`** of the connected context
  from every formed start of the class in organization `false` at set point `5`; the base witnesses are
  constructed, not supplied.
* `thermal_conn_first_segment`, `thermal_conn_response_changes`, `thermal_conn_event`: from the standard data the connected interface temperature is
  `u/3` (path 2 absent) and `u/4` (present); at `t = 3/2` it drops `25/12 → 25/16` while the endogenous hot end
  jumps up `25/6 → 75/16` and the set point stays `25/4`.
* `thermal_conn_member_histories`, `thermal_conn_external`: member flows are `treaction` of the datum, hot end
  and `σ`; runs project to the external controller's account.

Scope.  The class, the gain, the corridor, the far-end bound and the entrant are supplied; the construction is
the restricted affine negative-feedback family of `ASIMath.Feedback`.  There is no thermal discriminator here (the
bearing use supplies the one required).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalFeedback

open ASIMath ASIMath.Move ASIInterp.ThermalR ASIInterp.ThermalTrace

noncomputable section

/-- **The controller gain.** -/
def th : ℝ := 1

theorem th_pos : 0 < th := by unfold th; norm_num

/-- The bound on the far ends of the class. -/
def tE : ℝ := 5

/-- The class of bearers: `κt` with every far end at most `tE`. -/
def κtE (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) : Prop :=
  κt b ∧ (b.2 1 (Or.inl Opt3Spec.fin3_ne_12)).2 ≤ tE ∧
    ∀ h : spec.whole.mem b.1 2, (b.2 2 h).2 ≤ tE

/-- **The thermal whole has the coupled compatibility structure on the class `κtE`**: pooled slope `≥ 2`,
monotone `1`-Lipschitz target, floor `0`, drive set `th tE ≤ u`. -/
theorem tConnFits : tFun.ConnFits (Equiv.refl ℝ) (Equiv.refl ℝ) κtE th 2 1 (fun d => th * tE ≤ d) := by
  rintro ⟨G, a⟩ ⟨hκ, hE1, hE2⟩
  obtain ⟨⟨hg0, hg0', he0⟩, ⟨hg1, he1, hsum⟩, hk2⟩ := hκ
  have hg0' : (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ≤ 1 := hg0'
  have hg0 : 0 < (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 := hg0
  have he0 : 0 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).2 := he0
  have hg1 : 0 < (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 := hg1
  have he1 : 0 ≤ (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 := he1
  have hsum : 2 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 := hsum
  have hE1' : (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 ≤ tE := hE1
  have hE0 : 0 ≤ tE := le_trans he1 hE1'
  have hth : 0 < th := th_pos
  cases G
  · refine ⟨fun σ => ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1) * σ,
      fun x => (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x +
        (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2, 0,
      slope_lin _ _ (by norm_num) hsum, fun x y => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 *
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 -
          ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * y + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 *
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2) = (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * (x - y) := by ring
      show |_ - _| ≤ 1 * |x - y|
      rw [this, abs_mul, abs_of_pos hg0]
      nlinarith [abs_nonneg (x - y)]
    · intro x y hxy
      show (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x +
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 ≤
        (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * y +
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2
      have := mul_le_mul_of_nonneg_left hxy hg0.le
      linarith
    · intro x σ hok
      obtain ⟨⟨_, _, hx⟩, _, hb⟩ := (chanOk_false a x σ).1 hok
      refine ⟨hx, ?_⟩
      simp only [Equiv.refl_apply]
      linarith
    · intro x σ hx hσ hb
      have hb' : (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * (x - σ) +
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * ((a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 - σ) = 0 := by
        have := hb
        simp only [Equiv.refl_apply] at this
        linarith
      simp only [Equiv.refl_apply] at hx
      exact (chanOk_false a x σ).2 ⟨⟨hg0, he0, hx⟩, ⟨hg1, he1⟩, hb'⟩
    · intro y hy
      show ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1) * 0 ≤ _
      nlinarith [mul_nonneg hg0.le hy, mul_nonneg hg1.le he1]
    · intro d hd
      have hd' : th * tE ≤ d := hd
      have hdE : tE ≤ d / th := (le_div_iff₀ hth).2 (by linarith)
      refine ⟨by nlinarith [mul_nonneg hth.le hE0], ?_⟩
      show (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * 0 +
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 ≤
        ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1) * (d / th)
      have h1 := mul_le_mul_of_nonneg_left hE1' hg1.le
      have h2 := mul_le_mul_of_nonneg_left hdE (by linarith : 0 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 +
        (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1)
      have h3 : 0 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * tE := mul_nonneg hg0.le hE0
      nlinarith
  · obtain ⟨hg2, he2⟩ := hk2 (Opt3Spec.memb_true 2)
    have hg2 : 0 < (a 2 (Opt3Spec.memb_true 2)).1 := hg2
    have he2 : 0 ≤ (a 2 (Opt3Spec.memb_true 2)).2 := he2
    have hE2' : (a 2 (Opt3Spec.memb_true 2)).2 ≤ tE := hE2 (Opt3Spec.memb_true 2)
    refine ⟨fun σ => ((a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 +
        (a 2 (Opt3Spec.memb_true 2)).1) * σ,
      fun x => (a 0 (Opt3Spec.memb_true 0)).1 * x + (a 1 (Opt3Spec.memb_true 1)).1 *
        (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2,
      0, slope_lin _ _ (by norm_num) (by linarith), fun x y => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (a 0 (Opt3Spec.memb_true 0)).1 * x + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2 -
          ((a 0 (Opt3Spec.memb_true 0)).1 * y + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 *
          (a 2 (Opt3Spec.memb_true 2)).2) = (a 0 (Opt3Spec.memb_true 0)).1 * (x - y) := by ring
      show |_ - _| ≤ 1 * |x - y|
      rw [this, abs_mul, abs_of_pos hg0]
      nlinarith [abs_nonneg (x - y)]
    · intro x y hxy
      show (a 0 (Opt3Spec.memb_true 0)).1 * x + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2 ≤
        (a 0 (Opt3Spec.memb_true 0)).1 * y + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2
      have := mul_le_mul_of_nonneg_left hxy hg0.le
      linarith
    · intro x σ hok
      obtain ⟨⟨_, _, hx⟩, _, _, hb⟩ := (chanOk_true a x σ).1 hok
      refine ⟨hx, ?_⟩
      simp only [Equiv.refl_apply]
      linarith
    · intro x σ hx hσ hb
      have hb' : (a 0 (Opt3Spec.memb_true 0)).1 * (x - σ) +
          (a 1 (Opt3Spec.memb_true 1)).1 * ((a 1 (Opt3Spec.memb_true 1)).2 - σ) +
          (a 2 (Opt3Spec.memb_true 2)).1 * ((a 2 (Opt3Spec.memb_true 2)).2 - σ) = 0 := by
        have := hb
        simp only [Equiv.refl_apply] at this
        linarith
      simp only [Equiv.refl_apply] at hx
      exact (chanOk_true a x σ).2 ⟨⟨hg0, he0, hx⟩, ⟨hg1, he1⟩, ⟨hg2, he2⟩, hb'⟩
    · intro y hy
      show ((a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 +
        (a 2 (Opt3Spec.memb_true 2)).1) * 0 ≤ _
      nlinarith [mul_nonneg hg0.le hy, mul_nonneg hg1.le he1, mul_nonneg hg2.le he2]
    · intro d hd
      have hd' : th * tE ≤ d := hd
      have hdE : tE ≤ d / th := (le_div_iff₀ hth).2 (by linarith)
      refine ⟨by nlinarith [mul_nonneg hth.le hE0], ?_⟩
      show (a 0 (Opt3Spec.memb_true 0)).1 * 0 + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2 ≤
        ((a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 +
          (a 2 (Opt3Spec.memb_true 2)).1) * (d / th)
      have h1 := mul_le_mul_of_nonneg_left hE1' hg1.le
      have h1' := mul_le_mul_of_nonneg_left hE2' hg2.le
      have h2 := mul_le_mul_of_nonneg_left hdE (by linarith : 0 ≤ (a 0 (Opt3Spec.memb_true 0)).1 +
        (a 1 (Opt3Spec.memb_true 1)).1 + (a 2 (Opt3Spec.memb_true 2)).1)
      have h3 : 0 ≤ (a 0 (Opt3Spec.memb_true 0)).1 * tE := mul_nonneg hg0.le hE0
      nlinarith

/-! ### The connected forcing context and the retained trace -/

/-- The set point read from a thermal present: `hot end + th · interface temperature`. -/
abbrev tu : OPres spec.whole → ℝ := driveOf (Equiv.refl ℝ) (Equiv.refl ℝ) th

/-- The retained trace: organization and **set point**.  Installed data, interface temperature and the
endogenous hot end are forgotten. -/
abbrev tπ' : OPres spec.whole → Bool × ℝ := fun p => (p.G, tu p)

/-- **The controller's law on the supplied set point**: it rises at a rate between `2` and `4` (forbidding
rest).  It reads only the set point. -/
def tJ' : ILaw ℝ (OPres spec.whole) := CorridorLaw tu 2 4

/-- The admissible set points. -/
def tDr : ℝ → Prop := fun d => th * tE ≤ d

theorem tunit : ∀ (a : ℝ) (p : OPres spec.whole), p.Valid →
    (RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (2 : ℝ)).Adm a a (fun _ => p) :=
  fun a p _ => rbound_unit _ _ a p

/-- The connected dynamics of the thermal whole: segments of the organized dynamics with interface-temperature
rate `≤ 2`; the connected admission event keeps the set point. -/
def tCDyn : Dyn ℝ (OPres spec.whole) :=
  connDyn (spec.attachAllowed ini) tu (RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (2 : ℝ))
    tunit

/-- The connected forcing context: connected dynamics in the class `κtE` with the set point in `tDr`, under
the corridor law on the set point. -/
def tCtx' : Dyn ℝ (OPres spec.whole) :=
  tCDyn.within (connClass (Equiv.refl ℝ) (Equiv.refl ℝ) th κtE tDr) tJ'
    (fun a x _ _ => CorridorLaw.unit a x)

/-- **Profile-preserving segment fitting in the connected context.** -/
theorem thSegFit : SegFit tCtx' tπ' :=
  connSegFit tFun (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE) (h := th) (m := 2) (Λ := 1)
    (ρσ := 2) (ρu := 4) (Dr := tDr) tConnFits (by norm_num) th_pos (by norm_num)
    (J := tJ')
    (fun {a c p p'} hag h => CorridorLaw.reads_trace
      (fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)) h)
    (fun {a c p} h s t hs hst ht => by
      simpa using CorridorLaw.abs_drift (by norm_num) h hs hst ht)

/-- **The admission premise**: the entrant has positive conductance and far end `0 ≤ tE`. -/
theorem tent (a' : Asg spec.whole.St (spec.whole.mem false)) (h : κtE ⟨false, a'⟩) :
    κtE ⟨true, spec.extend a' ((1 : ℝ), (0 : ℝ))⟩ := by
  obtain ⟨⟨⟨hg0, hg0', he0⟩, ⟨hg1, he1, hsum⟩, _⟩, hE1, _⟩ := h
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩, ?_, fun _ => ?_⟩
  · simpa [Opt3Spec.extend] using hg0
  · simpa [Opt3Spec.extend] using hg0'
  · simpa [Opt3Spec.extend] using he0
  · simpa [Opt3Spec.extend] using hg1
  · simpa [Opt3Spec.extend] using he1
  · simpa [Opt3Spec.extend] using hsum
  · simp [Opt3Spec.extend]
  · simp [Opt3Spec.extend]
  · simpa [Opt3Spec.extend] using hE1
  · simp [Opt3Spec.extend, tE]

theorem ini_entrant : ini ((1 : ℝ), (0 : ℝ)) := by simp [ini]

/-- **Event fitting in the connected context.** -/
theorem thEvFit : EvFit tCtx' tπ' :=
  connEvFit spec tFun tConnFits (by norm_num) th_pos ini ((1 : ℝ), (0 : ℝ)) ini_entrant tent

/-! ### The composed run, with constructed base witnesses -/

theorem thJ_sq {a c : ℝ} (ha : 1 ≤ a) (hc : c ≤ 2) {p : ℝ → OPres spec.whole}
    (hp : ∀ t, a ≤ t → t ≤ c → tu (p t) = 4 + t ^ 2) : tJ'.Adm a c p := by
  intro s t hs hst ht
  rw [hp s hs (le_trans hst ht), hp t (le_trans hs hst) ht]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hst) (by linarith : (0 : ℝ) ≤ t + s - 2),
    mul_nonneg (sub_nonneg.2 hst) (by linarith : (0 : ℝ) ≤ 4 - (t + s))]

/-- **A constructed segment with its bearer**: for a bearer of the class and the set-point profile `4 + t²` on
`[a, c] ⊆ [1, 2]` the connected context has a segment of that bearer (constant on the segment) with that
set point.  It is the common `Driven.exists_seg` for the feedback realizer (`exists_conn_seg`). -/
theorem th_seg_exists_bearer (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) (hκ : κtE b) {a c : ℝ}
    (ha : 1 ≤ a) (hc : c ≤ 2) :
    ∃ p : ℝ → OPres spec.whole, tCtx'.L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → (p t).bearer = b ∧ tu (p t) = 4 + t ^ 2 := by
  obtain ⟨p, hp, hpb⟩ := tFun.exists_conn_seg (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE)
    (h := th) (m := 2) (Λ := 1) (ρσ := 2) (ρu := 4) (Dr := tDr) tConnFits (by norm_num)
    th_pos (by norm_num) (al := spec.attachAllowed ini) tunit b hκ (a := a) (c := c)
    (fun t => 4 + t ^ 2)
    (fun t h1 h2 => by
      show th * tE ≤ 4 + t ^ 2
      simp only [th, tE]; nlinarith)
    (fun s t hs hst ht => by
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith)
  have hdr : ∀ t, a ≤ t → t ≤ c → tu (p t) = 4 + t ^ 2 := fun t h1 h2 => (hpb t h1 h2).2
  refine ⟨p, ⟨hp, fun t h1 h2 => ⟨?_, ?_⟩, thJ_sq ha hc hdr⟩, fun t h1 h2 => ⟨(hpb t h1 h2).1, hdr t h1 h2⟩⟩
  · rw [(hpb t h1 h2).1]; exact hκ
  · show th * tE ≤ tu (p t)
    rw [hdr t h1 h2]
    simp only [th, tE]; nlinarith

/-- **A constructed segment**: for a bearer of the class and the set-point profile `4 + t²` on `[a, c] ⊆ [1, 2]`
the connected context has a segment of that bearer whose retained trace is *(organization, set point)*. -/
theorem th_seg_exists (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) (hκ : κtE b) {a c : ℝ}
    (ha : 1 ≤ a) (hc : c ≤ 2) :
    ∃ p : ℝ → OPres spec.whole, tCtx'.L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → tπ' (p t) = (b.1, 4 + t ^ 2) := by
  obtain ⟨p, hp, hpb⟩ := th_seg_exists_bearer b hκ (a := a) (c := c) ha hc
  exact ⟨p, hp, fun t h1 h2 => Prod.ext (congrArg Sigma.fst (hpb t h1 h2).1) (hpb t h1 h2).2⟩

/-- The retained pieces: set point `4 + t²` on `[1,3/2]` with path 2 absent; admission at `t = 3/2`; set point
`4 + t²` on `[3/2,2]` with path 2 present. -/
def thpieces : List (KPiece ℝ (Bool × ℝ)) :=
  [KPiece.seg 1 (3 / 2) (fun t => (false, 4 + t ^ 2)),
    KPiece.evt (3 / 2) (false, 4 + (3 / 2) ^ 2) (true, 4 + (3 / 2) ^ 2),
    KPiece.seg (3 / 2) 2 (fun t => (true, 4 + t ^ 2))]

theorem κtE_dat1 (G : Bool) : κtE ⟨G, fun b _ => dat1 b⟩ := by
  refine ⟨κt_dat1 G, ?_, fun _ => ?_⟩ <;> simp [dat1, tE]

/-- **The supplied pieces are realized by the connected context.**  Every base witness is constructed. -/
theorem thKRun : KRun tCtx' tπ' thpieces (false, 5) (true, 8) := by
  obtain ⟨p1, hp1, hp1π⟩ := th_seg_exists ⟨false, fun b _ => dat1 b⟩ (κtE_dat1 false) (a := 1)
    (c := 3 / 2) (le_refl 1) (by norm_num)
  obtain ⟨p3, hp3, hp3π⟩ := th_seg_exists ⟨true, fun b _ => dat1 b⟩ (κtE_dat1 true) (a := 3 / 2)
    (c := 2) (by norm_num) (le_refl 2)
  have hv2 : (p1 (3 / 2)).Valid := (tCtx'.formed hp1 (3 / 2) (by norm_num) (le_refl _)).1
  have hcl2 := (tCtx'.formed hp1 (3 / 2) (by norm_num) (le_refl _)).2
  have hG2 : (p1 (3 / 2)).G = false := congrArg Prod.fst (hp1π (3 / 2) (by norm_num) (le_refl _))
  obtain ⟨y, hev, hcly, hyG, hdy, -⟩ := exists_conn_attach' spec tFun tConnFits (by norm_num)
    th_pos ini ((1 : ℝ), (0 : ℝ)) ini_entrant tent hv2 hG2 hcl2
  have hd2 : tu (p1 (3 / 2)) = 4 + (3 / 2) ^ 2 := congrArg Prod.snd (hp1π (3 / 2) (by norm_num) (le_refl _))
  refine ⟨by norm_num, ⟨p1, hp1, fun t h1 h2 => hp1π t h1 h2⟩, by norm_num, ?_⟩
  refine ⟨rfl, ⟨p1 (3 / 2), y, ⟨hev, hcl2, hcly⟩, hp1π (3 / 2) (by norm_num) (le_refl _), ?_⟩, ?_⟩
  · exact Prod.ext hyG (hdy.trans hd2)
  refine ⟨by norm_num, ⟨p3, hp3, fun t h1 h2 => hp3π t h1 h2⟩, rfl, ?_⟩
  refine ⟨by norm_num, p3 2, ⟨(tCtx'.formed hp3 2 (by norm_num) (le_refl 2)), ?_⟩⟩
  exact hp3π 2 (by norm_num) (le_refl 2)

/-- **Composition through a changing external trace, realized from member data and the connection.**  From
EVERY formed present of the class in organization `false` at set point `5`, the retained run *set point `4 + t²` on
`[1, 3/2]` ; admission ; `4 + t²` on `[3/2, 2]`* is realized with the supplied set-point profile on each segment
and the supplied two-sided readouts at the event, reaching organization `true` at set point `8`. -/
theorem thermal_conn_realization (x' : OPres spec.whole) (hv : x'.Valid)
    (hκ : κtE x'.bearer) (hG : x'.G = false) (hu : tu x' = 5) :
    ∃ y' : OPres spec.whole, Realizes tCtx' tπ' thpieces x' y' ∧ tπ' y' = (true, 8) :=
  krun_lift thSegFit thEvFit thpieces (false, 5) (true, 8) x' thKRun
    ⟨hv, hκ, show tDr (tu x') by rw [hu]; simp only [tDr, th, tE]; norm_num⟩ (by simp [hG, hu])

/-- **The realization is an actual `Run` of the connected context.** -/
theorem thermal_conn_run (x' : OPres spec.whole) (hv : x'.Valid) (hκ : κtE x'.bearer)
    (hG : x'.G = false) (hu : tu x' = 5) :
    ∃ y' : OPres spec.whole, Run tCtx' 1 2 x' y' ∧ tπ' y' = (true, 8) := by
  obtain ⟨y', hR, hy'⟩ := thermal_conn_realization x' hv hκ hG hu
  exact ⟨y', realizes_run thpieces 1 2 x' y' ⟨rfl, rfl, rfl, rfl⟩ hR, hy'⟩

/-- **Maps to the inner and external accounts.** -/
theorem thermal_conn_external {a c : ℝ} {x y : OPres spec.whole} (r : Run tCtx' a c x y) :
    Run (extDyn 2 4 tDr) a c (tu x) (tu y) :=
  conn_run_external (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (h := th) (lo := 2) (hi := 4)
    (κ := κtE) (Dr := tDr) (al := spec.attachAllowed ini)
    (Lreg := RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (2 : ℝ)) (hunit := tunit) r

theorem thermal_conn_member_histories {a c : ℝ} {p : ℝ → OPres spec.whole} (hp : tCtx'.L.Adm a c p) :
    Agree a c p (tFun.fnSeg (p a).G (p a).a (fun t => (p t).chan)) :=
  tFun.agree_fnSeg (al := spec.attachAllowed ini)
    (Lreg := RBoundLaw (fun p : OPres spec.whole => (Equiv.refl ℝ) p.σ) (2 : ℝ)) (hunit := tunit) hp.1

/-! ### The explicit connected history from the standard data -/

/-- The explicit presents: interface temperature `t/3` (path 2 absent) and `t/4` (present); the endogenous hot
end is `t − th · σ`. -/
def tpres1 (t : ℝ) : OPres spec.whole :=
  tFun.assemble false (fun b _ => dat1 b) ⟨t - th * (t / 3), t / 3⟩

def tpres2 (t : ℝ) : OPres spec.whole :=
  tFun.assemble true (fun b _ => dat1 b) ⟨t - th * (t / 4), t / 4⟩

theorem tpres1_valid {t : ℝ} (ht : 5 ≤ t) : (tpres1 t).Valid := by
  unfold tpres1
  rw [tFun.valid_assemble_iff, chanOk_false]
  simp only [dat1, th]
  refine ⟨⟨by norm_num, by norm_num, by linarith⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  ring

theorem tpres2_valid {t : ℝ} (ht : 5 ≤ t) : (tpres2 t).Valid := by
  unfold tpres2
  rw [tFun.valid_assemble_iff, chanOk_true]
  simp only [dat1, th]
  refine ⟨⟨by norm_num, by norm_num, by linarith⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  ring

theorem tpres1_drive (t : ℝ) : tu (tpres1 t) = t := by
  simp only [tu, driveOf, tpres1, Functional.assemble, Equiv.refl_apply]
  ring

theorem tpres2_drive (t : ℝ) : tu (tpres2 t) = t := by
  simp only [tu, driveOf, tpres2, Functional.assemble, Equiv.refl_apply]
  ring

/-- **Any segment of the connected context from the standard bearer with set point `4 + t²` is the explicit
family.** -/
theorem thermal_conn_first_segment {a c : ℝ} (ha : 1 ≤ a) {p : ℝ → OPres spec.whole}
    (hp : tCtx'.L.Adm a c p) (hb : (p a).bearer = ⟨false, fun b _ => dat1 b⟩)
    (hd : ∀ t, a ≤ t → t ≤ c → tu (p t) = 4 + t ^ 2) :
    ∀ t, a ≤ t → t ≤ c → p t = tpres1 (4 + t ^ 2) := by
  intro t h1 h2
  have hbt : (p t).bearer = ⟨false, fun b _ => dat1 b⟩ := (hp.1.2.1 t h1 h2).trans hb
  have h5 : 5 ≤ 4 + t ^ 2 := by nlinarith
  refine tFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE) (h := th) (m := 2)
    (Λ := 1) (Dr := tDr) tConnFits (by norm_num) th_pos (hp.1.1 t h1 h2) (tpres1_valid h5)
    (by rw [hbt]; rfl) (by rw [hbt]; exact κtE_dat1 false) ?_
  exact (hd t h1 h2).trans (tpres1_drive _).symm

/-- **The connected admission event, concretely**: at `t = 3/2` (set point `25/4`) the interface temperature
drops `25/12 → 25/16`, the endogenous hot end jumps up `25/6 → 75/16`, and the set point stays `25/4`. -/
theorem thermal_conn_event :
    CEvent (spec.attachAllowed ini) tu (tpres1 (25 / 4)) (tpres2 (25 / 4)) ∧
      (tpres1 (25 / 4)).σ = 25 / 12 ∧ (tpres2 (25 / 4)).σ = 25 / 16 ∧
      (tpres1 (25 / 4)).x = 25 / 6 ∧ (tpres2 (25 / 4)).x = 75 / 16 ∧
      tu (tpres1 (25 / 4)) = 25 / 4 ∧ tu (tpres2 (25 / 4)) = 25 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, tpres1_drive _, tpres2_drive _⟩
  · unfold tpres1 tpres2
    refine (Opt3Spec.attach_cevent_iff' spec ini tu _ _ _ _ _ _ _ _).2 ?_
    refine ⟨tpres1_valid (by norm_num), tpres2_valid (by norm_num), ?_, ?_, ?_, ?_⟩
    · exact (tpres2_drive _).trans (tpres1_drive _).symm
    · simp [Functional.assemble]
    · simp [Functional.assemble]
    · simp [Functional.assemble, ini, dat1]
  · simp only [tpres1, Functional.assemble]; norm_num
  · simp only [tpres2, Functional.assemble]; norm_num
  · simp only [tpres1, Functional.assemble, th]; norm_num
  · simp only [tpres2, Functional.assemble, th]; norm_num

/-- **The shared response changes with positive duration**: along the standard first segment the interface
temperature is `5/3` at set point `5` and `25/12` at set point `25/4`. -/
theorem thermal_conn_response_changes :
    (tpres1 5).σ = 5 / 3 ∧ (tpres1 (25 / 4)).σ = 25 / 12 := by
  constructor
  · simp only [tpres1, Functional.assemble]
  · simp only [tpres1, Functional.assemble]; norm_num

/-! ### The same-witness admission run -/

/-- **Same-witness admission run, from every class start.**  From EVERY formed present of the class in
organization `false` at set point `5` there is a realization `w` of *set point `4 + t²` on `[1,3/2]` ;
admission ; `4 + t²` on `[3/2,2]`* with its segments, intermediate presents and event exposed; the actual run is
`w.run`.  No claim is made here that the shared response changes
(`thermal_conn_standard_admission_run` does it for the standard data). -/
theorem thermal_conn_admission_run (x' : OPres spec.whole) (hv : x'.Valid)
    (hκ : κtE x'.bearer) (hG : x'.G = false) (hu : tu x' = 5) :
    ∃ (y' : OPres spec.whole) (w : SegEvtSeg tCtx' 1 (3 / 2) 2 x' y'),
      (∀ t, 1 ≤ t → t ≤ 3 / 2 → (w.p t).G = false ∧ tu (w.p t) = 4 + t ^ 2) ∧
      (w.p (3 / 2)).G = false ∧ tu (w.p (3 / 2)) = 4 + (3 / 2) ^ 2 ∧
      w.z.G = true ∧ tu w.z = 4 + (3 / 2) ^ 2 ∧
      (∀ t, 3 / 2 ≤ t → t ≤ 2 → (w.q t).G = true ∧ tu (w.q t) = 4 + t ^ 2) ∧ tπ' y' = (true, 8) := by
  obtain ⟨y', hR, hy'⟩ := thermal_conn_realization x' hv hκ hG hu
  have hR' : Realizes tCtx' tπ' [KPiece.seg 1 (3 / 2) (fun t => ((false : Bool), 4 + t ^ 2)),
      KPiece.evt (3 / 2) ((false : Bool), 4 + (3 / 2 : ℝ) ^ 2) ((true : Bool), 4 + (3 / 2 : ℝ) ^ 2),
      KPiece.seg (3 / 2) 2 (fun t => ((true : Bool), 4 + t ^ 2))] x' y' := hR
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

theorem thermal_extend_dat1 :
    spec.extend (fun b _ => dat1 b) ((1 : ℝ), (0 : ℝ)) = fun b _ => dat1 b := by
  funext b hb
  unfold Opt3Spec.extend
  split_ifs <;> rfl

/-- **Same-witness admission run with the changing response, standard data.**  From any formed present of the
standard bearer at set point `5` there is a realization `w` of the same pieces whose first segment is the explicit
family `tpres1 (4 + t²)`, whose intermediate present is the explicit admitted present `tpres2 (25/4)` and whose
second segment is `tpres2 (4 + t²)`; the segments are built by the common `Driven.exists_seg` and the admission event by the earlier `exists_conn_attach'` (not factored through `Driven`), the pieces then identified with the explicit families by `conn_unique`.  On THIS realization the
interface temperature is `5/3` at set point `5`, `25/12` at the event's set point `25/4`, and drops to `25/16`
across the event while the endogenous hot end jumps `25/6 → 75/16` and the set point stays `25/4`.  It is not a
strict-change theorem for other class starts. -/
theorem thermal_conn_standard_admission_run (x' : OPres spec.whole) (hv : x'.Valid)
    (hb : x'.bearer = ⟨false, fun b _ => dat1 b⟩) (hu : tu x' = 5) :
    ∃ (y' : OPres spec.whole) (w : SegEvtSeg tCtx' 1 (3 / 2) 2 x' y'),
      (∀ t, 1 ≤ t → t ≤ 3 / 2 → w.p t = tpres1 (4 + t ^ 2)) ∧
      (w.p 1).σ = 5 / 3 ∧ (w.p (3 / 2)).σ = 25 / 12 ∧ (w.p (3 / 2)).x = 25 / 6 ∧
      tu (w.p (3 / 2)) = 25 / 4 ∧ w.z = tpres2 (25 / 4) ∧ w.z.σ = 25 / 16 ∧ w.z.x = 75 / 16 ∧
      tu w.z = 25 / 4 ∧
      (∀ t, 3 / 2 ≤ t → t ≤ 2 → w.q t = tpres2 (4 + t ^ 2)) ∧ tπ' y' = (true, 8) := by
  have hκ : κtE x'.bearer := by rw [hb]; exact κtE_dat1 false
  have h32 : (4 : ℝ) + (3 / 2) ^ 2 = 25 / 4 := by norm_num
  have h1' : (4 : ℝ) + 1 ^ 2 = 5 := by norm_num
  obtain ⟨p, hp, hpb⟩ := th_seg_exists_bearer x'.bearer hκ (a := 1) (c := 3 / 2) (le_refl 1) (by norm_num)
  have hp0 : p 1 = x' := by
    refine tFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE) (h := th) (m := 2)
      (Λ := 1) (Dr := tDr) tConnFits (by norm_num) th_pos (hp.1.1 1 (le_refl 1) (by norm_num))
      hv (hpb 1 (le_refl 1) (by norm_num)).1
      (by rw [(hpb 1 (le_refl 1) (by norm_num)).1]; exact hκ) ?_
    exact ((hpb 1 (le_refl 1) (by norm_num)).2).trans (by rw [h1']; exact hu.symm)
  have hp_eq : ∀ t, 1 ≤ t → t ≤ 3 / 2 → p t = tpres1 (4 + t ^ 2) := by
    refine thermal_conn_first_segment (a := 1) (c := 3 / 2) (le_refl 1) hp ?_
      (fun t h1 h2 => (hpb t h1 h2).2)
    rw [(hpb 1 (le_refl 1) (by norm_num)).1, hb]
  have hv2 : (p (3 / 2)).Valid := (tCtx'.formed hp (3 / 2) (by norm_num) (le_refl _)).1
  have hcl2 := (tCtx'.formed hp (3 / 2) (by norm_num) (le_refl _)).2
  have hb2 : (p (3 / 2)).bearer = ⟨false, fun b _ => dat1 b⟩ :=
    (hpb (3 / 2) (by norm_num) (le_refl _)).1.trans hb
  have hG2 : (p (3 / 2)).G = false := congrArg Sigma.fst hb2
  obtain ⟨z, hev, hclz, hzG, hdz, hzb⟩ := exists_conn_attach' spec tFun tConnFits (by norm_num)
    th_pos ini ((1 : ℝ), (0 : ℝ)) ini_entrant tent hv2 hG2 hcl2
  have hzbear : z.bearer = ⟨true, fun b _ => dat1 b⟩ := by
    rw [hzb (fun b _ => dat1 b) hb2, thermal_extend_dat1]
  have hdp2 : tu (p (3 / 2)) = 25 / 4 := by
    rw [(hpb (3 / 2) (by norm_num) (le_refl _)).2, h32]
  have hz2 : tu z = 25 / 4 := hdz.trans hdp2
  have hzv : z.Valid := hev.2.1
  obtain ⟨q, hq, hqb⟩ := th_seg_exists_bearer ⟨true, fun b _ => dat1 b⟩ (κtE_dat1 true) (a := 3 / 2)
    (c := 2) (by norm_num) (le_refl 2)
  have hq2 : q (3 / 2) = z := by
    refine tFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE) (h := th) (m := 2)
      (Λ := 1) (Dr := tDr) tConnFits (by norm_num) th_pos (hq.1.1 (3 / 2) (le_refl _) (by norm_num))
      hzv ((hqb (3 / 2) (le_refl _) (by norm_num)).1.trans hzbear.symm)
      (by rw [(hqb (3 / 2) (le_refl _) (by norm_num)).1]; exact κtE_dat1 true) ?_
    exact ((hqb (3 / 2) (le_refl _) (by norm_num)).2).trans (by rw [h32]; exact hz2.symm)
  have hq_eq : ∀ t, 3 / 2 ≤ t → t ≤ 2 → q t = tpres2 (4 + t ^ 2) := by
    intro t h1 h2
    have h5 : 5 ≤ 4 + t ^ 2 := by nlinarith
    refine tFun.conn_unique (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κtE) (h := th) (m := 2)
      (Λ := 1) (Dr := tDr) tConnFits (by norm_num) th_pos (hq.1.1 t h1 h2)
      (tpres2_valid h5) ?_ (by rw [(hqb t h1 h2).1]; exact κtE_dat1 true) ?_
    · rw [(hqb t h1 h2).1]; rfl
    · exact ((hqb t h1 h2).2).trans (tpres2_drive _).symm
  have hz_eq : z = tpres2 (25 / 4) := by
    rw [← hq2, hq_eq (3 / 2) (le_refl _) (by norm_num), h32]
  obtain ⟨hev', e1, e2, e3, e4, -, -⟩ := thermal_conn_event
  obtain ⟨c0, c1⟩ := thermal_conn_response_changes
  have hp1 : p 1 = tpres1 5 := by rw [hp_eq 1 (le_refl 1) (by norm_num), h1']
  have hp32 : p (3 / 2) = tpres1 (25 / 4) := by rw [hp_eq (3 / 2) (by norm_num) (le_refl _), h32]
  refine ⟨q 2, ⟨p, q, z, by norm_num, by norm_num, hp, hp0, ⟨hev, hcl2, hclz⟩, hq, hq2, rfl⟩, hp_eq, ?_, ?_, ?_,
    hdp2, hz_eq, ?_, ?_, hz2, hq_eq, ?_⟩
  all_goals try dsimp only
  · rw [hp1]; exact c0
  · rw [hp32]; exact c1
  · rw [hp32]; exact e3
  · rw [hz_eq]; exact e2
  · rw [hz_eq]; exact e4
  · exact Prod.ext (congrArg Sigma.fst (hqb 2 (by norm_num) (le_refl 2)).1)
      ((hqb 2 (by norm_num) (le_refl 2)).2.trans (by norm_num))

/-! ### Cascade's formed-relative interface for the feedback context -/

/-- **The feedback thermal context, at Cascade's formed-relative interface.**  The fitting (the common `Driven`
principle for the feedback realizer) gives Cascade's `StepsLiftAtTargets` for the keyed timed trace
`(time, (organization, set point))` and the run relation of the connected context: the formed-relative `StepsLiftAtTargets` condition at the run-step targets: a formed start with the right retained
value continues a boundary-level run step to a run whose end has the same key (organization and set point) at the end.  This is
the endpoint-key statement; profile-preserving reconstruction (supplied segment profiles and two-sided event readouts) is the separate `krun_lift`.  Formed-relative, not
unrestricted `StepsLift`; the unkeyed output is not the criterion. -/
theorem thermal_conn_backAtTargets :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary tπ') (RunRel tCtx') :=
  driven_backAtTargets thSegFit thEvFit

end

end ASIInterp.ThermalFeedback
