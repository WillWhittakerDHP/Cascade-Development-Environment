import ASIMath.ChannelFit
import ASIMath.ChannelSeg
import ASIMath.Corridor
import ASIMath.OptionalAssembly
import ASIMath.OptionalRealization
import ASIInterp.ThermalR

/-!
# ASIInterp.ThermalTrace — thermal member data assembled into profile-preserving composition

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Real numbers (Mathlib, pinned `v4.35.0`).  Uses the interpreted laws of
`ASIInterp.ThermalR` (`spec`, `seg1`, `seg2`, `thDyn`, `ini`) without change.

## Interpretation (supplied premises as in `ThermalR`; no actual-house warrant)

A hot end (exogenous reference `x`) is joined by path 0 to an interface whose temperature `σ` is the shared
assignment; path 1 joins the interface to a far end at `e1`; path 2 is a parallel path to a far end `e2`,
admitted by an event.  Each path conducts by its own law at the same `σ`; the heat flows into the interface sum
to zero.  Quasi-static: no interface heat capacity, no transient, instantaneous admission.  The laws, the
class below and the forcing context below are supplied, not derived.

## What is added

* `tFun`: the thermal whole is **functional** (`ASIMath.Functional`): each flow is determined by the path's
  own datum and the shared interface temperature.
* `tFits`: for every bearer in the class `κt` (conductance of path 0 in `(0,1]`, `g0 + g1 ≥ 2`, nonnegative
  far ends, positive conductance of path 2 when present) the channel condition is the pooled equation
  `(Σ g) σ = g0 x + g1 e1 (+ g2 e2)` with pooled slope `≥ 2` (`SlopeAgg`) and target `1`-Lipschitz in `x`.
* `tCtx`: `thDyn` in the **hot-end forcing context** `tJ` (`2 (t−s) ≤ x t − x s ≤ 4 (t−s)`, reading only
  the retained hot-end trace, forbidding rest) and the class `κt`.
* `tSegFit`, `tEvFit`: **specified-trace fitting** for the interface trace `tπ = (organization, hot end)`
  (installed data and `σ` forgotten); the transferred segment is assembled from the starting present's own data.
* `thermal_trace_realization`: the retained run *hot end `4+t²` on `[1,3/2]`, path 2 absent ; admission at
  `t = 3/2` ; hot end `4+t²` on `[3/2,2]`, path 2 present* is realized from EVERY formed start of the class
  in organization `false` at hot end `5`, keeping the profile on each segment and the event readouts.
* `thermal_data_changes_settlement`: other data give another interface temperature along a realization of
  the same retained profile (`25/16` against `25/8` of `seg1` at `t = 3/2`).
* `thermal_member_histories`: every segment agrees with the assembly of its own bearer and channel history,
  and its flows are `treaction` of the datum, hot end and `σ`.
* `thermal_rest_forbidden`: rest is not admitted in the context.
* `thermal_trace_run`, `thermal_contSufficient`, `thermal_bRun_iff_tmach`, `thermal_segment_unique`,
  `thermal_realization_is_seg1`: the realization is an actual `Run` of `tCtx`, `tπ` is continuation-sufficient for
  the context (sufficiency only), boundary runs through `tπ` are the runs of the trace machine, and the realization
  from the interpreted start is `seg1` on the first segment `[1,3/2]` (not claimed for the whole composed run).  The class `κt` couples paths 0 and 1 (`g0 + g1 ≥ 2`) and the entering path
  always has datum `(1,0)`; the inequality `Λ ρx ≤ m ρσ` is tight (`1·4 ≤ 2·2`).  No interval-readout discriminator is
  supplied for the thermal use (the bearing use has one).

Scope.  The class `κt` and the context `tJ` are supplied; `σ`-reading contexts are NOT covered by the
retained trace.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalTrace

open ASIMath ASIMath.Move ASIInterp.ThermalR

noncomputable section

/-- Flow into the interface of path `b` with datum `d = (conductance, far end)`. -/
def treaction (b : Fin 3) (d : ℝ × ℝ) (x σ : ℝ) : ℝ :=
  if b = 0 then d.1 * (x - σ) else d.1 * (d.2 - σ)

/-- **The thermal whole is functional.** -/
def tFun : Functional spec.whole where
  resp := fun b d x σ => treaction b d x σ
  dom := fun b d x _ => 0 < d.1 ∧ 0 ≤ d.2 ∧ (b = 0 → 0 ≤ x)
  law_iff := by
    intro b d x σ v
    show (0 < d.1 ∧ 0 ≤ d.2 ∧ (if b = 0 then 0 ≤ x ∧ v = d.1 * (x - σ) else v = d.1 * (d.2 - σ))) ↔
      (0 < d.1 ∧ 0 ≤ d.2 ∧ (b = 0 → 0 ≤ x)) ∧ v = treaction b d x σ
    by_cases hb : b = 0
    · simp [treaction, hb, and_assoc]
    · simp [treaction, hb, and_assoc]

/-- The class of bearers. -/
def κt (b : Σ G : Bool, Asg spec.whole.St (spec.whole.mem G)) : Prop :=
  (0 < (b.2 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧ (b.2 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ≤ 1 ∧
      0 ≤ (b.2 0 (Or.inl Opt3Spec.fin3_ne_02)).2) ∧
    (0 < (b.2 1 (Or.inl Opt3Spec.fin3_ne_12)).1 ∧ 0 ≤ (b.2 1 (Or.inl Opt3Spec.fin3_ne_12)).2 ∧
      2 ≤ (b.2 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (b.2 1 (Or.inl Opt3Spec.fin3_ne_12)).1) ∧
    ∀ h : spec.whole.mem b.1 2, 0 < (b.2 2 h).1 ∧ 0 ≤ (b.2 2 h).2

theorem slope_lin (c m : ℝ) (hm : 0 < m) (hc : m ≤ c) : SlopeAgg (fun σ => c * σ) m :=
  ⟨hm, continuous_const.mul continuous_id, fun s t h => by
    show m * (t - s) ≤ c * t - c * s
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h)]⟩

/-- Reduction of channel-level formation, organization `false`. -/
theorem chanOk_false (a : Asg spec.whole.St (spec.whole.mem false)) (x σ : ℝ) :
    tFun.ChanOk false a ⟨x, σ⟩ ↔
      (0 < (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧ 0 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).2 ∧ 0 ≤ x) ∧
      (0 < (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 ∧ 0 ≤ (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2) ∧
      (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * (x - σ) +
        (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * ((a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 - σ) = 0 := by
  constructor
  · rintro ⟨hd, hb⟩
    have h0 := hd 0 (Or.inl Opt3Spec.fin3_ne_02)
    have h1 := hd 1 (Or.inl Opt3Spec.fin3_ne_12)
    exact ⟨⟨h0.1, h0.2.1, h0.2.2 rfl⟩, ⟨h1.1, h1.2.1⟩, hb⟩
  · rintro ⟨h0, h1, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact Opt3Spec.fin3_cases (fun b => ∀ h : spec.whole.mem false b, tFun.dom b (a b h) x σ)
      (fun _ => ⟨h0.1, h0.2.1, fun _ => h0.2.2⟩)
      (fun _ => ⟨h1.1, h1.2, fun h => absurd h (by decide)⟩)
      (fun h => (((Opt3Spec.memb_false_iff 2).1 h) rfl).elim) b hb'

/-- Reduction of channel-level formation, organization `true`. -/
theorem chanOk_true (a : Asg spec.whole.St (spec.whole.mem true)) (x σ : ℝ) :
    tFun.ChanOk true a ⟨x, σ⟩ ↔
      (0 < (a 0 (Opt3Spec.memb_true 0)).1 ∧ 0 ≤ (a 0 (Opt3Spec.memb_true 0)).2 ∧ 0 ≤ x) ∧
      (0 < (a 1 (Opt3Spec.memb_true 1)).1 ∧ 0 ≤ (a 1 (Opt3Spec.memb_true 1)).2) ∧
      (0 < (a 2 (Opt3Spec.memb_true 2)).1 ∧ 0 ≤ (a 2 (Opt3Spec.memb_true 2)).2) ∧
      (a 0 (Opt3Spec.memb_true 0)).1 * (x - σ) +
        (a 1 (Opt3Spec.memb_true 1)).1 * ((a 1 (Opt3Spec.memb_true 1)).2 - σ) +
        (a 2 (Opt3Spec.memb_true 2)).1 * ((a 2 (Opt3Spec.memb_true 2)).2 - σ) = 0 := by
  constructor
  · rintro ⟨hd, hb⟩
    have h0 := hd 0 (Opt3Spec.memb_true 0)
    have h1 := hd 1 (Opt3Spec.memb_true 1)
    have h2 := hd 2 (Opt3Spec.memb_true 2)
    exact ⟨⟨h0.1, h0.2.1, h0.2.2 rfl⟩, ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, hb⟩
  · rintro ⟨h0, h1, h2, hb⟩
    refine ⟨?_, hb⟩
    intro b hb'
    exact Opt3Spec.fin3_cases (fun b => ∀ h : spec.whole.mem true b, tFun.dom b (a b h) x σ)
      (fun _ => ⟨h0.1, h0.2.1, fun _ => h0.2.2⟩)
      (fun _ => ⟨h1.1, h1.2, fun h => absurd h (by decide)⟩)
      (fun _ => ⟨h2.1, h2.2, fun h => absurd h (by decide)⟩) b hb'

/-- **The thermal whole has the pooled compatibility structure on the class `κt`.** -/
theorem tFits : tFun.Fits (Equiv.refl ℝ) (Equiv.refl ℝ) κt 2 1 := by
  rintro ⟨G, a⟩ hκ
  obtain ⟨⟨hg0, hg0',he0⟩, ⟨hg1, he1, hsum⟩, hk2⟩ := hκ
  have hg0' : (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ≤ 1 := hg0'
  have hg0 : 0 < (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 := hg0
  have he0 : 0 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).2 := he0
  have hg1 : 0 < (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 := hg1
  have he1 : 0 ≤ (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 := he1
  have hsum : 2 ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 := hsum
  cases G
  · refine ⟨fun σ => ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1) * σ,
      fun x => (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x +
        (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2, 0,
      slope_lin _ _ (by norm_num) hsum, fun x y => ?_, ?_, ?_, ?_⟩
    · have : (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 *
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 -
          ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * y + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 *
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2) = (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * (x - y) := by ring
      show |_ - _| ≤ 1 * |x - y|
      rw [this, abs_mul, abs_of_pos hg0]
      nlinarith [abs_nonneg (x - y)]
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
  · obtain ⟨hg2, he2⟩ := hk2 (Opt3Spec.memb_true 2)
    have hg2 : 0 < (a 2 (Opt3Spec.memb_true 2)).1 := hg2
    have he2 : 0 ≤ (a 2 (Opt3Spec.memb_true 2)).2 := he2
    refine ⟨fun σ => ((a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 +
        (a 2 (Opt3Spec.memb_true 2)).1) * σ,
      fun x => (a 0 (Opt3Spec.memb_true 0)).1 * x + (a 1 (Opt3Spec.memb_true 1)).1 *
        (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2,
      0, slope_lin _ _ (by norm_num) (by linarith), fun x y => ?_, ?_, ?_, ?_⟩
    · have : (a 0 (Opt3Spec.memb_true 0)).1 * x + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2 -
          ((a 0 (Opt3Spec.memb_true 0)).1 * y + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 *
          (a 2 (Opt3Spec.memb_true 2)).2) = (a 0 (Opt3Spec.memb_true 0)).1 * (x - y) := by ring
      show |_ - _| ≤ 1 * |x - y|
      rw [this, abs_mul, abs_of_pos hg0]
      nlinarith [abs_nonneg (x - y)]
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

/-! ### The forcing context and the interface trace -/

/-- The retained interface trace: organization and hot end. -/
abbrev tπ : OPres spec.whole → Bool × ℝ := fun p => (p.G, p.x)

/-- **The hot-end forcing context**: the hot end rises at a rate between `2` and `4`; it reads only the
retained trace and forbids rest. -/
def tJ : ILaw ℝ (OPres spec.whole) := CorridorLaw (fun p : OPres spec.whole => p.x) 2 4

/-- The thermal dynamics in the forcing context and the class `κt`. -/
def tCtx : Dyn ℝ (OPres spec.whole) :=
  thDyn.within (fun p => κt p.bearer) tJ (fun a x _ _ => CorridorLaw.unit a x)

/-- **Profile-preserving segment fitting for the thermal whole.** -/
theorem tSegFit : SegFit tCtx tπ :=
  tFun.segFit_pooled (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κt) (m := 2) (Λ := 1)
    (ρσ := 2) (ρx := 4) tFits (by norm_num) (by norm_num)
    (J := tJ)
    (fun {a c p p'} hag h => CorridorLaw.reads_trace
      (fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)) h)
    (fun {a c p} h s t hs hst ht => by
      simpa using CorridorLaw.abs_drift (by norm_num) h hs hst ht)

/-- **The admission premise**: attaching a path of positive conductance and zero offset to a bearer of the
class `κt` keeps it in the class. -/
theorem tRefEnt (a' : Asg spec.whole.St (spec.whole.mem false)) (h : κt ⟨false, a'⟩) :
    κt ⟨true, spec.extend a' ((1 : ℝ), (0 : ℝ))⟩ := by
  obtain ⟨⟨hg0, hg0', he0⟩, ⟨hg1, he1, hsum⟩, _⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · simpa [Opt3Spec.extend] using hg0
  · simpa [Opt3Spec.extend] using hg0'
  · simpa [Opt3Spec.extend] using he0
  · simpa [Opt3Spec.extend] using hg1
  · simpa [Opt3Spec.extend] using he1
  · simpa [Opt3Spec.extend] using hsum
  · simp [Opt3Spec.extend]
  · simp [Opt3Spec.extend]

/-- **Event fitting for the thermal whole** — the common event-lifting principle (`Driven.evFit_ref`) for the
reference-driven thermal realizer `tFits.toDriven`: an admission event from a present of the class transfers to
every formed present of the class with the same organization and hot end, the new path entering with the
admission datum `(1, 0)` (`tRefEnt` is the entrant/class closure).  The `OEvent` keeps the inner reference. -/
theorem tEvFit : EvFit tCtx tπ :=
  refEvFit spec tFun tFits ini ((1 : ℝ), (0 : ℝ)) (by simp [ini]) tRefEnt

/-! ### The composed run, realized from member data -/

theorem κt_dat1 (G : Bool) : κt ⟨G, fun b _ => dat1 b⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [dat1] <;> norm_num

theorem tJ_sq {a c : ℝ} (ha : 1 ≤ a) (hc : c ≤ 2) {p : ℝ → OPres spec.whole}
    (hp : ∀ t, (p t).x = 4 + t ^ 2) : tJ.Adm a c p := by
  intro s t hs hst ht
  simp only [hp s, hp t]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hst) (by linarith : (0 : ℝ) ≤ t + s - 2),
    mul_nonneg (sub_nonneg.2 hst) (by linarith : (0 : ℝ) ≤ 4 - (t + s))]

def tpieces : List (KPiece ℝ (Bool × ℝ)) :=
  [KPiece.seg 1 (3 / 2) (fun t => (false, 4 + t ^ 2)),
    KPiece.evt (3 / 2) (false, 4 + (3 / 2) ^ 2) (true, 4 + (3 / 2) ^ 2),
    KPiece.seg (3 / 2) 2 (fun t => (true, 4 + t ^ 2))]

/-- The admission event at `t = 3/2` between `seg1 (3/2)` and `seg2 (3/2)`. -/
theorem event_32 : OEvent (spec.attachAllowed ini) (seg1 (3 / 2)) (seg2 (3 / 2)) := by
  unfold seg1 seg2
  rw [Opt3Spec.attach_event_iff]
  refine ⟨seg1_valid _, seg2_valid _, rfl, rfl, rfl, ?_⟩
  simp [ini, dat1]

theorem tKRun : KRun tCtx tπ tpieces (false, 4 + 1 ^ 2) (true, 4 + 2 ^ 2) := by
  refine ⟨by norm_num, ⟨seg1, ⟨seg1_adm (a := 1) (b := 3 / 2) (by norm_num) (by norm_num),
    fun t _ _ => κt_dat1 false, tJ_sq (by norm_num) (by norm_num) (fun t => rfl)⟩,
    fun t _ _ => rfl⟩, rfl, ?_⟩
  refine ⟨rfl, ⟨seg1 (3 / 2), seg2 (3 / 2), ⟨event_32, κt_dat1 false, κt_dat1 true⟩, rfl, rfl⟩, ?_⟩
  refine ⟨by norm_num, ⟨seg2, ⟨seg2_adm (a := 3 / 2) (b := 2) (by norm_num) (by norm_num),
    fun t _ _ => κt_dat1 true, tJ_sq (by norm_num) (by norm_num) (fun t => rfl)⟩,
    fun t _ _ => rfl⟩, rfl, ?_⟩
  exact ⟨rfl, seg2 2, ⟨seg2_valid 2, κt_dat1 true⟩, rfl⟩

/-- **Composition through a changing retained trace, realized from member data.**  From EVERY formed present
of the class in organization `false` at hot end `4 + 1²`, the run is realized with the supplied hot-end profile
on each segment and the supplied readouts at the admission event. -/
theorem thermal_trace_realization (x' : OPres spec.whole) (hv : x'.Valid) (hκ : κt x'.bearer)
    (hG : x'.G = false) (hx : x'.x = 4 + 1 ^ 2) :
    ∃ y' : OPres spec.whole, Realizes tCtx tπ tpieces x' y' ∧ tπ y' = (true, 4 + 2 ^ 2) :=
  krun_lift tSegFit tEvFit tpieces (false, 4 + 1 ^ 2) (true, 4 + 2 ^ 2) x' tKRun ⟨hv, hκ⟩
    (by simp [tπ, hG, hx])

/-- **Rest is not admitted in the forcing context.** -/
theorem thermal_rest_forbidden {a b : ℝ} (hab : a < b) (x : OPres spec.whole) :
    ¬ tCtx.L.Adm a b (fun _ => x) := fun h =>
  CorridorLaw.not_rest (ch := fun p : OPres spec.whole => p.x) (lo := 2) (hi := 4)
    (by norm_num) hab x h.2.2

/-- **Member histories are the functional responses.** -/
theorem thermal_member_histories {s e : ℝ} {p : ℝ → OPres spec.whole} (hp : tCtx.L.Adm s e p) :
    Agree s e p (tFun.fnSeg (p s).G (p s).a (fun t => (p t).chan)) ∧
    ∀ t, s ≤ t → t ≤ e → ∀ (b : Fin 3) (h : spec.whole.mem (p t).G b),
      (p t).r b h = treaction b ((p t).a b h) (p t).x (p t).σ := by
  refine ⟨tFun.agree_fnSeg hp.1, ?_⟩
  intro t h1 h2 b h
  exact ((tFun.law_iff _ _ _ _ _).1 ((hp.1.1 t h1 h2).1 b h)).2

/-! ### Different member data, same retained profile, different interface temperature -/

/-- Other data: path 0 `(1, 0)`, path 1 `(3, 0)`, path 2 `(1, 0)`. -/
def datC : Fin 3 → ℝ × ℝ := fun b => if b = 1 then (3, 0) else (1, 0)

/-- Start at hot end `5`, interface temperature `5/4`. -/
def xC : OPres spec.whole :=
  spec.pres false datC (4 + 1 ^ 2) (5 / 4) (fun b => if b = 0 then 15 / 4 else if b = 1 then -(15 / 4) else 0)

theorem xC_valid : xC.Valid := by
  unfold xC
  rw [Opt3Spec.valid_false_iff]
  simp [spec, datC]
  norm_num

theorem κt_datC : κt xC.bearer := by
  show κt ⟨false, fun b _ => datC b⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [datC] <;> norm_num

theorem sigma_C (q : OPres spec.whole) (hv : q.Valid) (hb : q.bearer = xC.bearer) :
    q.σ = q.x / 4 := by
  rcases q with ⟨G, x, a, σ, r⟩
  simp only [OPres.bearer, xC, Opt3Spec.pres, Sigma.mk.injEq] at hb
  obtain ⟨rfl, ha⟩ := hb
  have ha := eq_of_heq ha
  subst ha
  have := ((chanOk_false _ _ _).1 (tFun.chanOk_of_valid hv)).2.2
  simp only [datC] at this
  norm_num at this
  show σ = x / 4
  linarith

/-- **The realization from other data is not a copy of `seg1`.**  Same hot-end profile on `[1,3/2]`, from the
present assembled from `datC`; at `t = 3/2` its interface temperature is `25/16`, while `seg1` has `25/8`. -/
theorem thermal_data_changes_settlement :
    ∃ p : ℝ → OPres spec.whole, tCtx.L.Adm 1 (3 / 2) p ∧ p 1 = xC ∧
      (∀ t, 1 ≤ t → t ≤ 3 / 2 → tπ (p t) = (false, 4 + t ^ 2)) ∧
      (p (3 / 2)).σ = 25 / 16 ∧ (seg1 (3 / 2)).σ = 25 / 8 := by
  obtain ⟨y', hR, _⟩ := thermal_trace_realization xC xC_valid κt_datC rfl rfl
  simp only [tpieces, Realizes] at hR
  obtain ⟨p, _, hp, hp0, hag, _⟩ := hR
  refine ⟨p, hp, hp0, hag, ?_, by norm_num [seg1, Opt3Spec.pres]⟩
  have h1 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have h2 : (3 / 2 : ℝ) ≤ 3 / 2 := le_refl _
  have hb : (p (3 / 2)).bearer = xC.bearer := by
    rw [hp.1.2.1 (3 / 2) h1 h2, hp0]
  have := sigma_C (p (3 / 2)) (hp.1.1 (3 / 2) h1 h2) hb
  have hx : (p (3 / 2)).x = 4 + (3 / 2) ^ 2 := congrArg Prod.snd (hag (3 / 2) h1 h2)
  rw [this, hx]
  norm_num

/-! ### From realization to a run, to continuation sufficiency, and the link to the interpreted `seg1` -/

theorem tpieces_chain : KChain 1 tpieces 2 := by simp [tpieces, KChain]

/-- **The realization is an actual run** from every formed start of the class (organization `false`, hot end `5`):
segment `[1,3/2]` ; admission ; segment `[3/2,2]`, ending in organization `true` at hot end `8`. -/
theorem thermal_trace_run (x' : OPres spec.whole) (hv : x'.Valid) (hκ : κt x'.bearer)
    (hG : x'.G = false) (hx : x'.x = 4 + 1 ^ 2) :
    ∃ y' : OPres spec.whole, Run tCtx 1 2 x' y' ∧ tπ y' = (true, 4 + 2 ^ 2) := by
  obtain ⟨y', hR, hy⟩ := thermal_trace_realization x' hv hκ hG hx
  exact ⟨y', realizes_run tpieces 1 2 x' y' tpieces_chain hR, hy⟩

/-- The trace `tπ` is continuation-sufficient for the forcing context (sufficiency from fitting only). -/
theorem thermal_contSufficient : ContSufficient tCtx tπ := traceFit_contSufficient tSegFit tEvFit

/-- **The reference-driven thermal context, at Cascade's formed-relative interface** (see
`bearing_backAtTargets`): `StepsLiftAtTargets` for the keyed timed trace `(time, (organization, hot end))`. -/
theorem thermal_backAtTargets :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary tπ) (RunRel tCtx) :=
  driven_backAtTargets tSegFit tEvFit

/-- Boundary runs of the thermal context through `tπ` are exactly the runs of the trace machine. -/
theorem thermal_bRun_iff_tmach (a c : ℝ) (k l : Bool × ℝ) :
    BRun tCtx tπ a c k l ↔ BRun (tCtx.tmach tπ tSegFit) (fun k => k) a c k l :=
  bRun_tmach_iff tSegFit tEvFit a c k l

/-- **Uniqueness within the class**: two segments of `thDyn` with the same bearer (of the class) and the same
hot-end trace agree on their interval. -/
theorem thermal_segment_unique {a c : ℝ} {p q : ℝ → OPres spec.whole} (hp : thDyn.L.Adm a c p)
    (hq : thDyn.L.Adm a c q) (hb : (p a).bearer = (q a).bearer) (hκ : κt (p a).bearer)
    (hx : ∀ t, a ≤ t → t ≤ c → (p t).x = (q t).x) : Agree a c p q := by
  intro t h1 h2
  have hbp := hp.2.1 t h1 h2
  have hbq := hq.2.1 t h1 h2
  refine tFun.seg_unique_pooled (ex := Equiv.refl ℝ) (es := Equiv.refl ℝ) (κ := κt) (m := 2) (Λ := 1)
    tFits (hp.1 t h1 h2) (hq.1 t h1 h2) (hbp.trans (hb.trans hbq.symm)) (hbp ▸ hκ) (hx t h1 h2)

/-- **A realization from the interpreted start is the interpreted family**: a segment of the forcing context from
`seg1 1` with hot end `4 + t²` agrees on `[1,3/2]` with the inherited `seg1` of `ThermalR`. -/
theorem thermal_realization_is_seg1 {p : ℝ → OPres spec.whole} (hp : tCtx.L.Adm 1 (3 / 2) p)
    (h0 : p 1 = seg1 1) (hx : ∀ t, 1 ≤ t → t ≤ 3 / 2 → (p t).x = 4 + t ^ 2) : Agree 1 (3 / 2) p seg1 :=
  thermal_segment_unique hp.1 (seg1_adm (a := 1) (b := 3 / 2) (by norm_num) (by norm_num)) (by rw [h0])
    (by rw [h0]; exact κt_dat1 false) (fun t h1 h2 => hx t h1 h2) 

end

end ASIInterp.ThermalTrace
