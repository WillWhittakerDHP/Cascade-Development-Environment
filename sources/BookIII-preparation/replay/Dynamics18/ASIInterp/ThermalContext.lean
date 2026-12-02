import ASIMath.Contextual
import ASIInterp.FormedThermal

/-!
# ASIInterp.ThermalContext — the thermal admission whole in a value-reading context

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 interpreted consumer
of `ASIMath.Contextual`.  Verification and review scope: the MathDev-05 account.  Real numbers via Mathlib (pinned),
through `ASIInterp.ThermalR`.  Quasi-static; the premises are those of `ThermalR` (conductances,
`x(t) = 4 + t²`, rate bound `2`); no actual-house warrant is claimed.

## What is tested

The context reads values the bearer forgets — the interface temperature `σ` and the hot-end drift —
**throughout the interval**, and the inherited behaviour is kept: the nonconstant family `seg1` over
`[0,2]` (path 2 absent, positive duration), the admission event at `2`, then `seg2` over `[2,3]`
(`ThermalR.thermal_run`).  Nothing is gated away.

* `Le θ` — point condition "`σ ≤ θ`" (an upper bound on the interface temperature).  `hotRate ρ` —
  interval law "the hot end changes at rate at most `ρ`".  `thLe θ ρ = thDyn.within (Le θ) (hotRate ρ)`.
* `thermal_le_xfer`: admission transfers along the bearer *within the context*.  The mathematical
  reason is `ThermalR.thermal_event_monotone` (admission of a cold path cannot raise `σ`): the transferred
  successor's `σ` is at most the start's.  So `orgDyn_within_contSufficient_bearer` applies and
  `thermal_le_contSufficient`: the **bearer** (organization and installed data) is a
  continuation-sufficient interface of the context-constrained whole, although the context reads `σ` and
  the hot end, which the bearer forgets.
* `thermal_run_ctx`: the inherited run `seg1 ; admission ; seg2` is a run IN the context (θ = 5, ρ = 6): a
  positive-duration, nonconstant, jointly formed history with a later membership event.  Nonempty at
  that scope.
* `thermal_interior_bite`: the context is not a cut readout.  A thermal segment `bump` that is admissible,
  has `σ ≤ 5/2` at BOTH ends of `[0,2]`, rises to `σ = 3` at the interior time `1`, is rejected by
  the context.
* `thermal_lower_not_bearer`, `thermal_lower_retain`: **event-transfer non-fit (zero duration).**  The
  lower-bound context `σ ≥ 3` is not event-transfer-safe (admission lowers σ).  The failing run is a single
  admission event (so the context reads a forgotten value at a cut).  The bearer is NOT a continuation-sufficient
  interface of the whole in that context, while the faithful `retain` (bearer and hot end) still is
  (`contSufficient_within_retain`, unique completion).
* `thermal_forced_not_bearer`: **positive-duration non-fit with a rest-forbidding context.**  "σ ≤ 5 at every
  instant, hot end rising at rate ≥ 1" (`forceUp`, `thForce`).  Two formed starts with the same bearer
  (`fl 2`, `fl 9`): the first continues for duration `3` in the same organization, every continuation of the
  second must pass through admission.  Rest is not available, so the premise `hrest` of the sufficiency theorem
  fails; the bearer is not continuation-sufficient over a positive-duration interval.  The bearer's sufficiency
  is therefore a property of rest-admitting, event-transfer-safe contexts (upper bounds), not of "all contexts".

Scope.  The slack contexts of `thermal_run_ctx` (σ ≤ 5, maximum on the run 13/3) show nonemptiness at positive
duration with a later admission event; they do not show the context shaping that run.  The theorems for every
bound `θ`, `ρ` are vacuous for empty contexts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalR
open ASIMath ASIMath.Move
noncomputable section

/-! ## The contexts -/

/-- Point condition: the interface temperature is at most `θ`. -/
def Le (θ : ℝ) (p : OPres spec.whole) : Prop := p.σ ≤ θ

/-- Point condition: the interface temperature is at least `θ`. -/
def Ge (θ : ℝ) (p : OPres spec.whole) : Prop := θ ≤ p.σ

/-- Interval law: the exogenous hot end changes at rate at most `ρ`. -/
def hotRate (ρ : ℝ) : ILaw ℝ (OPres spec.whole) :=
  RBoundLaw (fun p : OPres spec.whole => p.x) ρ

theorem hotRate_rest {ρ : ℝ} (hρ : 0 ≤ ρ) (a c : ℝ) (x : OPres spec.whole) (hac : a ≤ c) :
    (hotRate ρ).Adm a c (fun _ => x) := by
  intro s t _ hst _
  have : 0 ≤ ρ * (t - s) := mul_nonneg hρ (by linarith)
  constructor <;> simp <;> linarith

/-- The thermal whole in the context "σ ≤ θ and hot-end rate ≤ ρ". -/
def thLe (θ ρ : ℝ) : Dyn ℝ (OPres spec.whole) :=
  thDyn.within (Le θ) (hotRate ρ) (fun a x _ _ => rbound_unit _ _ a x)

/-- The thermal whole in the context "σ ≥ θ". -/
def thGe (θ : ℝ) : Dyn ℝ (OPres spec.whole) :=
  thDyn.within (Ge θ) (ILaw.top ℝ _) (fun _ _ _ _ => trivial)

/-! ## The upper-bound context: the bearer suffices -/

/-- **Admission transfers along the bearer within the upper-bound context**: the transferred successor
exists (`thermal_xfer`) and its `σ` is at most the start's, by event monotonicity. -/
theorem thermal_le_xfer (θ : ℝ) : ∀ p q p' : OPres spec.whole,
    OEvent (spec.attachAllowed ini) p q → Le θ p → Le θ q → p'.Valid → Le θ p' →
      p'.bearer = p.bearer →
      ∃ q' : OPres spec.whole, OEvent (spec.attachAllowed ini) p' q' ∧ Le θ q' ∧
        q'.bearer = q.bearer := by
  intro p q p' hev _ _ hp' hκ hb
  obtain ⟨q', hev', hqb⟩ := thermal_xfer p q p' hev hp' hb
  exact ⟨q', hev', le_trans (thermal_event_monotone hev').1 hκ, hqb⟩

/-- **The bearer is continuation-sufficient for the thermal whole in the upper-bound context**, for every
bound `θ` and every nonnegative hot-end rate bound `ρ`, although the context reads `σ` and the hot end. -/
theorem thermal_le_contSufficient (θ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ContSufficient (thLe θ ρ) OPres.bearer :=
  orgDyn_within_contSufficient_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    th_rest (Le θ) (hotRate ρ) (fun a x _ _ => rbound_unit _ _ a x)
    (fun a c x _ _ hac => hotRate_rest hρ a c x hac) (thermal_le_xfer θ)

/-- **Exact replacement at cuts** of the context-constrained thermal whole by the bearer machine of
context-realizable moves, in every outer context with at least one step. -/
theorem thermal_le_cutJoint_replace (θ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {Y : Type}
    (Ro : Y → Y → Prop) (at' : Y → ℝ × Bearer spec.whole) (o₀ o₁ : Y) (os : List Y) :
    CutJoint (thLe θ ρ) OPres.bearer Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint ((thLe θ ρ).bmach OPres.bearer) (fun β => β) Ro at' (o₀ :: o₁ :: os) :=
  cutJoint_replace_within_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    th_rest (Le θ) (hotRate ρ) (fun a x _ _ => rbound_unit _ _ a x)
    (fun a c x _ _ hac => hotRate_rest hρ a c x hac) (thermal_le_xfer θ) Ro at' o₀ o₁ os

/-! ## The inherited nonconstant run is a run in the context -/

/-- **The inherited run, in the context.**  `seg1` over `[0,2]` (path 2 absent), the admission event at
`2`, and `seg2` over `[2,3]` (path 2 present) form a run of the thermal whole in the context
`σ ≤ 5`, hot-end rate `≤ 6` (positive-duration segments, nonconstant, a later membership event;
nothing is gated away).  Nonemptiness of the context at this scope. -/
theorem thermal_run_ctx : Run (thLe 5 6) 0 3 (seg1 0) (seg2 3) := by
  have hle1 : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → Le 5 (seg1 t) := by
    intro t h0 h2
    simp only [Le, seg1, Opt3Spec.pres]
    nlinarith
  have hle2 : ∀ t : ℝ, 2 ≤ t → t ≤ 3 → Le 5 (seg2 t) := by
    intro t h0 h2
    simp only [Le, seg2, Opt3Spec.pres]
    nlinarith
  have hrate : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 3 →
      (4 + t ^ 2) - (4 + s ^ 2) ≤ 6 * (t - s) ∧ (4 + s ^ 2) - (4 + t ^ 2) ≤ 6 * (t - s) := by
    intro s t hs hst ht
    constructor <;> nlinarith
  refine Run.seq (Run.seg (by norm_num) ⟨seg1_adm (le_refl 0) (by norm_num),
      fun t h1 h2 => hle1 t h1 h2, fun s t hs hst ht => hrate s t hs hst (by linarith)⟩)
    (Run.seq (Run.ev (a := 2) ⟨event_12, hle1 2 (by norm_num) (le_refl 2),
        hle2 2 (le_refl 2) (by norm_num)⟩)
      (Run.seg (by norm_num) ⟨seg2_adm (by norm_num) (le_refl 3),
        fun t h1 h2 => hle2 t h1 h2, fun s t hs hst ht => hrate s t (by linarith) hst ht⟩))

/-! ## The context is not a cut readout: it reads the interior -/

/-- Hot end of the interior-bump segment: `4 + 4t − 2t²` (from `4` up to `6` at `t = 1` and back to `4`). -/
def bumpX (t : ℝ) : ℝ := 4 + 4 * t - 2 * t ^ 2

/-- Flows of the bump family (path 2 absent). -/
def bumpF (t : ℝ) : Fin 3 → ℝ :=
  fun b => if b = 0 then bumpX t / 2 else if b = 1 then -(bumpX t / 2) else 0

/-- The bump family: hot end `bumpX t`, interface temperature `bumpX t / 2 = 2 + 2t − t²`. -/
def bump (t : ℝ) : OPres spec.whole :=
  spec.pres false dat1 (bumpX t) (bumpX t / 2) (bumpF t)

theorem bump_valid {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : (bump t).Valid := by
  unfold bump
  rw [Opt3Spec.valid_false_iff]
  have hx : 0 ≤ bumpX t := by unfold bumpX; nlinarith
  simp only [spec, dat1, bumpF]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · simp; exact ⟨hx, by ring⟩
  · simp
  · simp

theorem bump_adm : thDyn.L.Adm 0 2 bump := by
  refine ⟨fun t h1 h2 => bump_valid h1 h2, ⟨fun t _ _ => rfl, ?_⟩⟩
  intro s t hs hst ht
  have hs0 : 0 ≤ s := hs
  simp only [bump, Opt3Spec.pres, bumpX]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hst) (by linarith : (0:ℝ) ≤ s + t),
    mul_nonneg (sub_nonneg.2 hst) (by linarith : (0:ℝ) ≤ 4 - s - t)]

/-- **The context reads the interior.**  `bump` is an admissible thermal segment over `[0,2]`; it
meets `σ ≤ 5/2` at both ends (`σ = 2`) and exceeds it in the interior (`σ(1) = 3`).  It is rejected by
the context.  A cut-only reading of the endpoint values could not tell it from a lawful run. -/
theorem thermal_interior_bite :
    thDyn.L.Adm 0 2 bump ∧ Le (5 / 2) (bump 0) ∧ Le (5 / 2) (bump 2) ∧
      ¬ (thLe (5 / 2) 6).L.Adm 0 2 bump := by
  refine ⟨bump_adm, ?_, ?_, ?_⟩
  · simp only [Le, bump, Opt3Spec.pres, bumpX]; norm_num
  · simp only [Le, bump, Opt3Spec.pres, bumpX]; norm_num
  · intro h
    have := h.2.1 1 (by norm_num) (by norm_num)
    simp only [Le, bump, Opt3Spec.pres, bumpX] at this
    norm_num at this

/-! ## Non-fit: the lower-bound context defeats the bearer; the faithful interface survives -/

/-- A hot present at the bearer of family 1: hot end `100`, interface temperature `50`. -/
theorem xHot_ge : Ge 3 xHot := by
  simp only [Ge, xHot, Opt3Spec.pres]; norm_num

/-- Its image under admission (same hot end, path 2 present): interface temperature `100/3`. -/
def yHot : OPres spec.whole :=
  spec.pres true dat1 100 (100 / 3) (fun b => if b = 0 then 200 / 3 else -(100 / 3))

theorem yHot_valid : yHot.Valid := by
  unfold yHot
  rw [Opt3Spec.valid_true_iff]
  simp only [spec, dat1]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, ?_⟩, ?_⟩ <;> simp <;> norm_num

theorem event_hot : OEvent (spec.attachAllowed ini) xHot yHot := by
  unfold xHot yHot
  rw [Opt3Spec.attach_event_iff]
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact xHot_valid
  · exact yHot_valid
  · simp [ini, dat1]

/-- **Non-fit.**  The bearer is NOT a continuation-sufficient interface of the thermal whole in the
lower-bound context `σ ≥ 3`: the formed presents `xHot` (`σ = 50`) and `seg1 2` (`σ = 4`) have the same
bearer and both satisfy the context; `xHot` is admitted to the bearer of `seg2 2` within the context
(`σ = 100/3`), but `seg1 2` cannot be — its only admitted successor with that bearer has `σ = 8/3 < 3`
(unique completion). -/
theorem thermal_lower_not_bearer : ¬ ContSufficient (thGe 3) OPres.bearer := by
  intro h
  have hΦx : (thGe 3).Φ xHot := ⟨xHot_valid, xHot_ge⟩
  have hΦx' : (thGe 3).Φ (seg1 2) := ⟨seg1_valid 2, by simp only [Ge, seg1, Opt3Spec.pres]; norm_num⟩
  have hΦy : (thGe 3).Φ yHot := ⟨yHot_valid, by simp only [Ge, yHot, Opt3Spec.pres]; norm_num⟩
  have r : Run (thGe 3) 2 2 xHot yHot := Run.ev ⟨event_hot, hΦx.2, hΦy.2⟩
  obtain ⟨y', r', hb⟩ := h 2 2 xHot (seg1 2) yHot hΦx' rfl r
  have hno : ∀ x y z : OPres spec.whole, (thGe 3).E x y → (thGe 3).E y z → False :=
    fun x y z h1 h2 => Opt3Spec.attach_no_chain spec ini h1.1 h2.1
  rcases zero_run_cases hno r' with h0 | h0
  · have := congrArg Sigma.fst hb
    rw [← h0] at this
    exact Bool.noConfusion this
  · obtain ⟨hev, _, hκ⟩ := h0
    have hv : y'.Valid := hev.2.1
    have hx : y'.x = (seg2 2).x := hev.2.2.1
    have hbb : y'.bearer = (seg2 2).bearer := hb
    have := thermal_completionUnique y' (seg2 2) hv (seg2_valid 2) hbb hx
    subst this
    simp only [Ge, seg2, Opt3Spec.pres] at hκ
    norm_num at hκ

/-- **The faithful interface survives** in the same context (and in every context): unique completion
makes `retain` injective on formed presents. -/
theorem thermal_lower_retain : ContSufficient (thGe 3) OPres.retain :=
  contSufficient_within_retain thermal_completionUnique thDyn (fun _ hx => hx) (Ge 3) (ILaw.top ℝ _)
    (fun _ _ _ _ => trivial)


/-! ## Non-fit at positive duration: a context whose forcing law forbids rest -/

/-- Interval law: the hot end *rises* at rate at least `ρ` (a forced drift): `x(s) + ρ (t − s) ≤ x(t)` for
all `s ≤ t` in the interval.  It forbids rest for `ρ > 0`. -/
def forceUp (ρ : ℝ) : ILaw ℝ (OPres spec.whole) where
  Adm a b p := ∀ s t, a ≤ s → s ≤ t → t ≤ b → (p s).x + ρ * (t - s) ≤ (p t).x
  ext := by
    intro a b p q h hp s t hs hst ht
    rw [← h s hs (le_trans hst ht), ← h t (le_trans hs hst) ht]
    exact hp s t hs hst ht
  glue := by
    intro a b c p hab hbc h₁ h₂ s t hs hst ht
    by_cases htb : t ≤ b
    · exact h₁ s t hs hst htb
    · have hbt : b ≤ t := le_of_lt (not_le.mp htb)
      by_cases hbs : b ≤ s
      · exact h₂ s t hbs hst ht
      · have hsb : s ≤ b := le_of_lt (not_le.mp hbs)
        have x₁ := h₁ s b hs hsb (le_refl b)
        have x₂ := h₂ b t (le_refl b) hbt ht
        have e : ρ * (t - s) = ρ * (t - b) + ρ * (b - s) := by ring
        linarith
  mono := by
    intro a b a' b' p h1 h2 h3 hp s t hs hst ht
    exact hp s t (le_trans h1 hs) hst (le_trans ht h3)

/-- The thermal whole in the context "interface temperature at most `θ`, hot end rising at rate at least
`ρ`". -/
def thForce (θ ρ : ℝ) : Dyn ℝ (OPres spec.whole) :=
  thDyn.within (Le θ) (forceUp ρ) (fun a x _ _ s t hs hst ht => by
    have : s = t := le_antisymm hst (by linarith)
    subst this
    simp)

/-- Hot end `h`, family-1 organization: interface temperature `h/2`. -/
def fl (h : ℝ) : OPres spec.whole :=
  spec.pres false dat1 h (h / 2) (fun b => if b = 0 then h / 2 else if b = 1 then -(h / 2) else 0)

theorem fl_valid {h : ℝ} (hh : 0 ≤ h) : (fl h).Valid := by
  unfold fl
  rw [Opt3Spec.valid_false_iff]
  simp only [spec, dat1]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · simp; exact ⟨hh, by ring⟩
  · simp
  · simp

/-- A formed present of the family-1 bearer has interface temperature half its hot end. -/
theorem sigma_half (p : OPres spec.whole) (hv : p.Valid) (hb : p.bearer = (seg1 0).bearer) :
    p.σ = p.x / 2 := by
  rcases p with ⟨G, x, a, σ, r⟩
  simp only [OPres.bearer, seg1, Opt3Spec.pres, Sigma.mk.injEq] at hb
  obtain ⟨rfl, hh⟩ := hb
  have haa := eq_of_heq hh
  subst haa
  have hq := (Opt3Spec.valid_false_iff' spec x σ _ r).1 hv
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  obtain ⟨⟨_, _, hr0⟩, ⟨_, _, hr1⟩, hb2⟩ := hq
  simp only [spec, dat1, h10, ite_false, ite_true] at hr0 hr1 hb2
  simp only at hr0 hr1 hb2 ⊢
  linarith [hr0.2, hr1]

/-- **Non-fit at positive duration, with a context that forbids rest.**  In the context "σ ≤ 5, hot end rising
at rate at least `1`" the bearer is NOT continuation-sufficient.  The formed starts `fl 2` (`σ = 1`) and `fl 9`
(`σ = 9/2`) are in the context and have the same bearer; `fl 2` continues for duration `3` in organization
`false` (hot end `2 + t`, `σ ≤ 5/2`).  From `fl 9` the forced rise makes the hot end `≥ 12` unless admission
intervenes, and in organization `false` that needs `σ = x/2 ≥ 6 > 5`; so every continuation from `fl 9`
passes through admission and ends in organization `true`, not at the bearer of the run from `fl 2`.  The
failure is at positive duration, from the forcing interval law (an interval law on the reference that forbids
rest) together with the end-cut bound `σ ≤ 5`; the interior of σ is not what defeats the bearer.  Rest is not
available, so the premise `hrest` of `contSufficient_within_of_rest` does not hold (explanation; `hrest` is not
proved to fail and sufficiency is not claimed necessary). -/
theorem thermal_forced_not_bearer : ¬ ContSufficient (thForce 5 1) OPres.bearer := by
  intro h
  have κ2 : Le 5 (fl 2) := by simp only [Le, fl, Opt3Spec.pres]; norm_num
  have κ9 : Le 5 (fl 9) := by simp only [Le, fl, Opt3Spec.pres]; norm_num
  have hΦ9 : (thForce 5 1).Φ (fl 9) := ⟨fl_valid (by norm_num), κ9⟩
  -- the run from `fl 2`: hot end `2 + t`, organization `false`
  have hseg : (thForce 5 1).L.Adm 0 3 (fun t => fl (2 + t)) := by
    refine ⟨⟨fun t h1 _ => fl_valid (by linarith), fun t _ _ => rfl, ?_⟩, ?_, ?_⟩
    · intro s t hs hst ht
      simp only [fl, Opt3Spec.pres]
      constructor <;> linarith
    · intro t h1 h2
      simp only [Le, fl, Opt3Spec.pres]
      linarith
    · intro s t hs hst ht
      simp only [fl, Opt3Spec.pres]
      linarith
  have r : Run (thForce 5 1) 0 3 (fl 2) (fl (2 + 3)) := by
    have := Run.seg (D := thForce 5 1) (a := 0) (b := 3) (p := fun t => fl (2 + t)) (by norm_num) hseg
    simpa using this
  obtain ⟨y', r', hb⟩ := h 0 3 (fl 2) (fl 9) (fl (2 + 3)) hΦ9 rfl r
  -- along any run from `fl 9` the hot end stays `≥ 9 + t` while the organization is `false`
  have key : ∀ {a c : ℝ} {x y : OPres spec.whole}, Run (thForce 5 1) a c x y →
      (x.G = false → 9 + a ≤ x.x) → (y.G = false → 9 + c ≤ y.x) := by
    intro a c x y r
    refine Run.maintains (D := thForce 5 1) (Inv := fun t p => p.G = false → 9 + t ≤ p.x) ?_ ?_ r
    · intro a b p hab hp hi hGb
      have hGa : (p a).G = false := by
        have := congrArg Sigma.fst (hp.1.2.1 b hab (le_refl b))
        simp only [OPres.bearer] at this
        rw [← this]; exact hGb
      have h1 := hi hGa
      have h2 := hp.2.2 a b (le_refl a) hab (le_refl b)
      simp only at h2
      linarith
    · intro t x y hE hi hGy
      have := (Opt3Spec.attach_event_G spec ini hE.1).2
      rw [hGy] at this
      exact Bool.noConfusion this
  have hGy' : y'.G = false := by
    have := congrArg Sigma.fst hb
    simpa [OPres.bearer, fl, Opt3Spec.pres] using this
  have h12 := key r' (fun _ => by simp [fl, Opt3Spec.pres]) hGy'
  have hκ := (within_run_kappa r').2
  have hv : y'.Valid := (Run.valid r').2.1
  have hbr : y'.bearer = (seg1 0).bearer := by
    rw [hb]; simp [OPres.bearer, fl, seg1, Opt3Spec.pres]
  have hs := sigma_half y' hv hbr
  simp only [Le] at hκ
  linarith

end
end ASIInterp.ThermalR
