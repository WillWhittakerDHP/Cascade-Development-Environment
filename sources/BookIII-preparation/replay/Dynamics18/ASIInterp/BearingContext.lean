import ASIMath.Contextual
import ASIInterp.BearingSolve
import ASIInterp.FormedBearing

/-!
# ASIInterp.BearingContext — the unilateral-contact whole in a value-reading context

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 interpreted consumer
of `ASIMath.Contextual`.  Verification and review scope: the MathDev-05 account.  Real numbers via Mathlib (pinned),
through `ASIInterp.BearingR` and `ASIInterp.BearingSolve`.  Quasi-static; premises of `BearingR`
(stiffnesses `1`, gap `1` of member 1, admission premise gap `0`, rate bound `1`); no actual-house
warrant is claimed.

## What is tested, and how it differs from the thermal consumer

The second interpretation has a *kinked* balance (contact engagement) and a Boolean answer
("member 1 engaged", `1 < σ`) that is not a continuation-sufficient boundary.  Here:

* `bearing_completionUnique`: valid presents with the same bearer and load are equal (the balance is a
  strictly increasing piecewise-linear function of the settlement), so the faithful `retain` is
  injective on formed presents and continuation-sufficient in every context.
* Upper-bound context (`σ ≤ θ`, load rate `≤ ρ`), `bLe θ ρ`: admission cannot raise `σ`
  (`bearing_event_monotone`), so with `bearing_xfer` (`BearingSolve`, by the intermediate value theorem)
  the event-transfer premise holds within the context and the **bearer is continuation-sufficient**
  (`bearing_le_contSufficient`), and exchangeable with the bearer machine at cuts
  (`bearing_le_cutJoint_replace`) — although the context reads `σ` and the load, which the bearer forgets.
* `bearing_run_ctx`: the inherited nonconstant run `seg1 ; admission ; seg2` is a run in the context
  (`σ ≤ 2`, load rate `≤ 1`).
* `bearing_interior_bite`: the context is not a cut readout; an admissible segment meets `σ ≤ 1/4`
  at both ends and exceeds it in the interior.
* `bearing_engaged_not_bearer`: **event-transfer non-fit (zero duration).**  The context "member 1 strictly
  engaged" (`1 < σ`) is not event-transfer-safe (admission lowers `σ` to or below the contact value for loads in
  `(1,2]`): the bearer is NOT continuation-sufficient there, while `retain` is (`bearing_engaged_retain`).  The
  failing run is a single admission event.  A positive-duration, rest-forbidding non-fit is given for the thermal
  whole only (`ASIInterp.ThermalR.thermal_forced_not_bearer`); none is constructed here.

Scope.  The context of `bearing_run_ctx` (σ ≤ 2, maximum on the run 3/2) is slack: nonemptiness at positive
duration with a later admission event, not the context shaping the run.  The theorems for every bound are
vacuous for empty contexts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.BearingR
open ASIMath ASIMath.Move
noncomputable section

/-! ## Unique completion for the bearing whole -/

theorem uniq1 (c k g σ σ' P : ℝ) (hc : 0 < c) (hk : 0 < k)
    (h : c * σ + contact k g σ = P) (h' : c * σ' + contact k g σ' = P) : σ = σ' := by
  rcases lt_trichotomy σ σ' with h1 | h1 | h1
  · have := contact_mono (g := g) hk h1.le
    have := mul_lt_mul_of_pos_left h1 hc
    linarith
  · exact h1
  · have := contact_mono (g := g) hk h1.le
    have := mul_lt_mul_of_pos_left h1 hc
    linarith

theorem uniq2 (c k1 g1 k2 g2 σ σ' P : ℝ) (hc : 0 < c) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h : c * σ + contact k1 g1 σ + contact k2 g2 σ = P)
    (h' : c * σ' + contact k1 g1 σ' + contact k2 g2 σ' = P) : σ = σ' := by
  rcases lt_trichotomy σ σ' with h1 | h1 | h1
  · have := contact_mono (g := g1) hk1 h1.le
    have := contact_mono (g := g2) hk2 h1.le
    have := mul_lt_mul_of_pos_left h1 hc
    linarith
  · exact h1
  · have := contact_mono (g := g1) hk1 h1.le
    have := contact_mono (g := g2) hk2 h1.le
    have := mul_lt_mul_of_pos_left h1 hc
    linarith

/-- **Unique completion for the bearing whole**: valid presents with the same bearer and load are
equal.  The settlement and reactions are *derived*, not independent parts of the present. -/
theorem bearing_completionUnique : CompletionUnique spec.whole := by
  intro p p' hp hp' hb hx
  rcases p with ⟨G, x, a, σ, r⟩
  rcases p' with ⟨G', x', a', σ', r'⟩
  simp only [OPres.bearer, Sigma.mk.injEq] at hb hx
  obtain ⟨rfl, hh⟩ := hb
  have haa := eq_of_heq hh
  subst haa
  subst hx
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  cases G with
  | false =>
    have q1 := (Opt3Spec.valid_false_iff' spec x σ a r).1 hp
    have q2 := (Opt3Spec.valid_false_iff' spec x σ' a r').1 hp'
    obtain ⟨⟨hg0, _, _, hr0⟩, ⟨hg1, _, _, hr1⟩, hb1⟩ := q1
    obtain ⟨⟨_, _, _, hr0'⟩, ⟨_, _, _, hr1'⟩, hb1'⟩ := q2
    simp only [spec, h10, ite_false, ite_true] at hr0 hr0' hr1 hr1' hb1 hb1'
    have c1 := contact_of_law hg1 hr1
    have c1' := contact_of_law hg1 hr1'
    have hσ : σ = σ' :=
      uniq1 (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1
        (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 σ σ' x hg0 hg1
        (by linarith) (by linarith)
    subst hσ
    have hrr : r = r' := by
      funext b hb
      refine Opt3Spec.fin3_cases (fun b => ∀ hb : spec.whole.mem false b, r b hb = r' b hb)
        (fun hb => ?_) (fun hb => ?_) (fun hb => ?_) b hb
      · exact hr0.trans hr0'.symm
      · exact c1.trans c1'.symm
      · exact absurd rfl ((Opt3Spec.memb_false_iff 2).1 hb)
    subst hrr
    rfl
  | true =>
    have q1 := (Opt3Spec.valid_true_iff' spec x σ a r).1 hp
    have q2 := (Opt3Spec.valid_true_iff' spec x σ' a r').1 hp'
    obtain ⟨⟨hg0, _, _, hr0⟩, ⟨hg1, _, _, hr1⟩, ⟨hg2, _, _, hr2⟩, hb1⟩ := q1
    obtain ⟨⟨_, _, _, hr0'⟩, ⟨_, _, _, hr1'⟩, ⟨_, _, _, hr2'⟩, hb1'⟩ := q2
    simp only [spec, h10, h20, h21, ite_false, ite_true] at hr0 hr0' hr1 hr1' hr2 hr2' hb1 hb1'
    have c1 := contact_of_law hg1 hr1
    have c1' := contact_of_law hg1 hr1'
    have c2 := contact_of_law hg2 hr2
    have c2' := contact_of_law hg2 hr2'
    have hσ : σ = σ' :=
      uniq2 (a 0 (Opt3Spec.memb_true 0)).1 (a 1 (Opt3Spec.memb_true 1)).1
        (a 1 (Opt3Spec.memb_true 1)).2 (a 2 (Opt3Spec.memb_true 2)).1
        (a 2 (Opt3Spec.memb_true 2)).2 σ σ' x hg0 hg1 hg2 (by linarith) (by linarith)
    subst hσ
    have hrr : r = r' := by
      funext b hb
      refine Opt3Spec.fin3_cases (fun b => ∀ hb : spec.whole.mem true b, r b hb = r' b hb)
        (fun hb => ?_) (fun hb => ?_) (fun hb => ?_) b hb
      · exact hr0.trans hr0'.symm
      · exact c1.trans c1'.symm
      · exact c2.trans c2'.symm
    subst hrr
    rfl

/-! ## The contexts -/

/-- Point condition: the settlement is at most `θ`. -/
def Le (θ : ℝ) (p : OPres spec.whole) : Prop := p.σ ≤ θ

/-- Point condition: member 1 is strictly engaged. -/
def EngC (p : OPres spec.whole) : Prop := 1 < p.σ

/-- Interval law: the exogenous load changes at rate at most `ρ`. -/
def loadRate (ρ : ℝ) : ILaw ℝ (OPres spec.whole) :=
  RBoundLaw (fun p : OPres spec.whole => p.x) ρ

theorem loadRate_rest {ρ : ℝ} (hρ : 0 ≤ ρ) (a c : ℝ) (x : OPres spec.whole) (hac : a ≤ c) :
    (loadRate ρ).Adm a c (fun _ => x) := by
  intro s t _ hst _
  have : 0 ≤ ρ * (t - s) := mul_nonneg hρ (by linarith)
  constructor <;> simp <;> linarith

/-- The bearing whole in the context "settlement at most `θ`, load rate at most `ρ`". -/
def bLe (θ ρ : ℝ) : Dyn ℝ (OPres spec.whole) :=
  bDyn.within (Le θ) (loadRate ρ) (fun a x _ _ => rbound_unit _ _ a x)

/-- The bearing whole in the context "member 1 strictly engaged". -/
def bEng : Dyn ℝ (OPres spec.whole) :=
  bDyn.within EngC (ILaw.top ℝ _) (fun _ _ _ _ => trivial)

/-- Rest premise for the settlement law of `bDyn`. -/
theorem b_rest (a c : ℝ) (p : OPres spec.whole) (_ : p.Valid) (_hac : a ≤ c) :
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ)).Adm a c (fun _ => p) := by
  intro s t _ hst _
  have : 0 ≤ t - s := by linarith
  constructor <;> simp <;> linarith

/-! ## The upper-bound context: the bearer suffices -/

/-- **Admission transfers along the bearer within the upper-bound context**: existence of the jointly
formed successor is `bearing_xfer`; its settlement is at most the start's, by event monotonicity. -/
theorem bearing_le_xfer (θ : ℝ) : ∀ p q p' : OPres spec.whole,
    OEvent (spec.attachAllowed ini) p q → Le θ p → Le θ q → p'.Valid → Le θ p' →
      p'.bearer = p.bearer →
      ∃ q' : OPres spec.whole, OEvent (spec.attachAllowed ini) p' q' ∧ Le θ q' ∧
        q'.bearer = q.bearer := by
  intro p q p' hev _ _ hp' hκ hb
  obtain ⟨q', hev', hqb⟩ := bearing_xfer p q p' hev hp' hb
  exact ⟨q', hev', le_trans (bearing_event_monotone hev') hκ, hqb⟩

/-- **The bearer is continuation-sufficient for the bearing whole in the upper-bound context**, for
every bound `θ` and every nonnegative load-rate bound `ρ`. -/
theorem bearing_le_contSufficient (θ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ContSufficient (bLe θ ρ) OPres.bearer :=
  orgDyn_within_contSufficient_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    b_rest (Le θ) (loadRate ρ) (fun a x _ _ => rbound_unit _ _ a x)
    (fun a c x _ _ hac => loadRate_rest hρ a c x hac) (bearing_le_xfer θ)

/-- **Exact replacement at cuts** by the bearer machine of context-realizable moves. -/
theorem bearing_le_cutJoint_replace (θ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {Y : Type}
    (Ro : Y → Y → Prop) (at' : Y → ℝ × Bearer spec.whole) (o₀ o₁ : Y) (os : List Y) :
    CutJoint (bLe θ ρ) OPres.bearer Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint ((bLe θ ρ).bmach OPres.bearer) (fun β => β) Ro at' (o₀ :: o₁ :: os) :=
  cutJoint_replace_within_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    b_rest (Le θ) (loadRate ρ) (fun a x _ _ => rbound_unit _ _ a x)
    (fun a c x _ _ hac => loadRate_rest hρ a c x hac) (bearing_le_xfer θ) Ro at' o₀ o₁ os

/-! ## The inherited nonconstant run is a run in the context -/

theorem event_at {t : ℝ} (ht : 2 ≤ t) : OEvent (spec.attachAllowed ini) (seg1 t) (seg2 t) := by
  unfold seg1 seg2
  rw [Opt3Spec.attach_event_iff]
  refine ⟨seg1_valid (by linarith), seg2_valid ht, rfl, rfl, rfl, ?_⟩
  simp [ini, dat]

/-- **The inherited run, in the context.**  `seg1` over `[0,2]` (member 2 absent, kink at `1`), the
admission event at load `2` (settlement `3/2 → 1`), and `seg2` over `[2,3]` form a run of the bearing
whole in the context `σ ≤ 2`, load rate `≤ 1`: positive-duration, nonconstant, with a later membership
event; nothing is gated away. -/
theorem bearing_run_ctx : Run (bLe 2 1) 0 3 (seg1 0) (seg2 3) := by
  have hle1 : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → Le 2 (seg1 t) := by
    intro t h0 h2
    simp only [Le, seg1, Opt3Spec.pres, σ1]
    split_ifs <;> linarith
  have hle2 : ∀ t : ℝ, 2 ≤ t → t ≤ 3 → Le 2 (seg2 t) := by
    intro t h0 h2
    simp only [Le, seg2, Opt3Spec.pres]
    linarith
  have hrate : ∀ s t : ℝ, s ≤ t → t - s ≤ 1 * (t - s) ∧ s - t ≤ 1 * (t - s) := by
    intro s t hst
    constructor <;> linarith
  refine Run.seq (Run.seg (by norm_num) ⟨seg1_adm (le_refl 0),
      fun t h1 h2 => hle1 t h1 h2, fun s t _ hst _ => hrate s t hst⟩)
    (Run.seq (Run.ev (a := 2) ⟨event_2, hle1 2 (by norm_num) (le_refl 2),
        hle2 2 (le_refl 2) (by norm_num)⟩)
      (Run.seg (by norm_num) ⟨seg2_adm (le_refl 2),
        fun t h1 h2 => hle2 t h1 h2, fun s t _ hst _ => hrate s t hst⟩))

/-! ## The context is not a cut readout: it reads the interior -/

/-- Settlement of the bump family: `t(2−t)/2` (from `0` up to `1/2` at `t = 1` and back to `0`). -/
def σb (t : ℝ) : ℝ := t * (2 - t) / 2

/-- The bump family: member 2 absent, load equal to the settlement, member 0 carries all. -/
def bump (t : ℝ) : OPres spec.whole :=
  spec.pres false dat (σb t) (σb t) (fun b => if b = 0 then σb t else 0)

theorem bump_valid {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : (bump t).Valid := by
  unfold bump
  rw [Opt3Spec.valid_false_iff]
  have hs : 0 ≤ σb t := by unfold σb; nlinarith
  have hs1 : σb t ≤ 1 := by unfold σb; nlinarith
  simp only [spec, dat]
  refine ⟨⟨by norm_num, hs, hs, by simp⟩, ⟨by norm_num, hs, hs, ?_⟩, by simp⟩
  simp only [if_neg (show (1 : Fin 3) ≠ 0 by decide)]
  exact Or.inl ⟨hs1, by simp⟩

theorem bump_adm : bDyn.L.Adm 0 2 bump := by
  refine ⟨fun t h1 h2 => bump_valid h1 h2, ⟨fun t _ _ => rfl, ?_⟩⟩
  intro s t hs hst ht
  simp only [bump, Opt3Spec.pres, σb]
  have hs0 : 0 ≤ s := hs
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hst) (by linarith : (0:ℝ) ≤ s + t),
    mul_nonneg (sub_nonneg.2 hst) (by linarith : (0:ℝ) ≤ 4 - s - t)]

/-- **The context reads the interior.**  `bump` is an admissible segment over `[0,2]`; it meets
`σ ≤ 1/4` at both ends (`σ = 0`) and exceeds it in the interior (`σ(1) = 1/2`); the context rejects it. -/
theorem bearing_interior_bite :
    bDyn.L.Adm 0 2 bump ∧ Le (1 / 4) (bump 0) ∧ Le (1 / 4) (bump 2) ∧
      ¬ (bLe (1 / 4) 1).L.Adm 0 2 bump := by
  refine ⟨bump_adm, ?_, ?_, ?_⟩
  · simp only [Le, bump, Opt3Spec.pres, σb]; norm_num
  · simp only [Le, bump, Opt3Spec.pres, σb]; norm_num
  · intro h
    have := h.2.1 1 (by norm_num) (by norm_num)
    simp only [Le, bump, Opt3Spec.pres, σb] at this
    norm_num at this

/-! ## Non-fit: the engaged context defeats the bearer; the faithful interface survives -/

/-- A formed present of organization `true` with the bearer of `seg2`, load `3/2`, has settlement at
most `1`: `2σ = 3/2` below contact (`σ = 3/4`), and no engaged solution. -/
theorem succ_not_engaged (y : OPres spec.whole) (hv : y.Valid) (hb : y.bearer = (seg2 3).bearer)
    (hx : y.x = 3 / 2) : y.σ ≤ 1 := by
  rcases y with ⟨G, x, a, σ, r⟩
  simp only [OPres.bearer, seg2, Opt3Spec.pres, Sigma.mk.injEq] at hb hx
  obtain ⟨rfl, hh⟩ := hb
  have haa := eq_of_heq hh
  subst haa
  have hq := (Opt3Spec.valid_true_iff' spec x σ _ r).1 hv
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  obtain ⟨⟨_, _, hs0, hr0⟩, ⟨_, _, _, hr1⟩, ⟨_, _, _, hr2⟩, hb3⟩ := hq
  simp only [spec, dat, h10, h20, h21, ite_false, ite_true] at hr0 hr1 hr2 hb3
  by_contra hgt
  have hgt' : 1 < σ := lt_of_not_ge hgt
  rcases hr1 with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · rcases hr2 with ⟨h3, h4⟩ | ⟨_, h4⟩
    · linarith
    · rw [hr0, h2, h4] at hb3
      linarith

/-- **Non-fit.**  The bearer is NOT a continuation-sufficient interface of the bearing whole in the
context "member 1 strictly engaged": `seg1 3` (`σ = 2`) and `seg1 (3/2)` (`σ = 5/4`) have the same
bearer and satisfy the context; `seg1 3` is admitted to `seg2 3` within the context (`σ = 4/3`), but the
unique admitted successor of `seg1 (3/2)` has `σ = 3/4`, which is not engaged. -/
theorem bearing_engaged_not_bearer : ¬ ContSufficient bEng OPres.bearer := by
  intro h
  have hΦx : bEng.Φ (seg1 3) :=
    ⟨seg1_valid (by norm_num), by simp only [EngC, seg1, Opt3Spec.pres, σ1]; norm_num⟩
  have hΦx' : bEng.Φ (seg1 (3 / 2)) :=
    ⟨seg1_valid (by norm_num), by simp only [EngC, seg1, Opt3Spec.pres, σ1]; norm_num⟩
  have hΦy : bEng.Φ (seg2 3) :=
    ⟨seg2_valid (by norm_num), by simp only [EngC, seg2, Opt3Spec.pres]; norm_num⟩
  have r : Run bEng 3 3 (seg1 3) (seg2 3) := Run.ev ⟨event_at (by norm_num), hΦx.2, hΦy.2⟩
  obtain ⟨y', r', hb⟩ := h 3 3 (seg1 3) (seg1 (3 / 2)) (seg2 3) hΦx' rfl r
  have hno : ∀ x y z : OPres spec.whole, bEng.E x y → bEng.E y z → False :=
    fun x y z h1 h2 => Opt3Spec.attach_no_chain spec ini h1.1 h2.1
  rcases zero_run_cases hno r' with h0 | h0
  · have := congrArg Sigma.fst hb
    rw [← h0] at this
    exact Bool.noConfusion this
  · obtain ⟨hev, _, hκ⟩ := h0
    have hv : y'.Valid := hev.2.1
    have hx : y'.x = 3 / 2 := by
      have := hev.2.2.1
      simpa [seg1, Opt3Spec.pres] using this
    have := succ_not_engaged y' hv hb hx
    unfold EngC at hκ
    linarith

/-- **The faithful interface survives** in the same context: unique completion makes `retain`
injective on formed presents. -/
theorem bearing_engaged_retain : ContSufficient bEng OPres.retain :=
  contSufficient_within_retain bearing_completionUnique bDyn (fun _ hx => hx) EngC (ILaw.top ℝ _)
    (fun _ _ _ _ => trivial)

end
end ASIInterp.BearingR
