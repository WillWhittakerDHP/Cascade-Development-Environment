import ASIMath.ResponseBoundary.Summary
import ASIInterp.TimedInputCompositionBearing

/-!
# ASIInterp.ResponseBoundaryBearing — the bearing response interface: the pooled contact law on nonnegative settlement

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Section B (bearing instance).  Uses `ASIInterp.BearingR`/`BearingTrace`/`BearingFeedback` and the
feedback-adapter setup `bFeed` of `ASIInterp.TimedInputCompositionBearing` without change.

## Interpretation (supplied premises; quasi-static unilateral contact; no actual-house warrant)

Member 0 is a linear bearing (`k₀ σ`), members 1 and 2 are unilateral contacts `contact k g σ = k · max(σ − g, 0)`;
the reactions sum to the load `P`; the loading device keeps the drive `u = P + bh σ` (`bh = 1/2`).  Formation
requires `σ ≥ 0`.

## The summary (Section B)

`bsm b` is the **pooled reaction law of the members present, on the nonnegative settlement domain** (set to `0` off it):
`σ ↦ k₀ σ + Σ contact kᵢ gᵢ σ` for `σ ≥ 0`.  It is a function-valued static object derived from the member laws, not a
record of histories.  Parameter-level facts: a zero-gap contact contributes `k σ` on the domain (`contact_zero_gap`), so
zero-gap contacts merge with the linear bearing (`bsm_true_zero_gap`); positive-gap contacts keep their breakpoints.

* `bsm_balance`: a formed present has `σ ≥ 0` and `bsm b σ = P`.
* `bresp` (derived): same organization, drive and pooled law give the same settlement — `pool(σ) + bh σ = u` has at
  most one nonnegative solution because the pooled law is monotone (`bsm_mono`).
* `bsm_hupd`: admission adds the entrant's own contact law (`bupd`).

## Where information is and is not lost (`bearing_false_summary_faithful`, `bearing_false_zero_gap_loss`,
## `bearing_info_loss`, `bsm_std_pieces`)

* Before admission with a POSITIVE gap of member 1, the pooled law determines base stiffness and the contact datum
  (`bearing_false_summary_faithful`): the summary is faithful there.
* Before admission with a ZERO gap, the contact merges with the base: `(k₀, k₁) = (1, 1)` and `(3/2, 1/2)` both pool to
  `2σ` (`bearing_false_zero_gap_loss`) — loss already before admission.
* After admission the zero-gap entrant merges with the base (`bsm_true_zero_gap`); the positive-gap contact `(1,1)`
  keeps its breakpoint: the standard post-admission pooled law is `2σ` on `[0,1]` and `3σ − 1` from `1` on
  (`bsm_std_pieces`), a slope increase of `1` at `σ = 1` that every bearer with the same summary shares.
* **Post-admission loss with the FIXED entrant** (`bearing_fixed_entrant_loss`): the two zero-gap class bearers above,
  each admitted with the inherited fixed entrant `(1, 0)`, have the same post-admission pooled law (the theorem states
  the equality; on the domain it is `3σ`) and different base stiffness (`1` against `3/2`).  So in the bearing a
  post-admission loss of installed data survives even if the context's events are restricted to the fixed entrant — at
  the level of the summary and member parameters only: no formed presents, response-key equality or differing member
  reactions are constructed for this pair (contrast `bearing_info_loss`).

**Entrant disclosure.**  The witness of `bearing_info_loss` (and of the substitution start `bB` in
`ASIInterp.ResponseBoundaryBearingJoint`) is NOT of that kind: `bB` carries member-2 datum `(1/2, 0)`, an
`ini`-admissible but non-fixed entrant, exactly as the thermal witness does.  Those results live in the context's class
of `ini`-admissible entrants; at the fixed-entrant reading only the parameter-level `bearing_fixed_entrant_loss` is
available.

No normalized-curve obstruction arises here (contrast `thermal_curve_insufficient`): with the fixed loading-device gain
`bh`, the solved response `σ(u)` satisfies `pool(σ(u)) = u − bh σ(u)` and is onto `[0, ∞)`, so the response curve
determines the pooled law on the domain.  Contexts may read the whole response key, including the summary itself (here a
function); that is the selected class of boundary-reading contexts.

## Information loss (`bearing_info_loss`)

After admission, base stiffness `1` with contacts `(1,1)` and `(1,0)` (the standard data with the inherited entrant) and
base stiffness `3/2` with contacts `(1,1)` and `(1/2,0)` have the same pooled law `2σ + max(σ − 1, 0)` on `σ ≥ 0`.  At drive
`2` both settle at `4/5` under load `8/5`, but the member reactions are `(4/5, 0, 4/5)` and `(6/5, 0, 2/5)`.  The
positive-gap contact `(1,1)` is kept, so its kink (at `σ = 1`) remains a consequence of the summary.

## The poorer boundary (`bearing_present_only_fails`)

At drive `0` every class bearer settles at `0`; along the drive ramp `u = τ` on `[0,1]` the standard data reach
`σ = 2/3` and base stiffness `2` with contact `(1,1)` reaches `2/5`.  So *(organization, drive, settlement)* does not fit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ResponseBoundaryBearing

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput ASIMath.ResponseBoundary
open ASIInterp.BearingR ASIInterp.BearingTrace ASIInterp.BearingFeedback ASIInterp.TimedInputBearing
open ASIInterp.TimedInputCompositionBearing

noncomputable section

/-! ## The summary -/

/-- **The pooled reaction law on the nonnegative settlement domain.** -/
def bsm : OBearer spec → (ℝ → ℝ)
  | ⟨false, a⟩ => fun σ => if 0 ≤ σ then (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * σ +
      contact (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2 σ else 0
  | ⟨true, a⟩ => fun σ => if 0 ≤ σ then (a 0 (Opt3Spec.memb_true 0)).1 * σ +
      contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 σ +
      contact (a 2 (Opt3Spec.memb_true 2)).1 (a 2 (Opt3Spec.memb_true 2)).2 σ else 0

/-- **The admission update**: the entrant's contact law is added on the domain. -/
def bupd (f : ℝ → ℝ) (d : ℝ × ℝ) : ℝ → ℝ := fun σ => f σ + if 0 ≤ σ then contact d.1 d.2 σ else 0

theorem bsm_hupd (a : Asg spec.whole.St (spec.whole.mem false)) (d : ℝ × ℝ) :
    bsm ⟨true, spec.extend a d⟩ = bupd (bsm ⟨false, a⟩) d := by
  funext σ
  simp only [bsm, bupd, Opt3Spec.extend_zero, Opt3Spec.extend_one, Opt3Spec.extend_two]
  split_ifs <;> ring

/-- A zero-gap contact contributes linearly on the domain. -/
theorem contact_zero_gap (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : contact k 0 σ = k * σ := by
  unfold contact
  rw [sub_zero, max_eq_left hσ]

/-- **Parameter-level factoring**: with a zero-gap entrant the pooled law is the linear part `(k₀ + k₂) σ` plus the
member-1 contact. -/
theorem bsm_true_zero_gap (a : Asg spec.whole.St (spec.whole.mem true)) (h2 : (a 2 (Opt3Spec.memb_true 2)).2 = 0) :
    bsm ⟨true, a⟩ = fun σ => if 0 ≤ σ then ((a 0 (Opt3Spec.memb_true 0)).1 + (a 2 (Opt3Spec.memb_true 2)).1) * σ +
      contact (a 1 (Opt3Spec.memb_true 1)).1 (a 1 (Opt3Spec.memb_true 1)).2 σ else 0 := by
  funext σ
  simp only [bsm]
  split_ifs with hσ
  · rw [h2, contact_zero_gap _ hσ]
    ring
  · rfl

/-- **The balance through the summary**: a formed present has nonnegative settlement and `pool(σ) = P`. -/
theorem bsm_balance (p : OPres spec.whole) (hv : p.Valid) : 0 ≤ p.σ ∧ bsm p.bearer p.σ = p.x := by
  rcases p with ⟨G, x, a, σ, r⟩
  cases G
  · obtain ⟨⟨-, -, hσ⟩, -, hb⟩ := (chanOk_false a x σ).1 (bFun.chanOk_of_valid hv)
    refine ⟨hσ, ?_⟩
    show (if 0 ≤ σ then _ else _) = x
    rw [if_pos hσ]
    exact hb
  · obtain ⟨⟨-, -, hσ⟩, -, -, hb⟩ := (chanOk_true a x σ).1 (bFun.chanOk_of_valid hv)
    refine ⟨hσ, ?_⟩
    show (if 0 ≤ σ then _ else _) = x
    rw [if_pos hσ]
    exact hb

/-- **The pooled law is monotone on the domain** for class bearers. -/
theorem bsm_mono (b : OBearer spec) (hκ : κb b) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : bsm b s ≤ bsm b t := by
  obtain ⟨G, a⟩ := b
  obtain ⟨hk0, ⟨hk1, -⟩, hk2⟩ := hκ
  have ht : 0 ≤ t := le_trans hs hst
  cases G
  · simp only [bsm, if_pos hs, if_pos ht]
    have h0 : (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * s ≤ (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * t :=
      mul_le_mul_of_nonneg_left hst (by have : (1 : ℝ) ≤ _ := hk0; linarith)
    have h1 := contact_mono (g := (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2) hk1 hst
    linarith
  · simp only [bsm, if_pos hs, if_pos ht]
    have hk0' : (1 : ℝ) ≤ (a 0 (Opt3Spec.memb_true 0)).1 := hk0
    have h0 : (a 0 (Opt3Spec.memb_true 0)).1 * s ≤ (a 0 (Opt3Spec.memb_true 0)).1 * t :=
      mul_le_mul_of_nonneg_left hst (by linarith)
    have hk1' : 0 < (a 1 (Opt3Spec.memb_true 1)).1 := hk1
    have h1 := contact_mono (g := (a 1 (Opt3Spec.memb_true 1)).2) hk1' hst
    have h2 := contact_mono (g := (a 2 (Opt3Spec.memb_true 2)).2) (hk2 (Opt3Spec.memb_true 2)).1 hst
    linarith

theorem bFeed_u (p : OPres spec.whole) : bFeed.u p = p.x + bh * p.σ := rfl

theorem bFeed_sg (p : OPres spec.whole) : bFeed.sg p.chan = p.σ := rfl

/-- **The settlement is the unique nonnegative solution** of `pool(s) + bh s = u`. -/
theorem sigma_unique (p : OPres spec.whole) (hv : p.Valid) {b : OBearer spec} (hb : p.bearer = b) (hκ : κb b)
    {s : ℝ} (hs : 0 ≤ s) (hsol : bsm b s + bh * s = bFeed.u p) : p.σ = s := by
  obtain ⟨hσ, hbal⟩ := bsm_balance p hv
  rw [hb] at hbal
  rw [bFeed_u, ← hbal] at hsol
  have hbh : (0 : ℝ) < bh := bh_pos
  rcases lt_trichotomy p.σ s with h | h | h
  · have := bsm_mono b hκ hσ h.le
    nlinarith
  · exact h
  · have := bsm_mono b hκ hs h.le
    nlinarith

/-- **Response factorization, derived**: same organization, drive and pooled law give the same settlement. -/
theorem bresp (p q : OPres spec.whole) (hp : p.Valid) (hq : q.Valid) (hκp : bFeed.κ p.bearer)
    (hκq : bFeed.κ q.bearer) (_hG : p.G = q.G) (hu : bFeed.u p = bFeed.u q) (hsm : bsm p.bearer = bsm q.bearer) :
    bFeed.sg p.chan = bFeed.sg q.chan := by
  rw [bFeed_sg, bFeed_sg]
  obtain ⟨hσq, hbq⟩ := bsm_balance q hq
  refine sigma_unique p hp rfl hκp hσq ?_
  rw [hsm, hbq, hu, bFeed_u]

/-- The class admits every admissible entrant (positive stiffness, gap `0`). -/
theorem bhentD (a : Asg spec.whole.St (spec.whole.mem false)) (d : ℝ × ℝ) (h : κb ⟨false, a⟩) (hd : ini d) :
    κb ⟨true, spec.extend a d⟩ := by
  obtain ⟨hk0, ⟨hk1, hg1⟩, _⟩ := h
  refine ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · simpa [Opt3Spec.extend] using hk0
  · simpa [Opt3Spec.extend] using hk1
  · simpa [Opt3Spec.extend] using hg1
  · simpa [Opt3Spec.extend] using hd.1
  · simp [Opt3Spec.extend, hd.2]

/-- **The bearing response summary.** -/
def bR : RSum bFeed where
  E := ℝ → ℝ
  sm := bsm
  upd := bupd
  hupd := bsm_hupd
  hentD := bhentD
  resp := bresp


/-! ## Where the summary is faithful, and where it loses information -/

/-- **Before admission with a positive gap the pooled law is faithful**: equal pooled laws of two class bearers of
organization `false` whose contact gaps are positive force equal base stiffness and equal contact datum. -/
theorem bearing_false_summary_faithful (a a' : Asg spec.whole.St (spec.whole.mem false)) (hκ : κb ⟨false, a⟩)
    (hκ' : κb ⟨false, a'⟩) (hg : 0 < (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2)
    (hg' : 0 < (a' 1 (Or.inl Opt3Spec.fin3_ne_12)).2) (h : bsm ⟨false, a⟩ = bsm ⟨false, a'⟩) :
    (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 = (a' 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧
      a 1 (Or.inl Opt3Spec.fin3_ne_12) = a' 1 (Or.inl Opt3Spec.fin3_ne_12) := by
  set k0 := (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1
  set k0' := (a' 0 (Or.inl Opt3Spec.fin3_ne_02)).1
  set k1 := (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1
  set k1' := (a' 1 (Or.inl Opt3Spec.fin3_ne_12)).1
  set g1 := (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2
  set g1' := (a' 1 (Or.inl Opt3Spec.fin3_ne_12)).2
  have hk1 : 0 < k1 := hκ.2.1.1
  have hk1' : 0 < k1' := hκ'.2.1.1
  have hh : ∀ σ, 0 ≤ σ → k0 * σ + k1 * max (σ - g1) 0 = k0' * σ + k1' * max (σ - g1') 0 := by
    intro σ hσ
    have := congrFun h σ
    simpa [bsm, hσ, contact] using this
  -- below both gaps the law is linear: base stiffness agrees
  have hm : 0 < min g1 g1' := lt_min hg hg'
  have e0 := hh (min g1 g1') hm.le
  rw [max_eq_right (by linarith [min_le_left g1 g1']), max_eq_right (by linarith [min_le_right g1 g1'])] at e0
  have hk0 : k0 = k0' := by
    have : (k0 - k0') * min g1 g1' = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  -- the contact laws agree for every nonnegative settlement: gaps agree, then stiffnesses
  have hc : ∀ σ, 0 ≤ σ → k1 * max (σ - g1) 0 = k1' * max (σ - g1') 0 := fun σ hσ => by
    have := hh σ hσ; rw [hk0] at this; linarith
  have hgg : g1 = g1' := by
    rcases lt_trichotomy g1 g1' with hlt | heq | hgt
    · have := hc g1' hg'.le
      simp only [sub_self, max_self, mul_zero] at this
      rw [max_eq_left (by linarith)] at this
      exact absurd this (ne_of_gt (mul_pos hk1 (by linarith)))
    · exact heq
    · have := hc g1 hg.le
      simp only [sub_self, max_self, mul_zero] at this
      rw [max_eq_left (by linarith)] at this
      exact absurd this.symm (ne_of_gt (mul_pos hk1' (by linarith)))
  have hkk : k1 = k1' := by
    have := hc (g1 + 1) (by linarith)
    rw [← hgg, show g1 + 1 - g1 = 1 by ring, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at this
    linarith
  exact ⟨hk0, Prod.ext hkk hgg⟩

/-- Base `1` with zero-gap contact `(1, 0)`; and base `3/2` with zero-gap contact `(1/2, 0)`. -/
def datZ1 : Fin 3 → ℝ × ℝ := fun _ => (1, 0)

def datZ2 : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (3 / 2, 0) else if b = 1 then (1 / 2, 0) else (1, 0)

/-- **Before admission with a zero gap the summary already loses information**: both class bearers pool to `2σ`, but
their base stiffnesses differ. -/
theorem bearing_false_zero_gap_loss :
    κb ⟨false, fun b _ => datZ1 b⟩ ∧ κb ⟨false, fun b _ => datZ2 b⟩ ∧
      bsm ⟨false, fun b _ => datZ1 b⟩ = bsm ⟨false, fun b _ => datZ2 b⟩ ∧ datZ1 0 ≠ datZ2 0 := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, fun h => absurd h spec.not_mem_false_two⟩,
    ⟨?_, ⟨?_, ?_⟩, fun h => absurd h spec.not_mem_false_two⟩, ?_, ?_⟩
  · show (1 : ℝ) ≤ (datZ1 0).1; simp [datZ1]
  · show (0 : ℝ) < (datZ1 1).1; simp [datZ1]
  · show (0 : ℝ) ≤ (datZ1 1).2; simp [datZ1]
  · show (1 : ℝ) ≤ (datZ2 0).1; simp [datZ2]; norm_num
  · show (0 : ℝ) < (datZ2 1).1; simp [datZ2]
  · show (0 : ℝ) ≤ (datZ2 1).2; simp [datZ2]
  · funext σ
    by_cases hσ : 0 ≤ σ
    · simp only [bsm, contact, if_pos hσ]
      norm_num [datZ1, datZ2]
      rw [max_eq_left hσ]
      ring
    · simp only [bsm, if_neg hσ]
  · simp [datZ1, datZ2]
    norm_num

/-- **Post-admission loss with the fixed entrant.**  The zero-gap class bearers `datZ1`, `datZ2` (base stiffness `1`
and `3/2`), each admitted with the inherited fixed entrant `(1, 0)`, have the same post-admission pooled law. -/
theorem bearing_fixed_entrant_loss :
    κb ⟨false, fun b _ => datZ1 b⟩ ∧ κb ⟨false, fun b _ => datZ2 b⟩ ∧
      bsm ⟨true, spec.extend (fun b _ => datZ1 b) ((1 : ℝ), (0 : ℝ))⟩ =
        bsm ⟨true, spec.extend (fun b _ => datZ2 b) ((1 : ℝ), (0 : ℝ))⟩ ∧ datZ1 0 ≠ datZ2 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := bearing_false_zero_gap_loss
  refine ⟨h1, h2, ?_, h4⟩
  rw [bsm_hupd, bsm_hupd, h3]

/-- **The positive-gap contact keeps its breakpoint in the post-admission summary**: the standard post-admission pooled
law is `2σ` on `[0, 1]` and `3σ − 1` from `1` on. -/
theorem bsm_std_pieces :
    (∀ σ, 0 ≤ σ → σ ≤ 1 → bsm ⟨true, fun b _ => dat b⟩ σ = 2 * σ) ∧
      (∀ σ, 1 ≤ σ → bsm ⟨true, fun b _ => dat b⟩ σ = 3 * σ - 1) := by
  constructor
  · intro σ h0 h1
    simp only [bsm, dat, contact, if_pos h0]
    norm_num
    rw [max_eq_right (by linarith), max_eq_left h0]
    ring
  · intro σ h1
    have h0 : 0 ≤ σ := by linarith
    simp only [bsm, dat, contact, if_pos h0]
    norm_num
    rw [max_eq_left (by linarith), max_eq_left h0]
    ring

/-! ## Genuine information loss after admission -/

/-- Base stiffness `3/2`, contacts `(1, 1)` and `(1/2, 0)`. -/
def datL : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (3 / 2, 0) else if b = 1 then (1, 1) else (1 / 2, 0)

theorem κb_datL (G : Bool) : κb ⟨G, fun b _ => datL b⟩ := by
  refine ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [datL] <;> norm_num

/-- Standard data (member 2 admitted with `(1, 0)`) at drive `2`: settlement `4/5`, load `8/5`, reactions
`(4/5, 0, 4/5)`. -/
def bA : OPres spec.whole := spec.pres true dat (8 / 5) (4 / 5) (fun b => if b = 1 then 0 else 4 / 5)

/-- Other data at drive `2`: settlement `4/5`, load `8/5`, reactions `(6/5, 0, 2/5)`. -/
def bB : OPres spec.whole :=
  spec.pres true datL (8 / 5) (4 / 5) (fun b => if b = 0 then 6 / 5 else if b = 1 then 0 else 2 / 5)

theorem bA_formed : bFeed.ctx.Φ bA := by
  refine ⟨?_, κb_dat true, ?_⟩
  · show OPres.Valid _
    unfold bA
    rw [Opt3Spec.valid_true_iff]
    simp [spec, dat]
    norm_num
  · show (0 : ℝ) ≤ 8 / 5 + bh * (4 / 5)
    unfold bh; norm_num

theorem bB_formed : bFeed.ctx.Φ bB := by
  refine ⟨?_, κb_datL true, ?_⟩
  · show OPres.Valid _
    unfold bB
    rw [Opt3Spec.valid_true_iff]
    simp [spec, datL]
    norm_num
  · show (0 : ℝ) ≤ 8 / 5 + bh * (4 / 5)
    unfold bh; norm_num

/-- The two post-admission bearers have the same pooled law on the domain (`2σ + max(σ − 1, 0)`). -/
theorem bsm_A_eq_B : bsm ⟨true, fun b _ => dat b⟩ = bsm ⟨true, fun b _ => datL b⟩ := by
  rw [bsm_true_zero_gap _ (by simp [dat]), bsm_true_zero_gap _ (by simp [datL])]
  funext σ
  simp only [dat, datL]
  norm_num

/-- **Genuine information loss of the response interface (post-admission class).**  Two formed presents of the
context with the SAME response key — organization, drive `2`, pooled law, settlement `4/5` — whose base stiffness differs
(`1` against `3/2`) and whose base reaction differs (`4/5` against `6/5`); the positive-gap contact `(1,1)` is the same
in both. -/
theorem bearing_info_loss :
    bFeed.ctx.Φ bA ∧ bFeed.ctx.Φ bB ∧ bR.key bA = bR.key bB ∧
      bA.a 0 (Opt3Spec.memb_true 0) ≠ bB.a 0 (Opt3Spec.memb_true 0) ∧
      bA.r 0 (Opt3Spec.memb_true 0) ≠ bB.r 0 (Opt3Spec.memb_true 0) ∧
      bA.a 1 (Opt3Spec.memb_true 1) = bB.a 1 (Opt3Spec.memb_true 1) := by
  refine ⟨bA_formed, bB_formed, ?_, ?_, ?_, ?_⟩
  · show ((bFeed.key bA, bsm bA.bearer), bFeed.sg bA.chan) = ((bFeed.key bB, bsm bB.bearer), bFeed.sg bB.chan)
    have hs : bsm bA.bearer = bsm bB.bearer := bsm_A_eq_B
    rw [hs]
    rfl
  · show dat 0 ≠ datL 0
    simp [dat, datL]
    norm_num
  · show (if (0 : Fin 3) = 1 then (0 : ℝ) else 4 / 5) ≠ (if (0 : Fin 3) = 0 then 6 / 5 else if (0 : Fin 3) = 1 then 0 else 2 / 5)
    norm_num
  · show dat 1 = datL 1
    simp [dat, datL]

/-! ## The present-only boundary does not fit -/

/-- The present-only boundary: organization, drive, settlement. -/
abbrev presKey (p : OPres spec.whole) : (Bool × ℝ) × ℝ := (bFeed.key p, bFeed.sg p.chan)

/-- Base stiffness `2`, contact `(1, 1)`. -/
def datK : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (2, 0) else if b = 1 then (1, 1) else (1, 0)

theorem κb_datK (G : Bool) : κb ⟨G, fun b _ => datK b⟩ := by
  refine ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [datK] <;> norm_num

def b0 : OPres spec.whole := spec.pres false dat 0 0 (fun _ => 0)

def b1 : OPres spec.whole := spec.pres false datK 0 0 (fun _ => 0)

theorem b0_formed : bFeed.ctx.Φ b0 := by
  refine ⟨?_, κb_dat false, ?_⟩
  · show OPres.Valid _
    unfold b0
    rw [Opt3Spec.valid_false_iff]
    simp [spec, dat]
  · show (0 : ℝ) ≤ 0 + bh * 0
    norm_num

theorem b1_formed : bFeed.ctx.Φ b1 := by
  refine ⟨?_, κb_datK false, ?_⟩
  · show OPres.Valid _
    unfold b1
    rw [Opt3Spec.valid_false_iff]
    simp [spec, datK]
  · show (0 : ℝ) ≤ 0 + bh * 0
    norm_num

/-- **The present-only boundary cannot carry continuation.**  `b0` (standard data) and `b1` (base stiffness `2`)
have the same organization, drive `0` and settlement `0`; along the drive ramp `u = τ` on `[0, 1]` they reach the
settlements `2/3` and `2/5`.  The response interface separates them by the pooled law. -/
theorem bearing_present_only_fails : ¬ SegFit bFeed.ctx presKey ∧ bR.key b0 ≠ bR.key b1 := by
  constructor
  · intro hs
    obtain ⟨p, hp, hpa, hpb⟩ := exists_seg_from (S := bFeed) b0_formed (a := 0) (c := 1) (by norm_num)
      (fun τ => τ) (by show (0 : ℝ) = 0 + bh * 0; norm_num) (fun τ h1 _ => show (0 : ℝ) ≤ τ from h1)
      (fun s τ hs hst ht => by
        show (1 / 4 : ℝ) * (τ - s) ≤ τ - s ∧ τ - s ≤ 1 * (τ - s)
        constructor <;> linarith)
    have hk : presKey b1 = presKey (p 0) := by
      rw [hpa]
      rfl
    obtain ⟨p', hp', hp'a, hag⟩ := hs (by norm_num : (0 : ℝ) ≤ 1) hp b1 b1_formed hk
    have h1 := hag 1 (by norm_num) (le_refl 1)
    have hu' : bFeed.u (p' 1) = bFeed.u (p 1) := congrArg (fun k => k.1.2) h1
    have hσ' : (p' 1).σ = (p 1).σ := congrArg Prod.snd h1
    have hu1 : bFeed.u (p 1) = 1 := (hpb 1 (by norm_num) (le_refl 1)).2
    have hb1 : (p 1).bearer = ⟨false, fun b _ => dat b⟩ := by
      rw [(hpb 1 (by norm_num) (le_refl 1)).1]; rfl
    have hb1' : (p' 1).bearer = ⟨false, fun b _ => datK b⟩ := by
      rw [ctx_bearer hp' 1 (by norm_num) (le_refl 1), hp'a]; rfl
    have e1 : (p 1).σ = 2 / 3 := by
      refine sigma_unique (p 1) (bFeed.ctx.formed hp 1 (by norm_num) (le_refl 1)).1 hb1 (κb_dat false)
        (by norm_num) ?_
      rw [hu1]
      simp only [bsm, dat, contact, bh]
      norm_num
    have e2 : (p' 1).σ = 2 / 5 := by
      refine sigma_unique (p' 1) (bFeed.ctx.formed hp' 1 (by norm_num) (le_refl 1)).1 hb1' (κb_datK false)
        (by norm_num) ?_
      rw [hu', hu1]
      simp only [bsm, datK, contact, bh]
      norm_num
    rw [hσ', e1] at e2
    norm_num at e2
  · intro h
    have := congrFun (congrArg (fun k : ((Bool × ℝ) × (ℝ → ℝ)) × ℝ => k.1.2) h) 1
    simp only [RSum.key, bR, bsm, b0, b1, Opt3Spec.pres, OPres.bearer, dat, datK, contact] at this
    norm_num at this

end

end ASIInterp.ResponseBoundaryBearing
