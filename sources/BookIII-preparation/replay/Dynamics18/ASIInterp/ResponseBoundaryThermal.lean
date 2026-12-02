import ASIMath.ResponseBoundary.Summary
import ASIInterp.TimedInputCompositionThermal

/-!
# ASIInterp.ResponseBoundaryThermal — the thermal response interface: driver gain, total conductance, weighted sum

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Section B (thermal instance).  Uses the interpreted laws of `ASIInterp.ThermalR`/`ThermalTrace` and the
reference-adapter setup `rS` of `ASIInterp.TimedInputCompositionThermal` without change.

## Interpretation (supplied premises; quasi-static conduction; no actual-house warrant)

Path `i` with datum `(gᵢ, Tᵢ)` (conductance, far-end temperature) carries the flow `gᵢ (Tᵢ − σ)` into the interface,
path 0 the flow `g₀ (x − σ)` from the hot end `x` (the driver of the reference adapter).  The balance (flows sum to
zero) gives, for the members present,

  `(Σ gᵢ) σ = g₀ x + Σ_{i≠0} gᵢ Tᵢ`   (`tsm_balance`).

## The summary (Section B)

`tsm b = (g₀, Σ gᵢ, Σ_{i≠0} gᵢ Tᵢ)` — driver gain, total conductance, weighted fixed-end sum — computed from the
installed data of the members present.  It is an effective static law of the whole: by the balance, a formed present's
interface temperature is `(g₀ x + W)/G` (`tresp`, derived from the member laws, not assumed).  Admission of a path with
datum `(g, T)` updates it by `tupd (g₀, G, W) (g, T) = (g₀, G + g, W + g T)` (`tsm_hupd`) — the entrant's own law is
added.  `tR : RSum rS` packages these with the class closure `thentD`.

## What is lost, and where (`thermal_info_loss`, `thermal_false_summary_faithful`, `thermal_fixed_entrant_faithful`,
## `thermal_lossy_reachable`)

After admission the summary forgets how conductance and fixed-end weight are distributed over paths 1 and 2:
installed data `(1,1,1)` and `(1, 3/2, 1/2)` (all far ends `0`) both give `(1, 3, 0)`.  At hot end `6` both have interface
temperature `2`, but the member flows are `(4, −2, −2)` and `(4, −3, −1)` — a genuine physical distinction (installed
conductance and heat flow of path 1) that the response interface does not keep.  Before admission the summary is
faithful except for the far-end field of path 0, which enters no flow or balance (only its sign is constrained by the
member domain and the class): the loss is a property of the post-admission class, not of every organization.

**Disclosure: the thermal loss lives in the context's class of `ini`-admissible entrants.**  The inherited adapter
constructs its admissions with the fixed entrant `e = (1, 0)`, but the context's events admit ANY entrant with
`ini` (positive conductance, far end `0`).  With ANY common entrant `e` — in particular the fixed `(1, 0)` — equal
post-admission summaries force the same path-0 conductance and path-1 datum (`thermal_fixed_entrant_faithful`): the
post-admission loss above needs entrants of different conductance.  The lossy witness is nevertheless an actual
post-admission present of the context: `pB` is reached by an actual admission event of `rS.ctx` from a formed class
present, with entrant `(1/2, 0)` (`thermal_lossy_reachable`).  This matches the Governor's source navigation
(`SOURCE_NAVIGATION.md`), which notes that lossy starts need not be reachable by the fixed entrant from identical
bearers.  If "fixed entrant" in the selected class is read as restricting the CONTEXT's events to `e`, the thermal
post-admission loss is not available at that reading; the bearing has a post-admission loss at that reading through
zero-gap merging, proved at the level of summary and member parameters only
(`ASIInterp.ResponseBoundaryBearing.bearing_fixed_entrant_loss`; no formed-present witness), while its main witness
`bearing_info_loss` also uses a non-fixed entrant.  That reading is a scoped choice for the Governor.

## Why a normalized response curve is not enough for the operation (`thermal_curve_insufficient`)

Before admission the bearers `(g₀, g₁) = (1/2, 3/2)` and `(1, 3)` (far ends `0`) have the SAME response curve
`σ = x/4` at every hot end.  After admitting the SAME fixed entrant `(1, 0)` their responses are `x/6` and `x/5`.  The
update needs the total conductance, which the normalized curve `(g₀/G, W/G)` does not determine.  The summary keeps it.

## The poorer boundary (`thermal_present_only_fails`)

The present-only boundary *(organization, hot end, interface temperature)* does not fit the context: at hot end `0`
the standard data and the data of `xC` both have interface temperature `0`; along the same hot-end ramp `0 → 2` the
interface temperatures become `1` and `1/2`.  A current response value and a constitutive response law are different
information.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ResponseBoundaryThermal

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput ASIMath.ResponseBoundary
open ASIInterp.ThermalR ASIInterp.ThermalTrace ASIInterp.TimedInputCompositionThermal

noncomputable section

/-! ## The summary -/

/-- **The thermal effective summary**: driver gain, total conductance, weighted fixed-end sum. -/
def tsm : OBearer spec → ℝ × ℝ × ℝ
  | ⟨false, a⟩ => ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1,
      (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1,
      (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2)
  | ⟨true, a⟩ => ((a 0 (Opt3Spec.memb_true 0)).1,
      (a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 + (a 2 (Opt3Spec.memb_true 2)).1,
      (a 1 (Opt3Spec.memb_true 1)).1 * (a 1 (Opt3Spec.memb_true 1)).2 +
        (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2)

/-- **The admission update**: the entrant's conductance and weighted far end are added. -/
def tupd (e : ℝ × ℝ × ℝ) (d : ℝ × ℝ) : ℝ × ℝ × ℝ := (e.1, e.2.1 + d.1, e.2.2 + d.1 * d.2)

theorem tsm_hupd (a : Asg spec.whole.St (spec.whole.mem false)) (d : ℝ × ℝ) :
    tsm ⟨true, spec.extend a d⟩ = tupd (tsm ⟨false, a⟩) d := by
  simp only [tsm, tupd, Opt3Spec.extend]
  simp

/-- **The balance, read through the summary**: `G σ = g₀ x + W` for every formed present. -/
theorem tsm_balance (p : OPres spec.whole) (hv : p.Valid) :
    (tsm p.bearer).2.1 * p.σ = (tsm p.bearer).1 * p.x + (tsm p.bearer).2.2 := by
  rcases p with ⟨G, x, a, σ, r⟩
  cases G
  · have h := ((chanOk_false a x σ).1 (tFun.chanOk_of_valid hv)).2.2
    show ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1) * σ =
      (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x +
        (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2
    have h' := h
    ring_nf at h' ⊢
    linarith
  · have h := ((chanOk_true a x σ).1 (tFun.chanOk_of_valid hv)).2.2.2
    show ((a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 + (a 2 (Opt3Spec.memb_true 2)).1) * σ =
      (a 0 (Opt3Spec.memb_true 0)).1 * x + ((a 1 (Opt3Spec.memb_true 1)).1 * (a 1 (Opt3Spec.memb_true 1)).2 +
        (a 2 (Opt3Spec.memb_true 2)).1 * (a 2 (Opt3Spec.memb_true 2)).2)
    have h' := h
    ring_nf at h' ⊢
    linarith

/-- In the class the total conductance is positive. -/
theorem tsm_pos (b : OBearer spec) (hκ : κt b) : 0 < (tsm b).2.1 := by
  obtain ⟨G, a⟩ := b
  obtain ⟨⟨hg0, -, -⟩, ⟨hg1, -, -⟩, hk2⟩ := hκ
  cases G
  · show 0 < (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1
    exact add_pos hg0 hg1
  · have hg2 := (hk2 (Opt3Spec.memb_true 2)).1
    show 0 < (a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 + (a 2 (Opt3Spec.memb_true 2)).1
    have h0 : 0 < (a 0 (Opt3Spec.memb_true 0)).1 := hg0
    have h1 : 0 < (a 1 (Opt3Spec.memb_true 1)).1 := hg1
    linarith

/-- **The response is determined by the summary and the hot end** (derived from the balance). -/
theorem sigma_of_tsm (p : OPres spec.whole) (hv : p.Valid) (hκ : κt p.bearer) :
    p.σ = ((tsm p.bearer).1 * p.x + (tsm p.bearer).2.2) / (tsm p.bearer).2.1 := by
  rw [eq_div_iff (tsm_pos _ hκ).ne', mul_comm]
  exact tsm_balance p hv

theorem rS_u (p : OPres spec.whole) : rS.u p = p.x := rfl

theorem rS_sg (p : OPres spec.whole) : rS.sg p.chan = p.σ := rfl

/-- **Response factorization, derived**: same organization, hot end and summary give the same interface temperature. -/
theorem tresp (p q : OPres spec.whole) (hp : p.Valid) (hq : q.Valid) (hκp : rS.κ p.bearer) (hκq : rS.κ q.bearer)
    (_hG : p.G = q.G) (hu : rS.u p = rS.u q) (hsm : tsm p.bearer = tsm q.bearer) :
    rS.sg p.chan = rS.sg q.chan := by
  rw [rS_sg, rS_sg, sigma_of_tsm p hp hκp, sigma_of_tsm q hq hκq, hsm]
  rw [rS_u, rS_u] at hu
  rw [hu]

/-- The class admits every admissible entrant (positive conductance, far end `0`). -/
theorem thentD (a : Asg spec.whole.St (spec.whole.mem false)) (d : ℝ × ℝ) (h : κt ⟨false, a⟩) (hd : ini d) :
    κt ⟨true, spec.extend a d⟩ := by
  obtain ⟨⟨hg0, hg0', he0⟩, ⟨hg1, he1, hsum⟩, _⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · simpa [Opt3Spec.extend] using hg0
  · simpa [Opt3Spec.extend] using hg0'
  · simpa [Opt3Spec.extend] using he0
  · simpa [Opt3Spec.extend] using hg1
  · simpa [Opt3Spec.extend] using he1
  · simpa [Opt3Spec.extend] using hsum
  · simpa [Opt3Spec.extend] using hd.1
  · simp [Opt3Spec.extend, hd.2]

/-- **The thermal response summary.** -/
def tR : RSum rS where
  E := ℝ × ℝ × ℝ
  sm := tsm
  upd := tupd
  hupd := tsm_hupd
  hentD := thentD
  resp := tresp

/-! ## Genuine information loss after admission -/

/-- Installed data `(1, 3/2, 1/2)` with far ends `0`. -/
def datB : Fin 3 → ℝ × ℝ := fun b => if b = 1 then (3 / 2, 0) else if b = 2 then (1 / 2, 0) else (1, 0)

/-- Standard data, path 2 admitted, hot end `6`: interface temperature `2`, flows `(4, −2, −2)`. -/
def pA : OPres spec.whole := spec.pres true dat1 6 2 (fun b => if b = 0 then 4 else -2)

/-- Other data, hot end `6`: interface temperature `2`, flows `(4, −3, −1)`. -/
def pB : OPres spec.whole := spec.pres true datB 6 2 (fun b => if b = 0 then 4 else if b = 1 then -3 else -1)

theorem pA_formed : rS.ctx.Φ pA := by
  refine ⟨?_, κt_dat1 true⟩
  show OPres.Valid _
  unfold pA
  rw [Opt3Spec.valid_true_iff]
  simp [spec, dat1]
  norm_num

theorem κt_datB (G : Bool) : κt ⟨G, fun b _ => datB b⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [datB] <;> norm_num

theorem pB_formed : rS.ctx.Φ pB := by
  refine ⟨?_, κt_datB true⟩
  show OPres.Valid _
  unfold pB
  rw [Opt3Spec.valid_true_iff]
  simp [spec, datB]
  norm_num

/-- **Genuine information loss of the response interface (post-admission class).**  Two formed presents of the
context with the SAME response key — organization, hot end, summary `(1, 3, 0)`, interface temperature `2` — whose
installed conductance of path 1 differs (`1` against `3/2`) and whose heat flow on path 1 differs (`−2` against
`−3`). -/
theorem thermal_info_loss :
    rS.ctx.Φ pA ∧ rS.ctx.Φ pB ∧ tR.key pA = tR.key pB ∧
      pA.a 1 (Opt3Spec.memb_true 1) ≠ pB.a 1 (Opt3Spec.memb_true 1) ∧
      pA.r 1 (Opt3Spec.memb_true 1) ≠ pB.r 1 (Opt3Spec.memb_true 1) := by
  refine ⟨pA_formed, pB_formed, ?_, ?_, ?_⟩
  · show ((rS.key pA, tsm pA.bearer), rS.sg pA.chan) = ((rS.key pB, tsm pB.bearer), rS.sg pB.chan)
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show tsm ⟨true, fun b _ => dat1 b⟩ = tsm ⟨true, fun b _ => datB b⟩
    simp only [tsm, dat1, datB]
    norm_num
  · show dat1 1 ≠ datB 1
    simp [dat1, datB]
    norm_num
  · show (-2 : ℝ) ≠ (if (1 : Fin 3) = 0 then 4 else if (1 : Fin 3) = 1 then -3 else -1)
    norm_num

/-- **Before admission the summary is faithful except for path 0's far-end field.**  Two class bearers of organization
`false` with the same summary have the same path-0 conductance and the same path-1 datum; only path 0's far-end field —
which enters no flow or balance, only a sign condition of the member domain and class — may differ. -/
theorem thermal_false_summary_faithful (a a' : Asg spec.whole.St (spec.whole.mem false)) (hκ : κt ⟨false, a⟩)
    (h : tsm ⟨false, a⟩ = tsm ⟨false, a'⟩) :
    (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 = (a' 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧
      a 1 (Or.inl Opt3Spec.fin3_ne_12) = a' 1 (Or.inl Opt3Spec.fin3_ne_12) := by
  simp only [tsm, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hg1 : (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 = (a' 1 (Or.inl Opt3Spec.fin3_ne_12)).1 := by linarith
  have hpos : 0 < (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 := hκ.2.1.1
  refine ⟨h0, Prod.ext hg1 ?_⟩
  rw [← hg1] at h2
  exact mul_left_cancel₀ hpos.ne' h2


/-- **With a common entrant (in particular the fixed `(1, 0)`) the post-admission summary loses no more than before
admission.** -/
theorem thermal_fixed_entrant_faithful (a a' : Asg spec.whole.St (spec.whole.mem false)) (hκ : κt ⟨false, a⟩)
    (e : ℝ × ℝ) (h : tsm ⟨true, spec.extend a e⟩ = tsm ⟨true, spec.extend a' e⟩) :
    (a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 = (a' 0 (Or.inl Opt3Spec.fin3_ne_02)).1 ∧
      a 1 (Or.inl Opt3Spec.fin3_ne_12) = a' 1 (Or.inl Opt3Spec.fin3_ne_12) := by
  rw [tsm_hupd, tsm_hupd] at h
  simp only [tupd, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact thermal_false_summary_faithful a a' hκ (Prod.ext h1 (Prod.ext (by linarith) (by linarith)))

theorem extend_datB : spec.extend (fun b _ => datB b) ((1 / 2 : ℝ), (0 : ℝ)) = fun b _ => datB b := by
  funext b hb
  unfold Opt3Spec.extend
  split_ifs with h0 h1
  · subst h0; rfl
  · subst h1; rfl
  · have h2 : b = 2 := Opt3Spec.fin3_cases (fun b => ¬b = 0 → ¬b = 1 → b = 2)
      (fun h _ => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => rfl) b h0 h1
    subst h2
    simp [datB]

/-- Pre-admission present with installed data `(1, 3/2)` at hot end `6` (interface `12/5`). -/
def xB : OPres spec.whole := spec.pres false datB 6 (12 / 5) (fun b => if b = 0 then 18 / 5 else -(18 / 5))

theorem xB_formed : rS.ctx.Φ xB := by
  refine ⟨?_, κt_datB false⟩
  show OPres.Valid _
  unfold xB
  rw [Opt3Spec.valid_false_iff]
  simp [spec, datB]
  norm_num

/-- **The lossy post-admission witness is an actual admitted present of the context**: an admission event of `rS.ctx`
from the formed class present `xB` (data `(1, 3/2)`, hot end `6`) with the `ini`-admissible entrant `(1/2, 0)` reaches
exactly `pB`. -/
theorem thermal_lossy_reachable : rS.ctx.Φ xB ∧ rS.ctx.E xB pB := by
  obtain ⟨y, hE, hb, hu⟩ := exists_admit_with tR xB_formed (fun b _ => datB b) rfl
    (show ini ((1 / 2 : ℝ), (0 : ℝ)) by simp [ini])
  have hy : y = pB := by
    refine rS.ctx_determined pB_formed (rS.ctx.ev_valid hE).2 (Prod.ext ?_ ?_)
    · show y.bearer = pB.bearer
      rw [hb, extend_datB]; rfl
    · show rS.u y = rS.u pB
      rw [hu]; rfl
  rw [hy] at hE
  exact ⟨xB_formed, hE⟩

/-! ## The normalized response curve is insufficient for the admission update -/

/-- Installed data `(1/2, 3/2)` (far ends `0`) before admission. -/
def datH : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (1 / 2, 0) else if b = 1 then (3 / 2, 0) else (1, 0)

theorem κt_datH (G : Bool) : κt ⟨G, fun b _ => datH b⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> simp [datH] <;> norm_num

theorem sigma_bearer {p : OPres spec.whole} (hv : p.Valid) {b : OBearer spec} (hb : p.bearer = b) (hκ : κt b) :
    p.σ = ((tsm b).1 * p.x + (tsm b).2.2) / (tsm b).2.1 := by
  have := sigma_of_tsm p hv (by rw [hb]; exact hκ)
  rwa [hb] at this

/-- **A response curve does not determine the operation.**  Before admission the bearers `datH` and `datC` (of `xC`)
are in the class and have the SAME response at every hot end (`σ = x/4`); after attaching the SAME fixed entrant
`(1, 0)` their responses at every positive hot end differ (`x/6` against `x/5`).  The admission update reads the total
conductance (`2` against `4`), not the normalized curve. -/
theorem thermal_curve_insufficient :
    κt ⟨false, fun b _ => datH b⟩ ∧ κt xC.bearer ∧
      (∀ p q : OPres spec.whole, p.Valid → q.Valid → p.bearer = ⟨false, fun b _ => datH b⟩ →
        q.bearer = xC.bearer → p.x = q.x → p.σ = q.σ) ∧
      tsm ⟨false, fun b _ => datH b⟩ ≠ tsm xC.bearer ∧
      (∀ p q : OPres spec.whole, p.Valid → q.Valid →
        p.bearer = ⟨true, spec.extend (fun b _ => datH b) ((1 : ℝ), (0 : ℝ))⟩ →
        q.bearer = ⟨true, spec.extend (fun b _ => datC b) ((1 : ℝ), (0 : ℝ))⟩ → p.x = q.x → 0 < p.x → p.σ ≠ q.σ) := by
  refine ⟨κt_datH false, κt_datC, ?_, ?_, ?_⟩
  · intro p q hp hq hbp hbq hx
    rw [sigma_bearer hp hbp (κt_datH false), sigma_C q hq hbq, hx]
    simp only [tsm, datH]
    norm_num
    ring
  · simp only [tsm, xC, Opt3Spec.pres, OPres.bearer, datH, datC]
    norm_num
  · intro p q hp hq hbp hbq hx hpos
    have hκp : κt ⟨true, spec.extend (fun b _ => datH b) ((1 : ℝ), (0 : ℝ))⟩ :=
      thentD _ _ (κt_datH false) (by simp [ini])
    have hκq : κt ⟨true, spec.extend (fun b _ => datC b) ((1 : ℝ), (0 : ℝ))⟩ :=
      thentD _ _ κt_datC (by simp [ini])
    rw [sigma_bearer hp hbp hκp, sigma_bearer hq hbq hκq, hx]
    simp only [tsm, Opt3Spec.extend, datH, datC]
    norm_num
    intro h
    have : q.x / 6 = q.x / 5 := by linarith
    have : q.x = 0 := by linarith
    linarith

/-! ## The present-only boundary does not fit -/

/-- The present-only boundary: organization, hot end, interface temperature. -/
abbrev presKey (p : OPres spec.whole) : (Bool × ℝ) × ℝ := (rS.key p, rS.sg p.chan)

/-- Standard data at hot end `0`. -/
def q0 : OPres spec.whole := spec.pres false dat1 0 0 (fun _ => 0)

/-- The data of `xC` at hot end `0`. -/
def q1 : OPres spec.whole := spec.pres false datC 0 0 (fun _ => 0)

theorem q0_formed : rS.ctx.Φ q0 := by
  refine ⟨?_, κt_dat1 false⟩
  show OPres.Valid _
  unfold q0
  rw [Opt3Spec.valid_false_iff]
  simp [spec, dat1]

theorem q1_formed : rS.ctx.Φ q1 := by
  refine ⟨?_, κt_datC⟩
  show OPres.Valid _
  unfold q1
  rw [Opt3Spec.valid_false_iff]
  simp [spec, datC]

/-- **The present-only boundary cannot carry continuation.**  `q0` and `q1` have the same organization, hot end and
interface temperature; along the hot-end ramp `x = 2τ` on `[0, 1]` the standard data reach `σ = 1` and the data of
`xC` reach `σ = 1/2`, so no segment from `q1` follows the present-only trace of the segment from `q0`.  The response
interface separates them by the summary (`(1, 2, 0)` against `(1, 4, 0)`). -/
theorem thermal_present_only_fails : ¬ SegFit rS.ctx presKey ∧ tR.key q0 ≠ tR.key q1 := by
  constructor
  · intro hs
    obtain ⟨p, hp, hpa, hpb⟩ := exists_seg_from (S := rS) q0_formed (a := 0) (c := 1) (by norm_num)
      (fun τ => 2 * τ) (by show (2 : ℝ) * 0 = 0; norm_num) (fun τ h1 _ => show (0 : ℝ) ≤ 2 * τ by linarith)
      (fun s τ hs hst ht => by
        show (2 : ℝ) * (τ - s) ≤ 2 * τ - 2 * s ∧ 2 * τ - 2 * s ≤ 4 * (τ - s)
        constructor <;> linarith)
    have hk : presKey q1 = presKey (p 0) := by
      rw [hpa]
      show ((false, (0 : ℝ)), (0 : ℝ)) = ((false, (0 : ℝ)), (0 : ℝ))
      rfl
    obtain ⟨p', hp', hp'a, hag⟩ := hs (by norm_num : (0 : ℝ) ≤ 1) hp q1 q1_formed hk
    have h1 := hag 1 (by norm_num) (le_refl 1)
    have hx' : (p' 1).x = (p 1).x := congrArg (fun k => k.1.2) h1
    have hσ' : (p' 1).σ = (p 1).σ := congrArg Prod.snd h1
    have hx1 : (p 1).x = 2 := by
      have := (hpb 1 (by norm_num) (le_refl 1)).2
      rw [rS_u] at this
      rw [this]; norm_num
    have hb1 : (p 1).bearer = ⟨false, fun b _ => dat1 b⟩ := by
      rw [(hpb 1 (by norm_num) (le_refl 1)).1]; rfl
    have hb1' : (p' 1).bearer = xC.bearer := by
      rw [ctx_bearer hp' 1 (by norm_num) (le_refl 1), hp'a]; rfl
    have e1 := sigma_dat1 (p 1) (rS.ctx.formed hp 1 (by norm_num) (le_refl 1)).1 hb1
    have e2 := sigma_C (p' 1) (rS.ctx.formed hp' 1 (by norm_num) (le_refl 1)).1 hb1'
    rw [hσ', e1, hx', hx1] at e2
    norm_num at e2
  · intro h
    have := congrArg (fun k : ((Bool × ℝ) × (ℝ × ℝ × ℝ)) × ℝ => k.1.2.2.1) h
    simp only [RSum.key, tR, tsm, q0, q1, Opt3Spec.pres, OPres.bearer, dat1, datC] at this
    norm_num at this

end

end ASIInterp.ResponseBoundaryThermal
