import ASIInterp.ResponseBoundaryThermalJoint
import ASIDyn.Dynamics02.Math.Assemble

/-!
# ASIDyn.Dynamics02.Interp.Thermal — the heated interface and the heater, cut at different times

Module path `ASIDyn.Dynamics02.Interp.Thermal` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIInterp.+` glob).  Declarations stay in the namespace
`ASIInterp.Dynamics.TimeSubdivision.Thermal`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Positive witness for `ASIMath.Dynamics.TimeSubdivision`.  A bounded adaptation of the accepted
thermal joint suffix of `ASIInterp.ResponseBoundaryThermalJoint` (after the admission, `[3/2, 11/5]`).

## What is inherited, unchanged

The whole `rS.ctx` with its response key `tR.key`, its post-admission segment `p2` from `y2` to `yE`
(`W2_real`); the `heater` with its realized ramp from `25/4` to `8` (`H2_real`); the coupling `hCR` (hot end
of the whole = heater temperature) and its pointwise proof on the suffix (`J2_compat`).  Supplied or
idealized there and inherited here: the installed path data, the hot-end ramp `ramp2`, the heater's
corridor and the equality coupling.  Nothing new is assumed about the physics.

The underlying history is the accepted joint suffix, so the EXISTENCE of a joint run over `[3/2, 11/5]`
between these presents is already known from the accepted file.  What this file tests is its derivation
from two separately cut presentations with cell-local data.

## The two presentations

* The whole is presented on the cuts `17/10, 19/10, 11/5` (`wW`); the heater on `19/10, 2, 11/5` (`wH`).
  `17/10` is a cut of the whole only, `2` of the heater only, `19/10` is a SHARED interior cut
  (`cuts_differ`).
* **Cell-local profiles.**  Each cell carries its own profile function `kpOn s e` / `hpOn s e`: the accepted
  profile on the closed cell `[s, e]`, frozen at the cell's ends outside it.  They agree with the accepted
  profile on their own cell only.  One pair is PROVED to be different functions (`profiles_cell_local`, the
  heater's first and last cell), and a profile read outside its cell is proved not coupled
  (`profile_misuse_fails`); the other pairs differ by the same argument, not separately stated.
* **Cell-local witnesses.**  The whole's named witnesses `p2On s e` are defined per cell in the same way.
  Consecutive ones are equal AT the cut (`wW_wreal`), which is what threading requires; the first two are
  proved to be different functions (`witnesses_cell_local`).

The cut presentations are obtained from the accepted uncut realizations by restriction (`wW_real`,
`wH_real`, `wW_wreal`), and the connector premise is proved from the accepted pointwise coupling
(`thermal_pcompat`, through `coupled_on`, which may only use a profile on its own cell).

## Results

* `thermal_common`: the derived common subdivision has four cells, ending at `17/10`, `19/10`, `2`, `11/5`,
  each with the profile pair of the two segments containing it.
* `thermal_profile_nonconstant`, `profiles_cell_local`: the retained profiles are not constant.
* `thermal_joint`: the derived `Align`, the derived `JCompat`, the joint realization (existing
  `pair_assemble`) from `(y2, 25/4)` to `(yE, 8)` and the actual joint run over `[3/2, 11/5]` in
  `pairDyn rS.ctx heater tR.key id hCR`.
* `thermal_joint_presents`: a joint behaviour carrying the joint word on the common cells whose components
  agree, cell by cell, with the whole's three supplied witnesses and with named witnesses of the heater's
  presentation (`WAgree`).  Hence the first component is the accepted segment `p2` on the whole span: at the
  heater's cut `2`, absent from the whole's presentation, the whole's present is the value there of the
  witness of its containing cell `[19/10, 11/5]`; at the whole's own cut `17/10` and at the shared cut
  `19/10` it is the present threaded by the two neighbouring witnesses.  The heater's named witnesses are
  existential (the accepted file names none), so its interior presents are not identified with a named
  function.
* `thermal_recover`: from any joint behaviour on the common cells, both cut presentations and both uncut
  accepted presentations are recovered between the same presents.

Scope.  Plain `pairDyn` with the accepted connector; the response-reading context `Bσ` of the accepted
file (interface temperature at most `25/8`) is not carried here.  No event is used: the admission lies
before the span.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.TimeSubdivision.Thermal

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput ASIMath.ResponseBoundary
open ASIInterp.ThermalR ASIInterp.ThermalTrace ASIInterp.TimedInputCompositionThermal
open ASIInterp.ResponseBoundaryThermal ASIInterp.ResponseBoundaryThermalJoint
open ASIMath.Dynamics.TimeSubdivision

noncomputable section

/-! ## The accepted profiles and their cell-local presentations -/

/-- The whole's response-key profile after the admission (the accepted suffix profile). -/
def kp : ℝ → RK := fun τ => tR.key (p2 τ)

/-- The heater's temperature profile on the suffix (the accepted ramp). -/
def hp : ℝ → ℝ := fun τ => ramp2 (DSetup.relTime (1 + 1 / 2) (7 / 10) τ)

/-- A time clamped into `[s, e]`. -/
def clampT (s e t : ℝ) : ℝ := max s (min t e)

theorem clampT_mem {s e t : ℝ} (h1 : s ≤ t) (h2 : t ≤ e) : clampT s e t = t := by
  unfold clampT
  rw [min_eq_left h2, max_eq_right h1]

theorem clampT_above {s e t : ℝ} (hse : s ≤ e) (h : e ≤ t) : clampT s e t = e := by
  unfold clampT
  rw [min_eq_right h, max_eq_right hse]

/-- The whole's profile as supplied for the cell `[s, e]`: accepted on the cell, frozen outside. -/
def kpOn (s e : ℝ) : ℝ → RK := fun τ => kp (clampT s e τ)

/-- The heater's profile as supplied for the cell `[s, e]`. -/
def hpOn (s e : ℝ) : ℝ → ℝ := fun τ => hp (clampT s e τ)

/-- The whole's named witness for the cell `[s, e]`: the accepted segment on the cell, frozen outside. -/
def p2On (s e : ℝ) : ℝ → OPres spec.whole := fun τ => p2 (clampT s e τ)

theorem kpOn_agree (s e : ℝ) : Agree s e (kpOn s e) kp := by
  intro t h1 h2
  show kp (clampT s e t) = kp t
  rw [clampT_mem h1 h2]

theorem hpOn_agree (s e : ℝ) : Agree s e (hpOn s e) hp := by
  intro t h1 h2
  show hp (clampT s e t) = hp t
  rw [clampT_mem h1 h2]

theorem p2On_agree (s e : ℝ) : Agree s e (p2On s e) p2 := by
  intro t h1 h2
  show p2 (clampT s e t) = p2 t
  rw [clampT_mem h1 h2]

/-- The whole's history on `[3/2, 11/5]`, uncut (accepted). -/
def wW0 : SegWord RK := [(11 / 5, kp)]

/-- The heater's history on `[3/2, 11/5]`, uncut (accepted). -/
def wH0 : SegWord ℝ := [(11 / 5, hp)]

/-- The whole's history cut at `17/10` and `19/10`, with cell-local profiles. -/
def wW : SegWord RK :=
  [(17 / 10, kpOn (3 / 2) (17 / 10)), (19 / 10, kpOn (17 / 10) (19 / 10)),
    (11 / 5, kpOn (19 / 10) (11 / 5))]

/-- The heater's history cut at `19/10` and `2`, with cell-local profiles. -/
def wH : SegWord ℝ :=
  [(19 / 10, hpOn (3 / 2) (19 / 10)), (2, hpOn (19 / 10) 2), (11 / 5, hpOn 2 (11 / 5))]

/-- Re-labelling the end times of a first segment piece by equal reals. -/
theorem realizes_retime {V K : Type} {D : Dyn ℝ V} {π : V → K} {a a' b b' : ℝ} (ea : a = a')
    (eb : b = b') {q : ℝ → K} {ms : List (KPiece ℝ K)} {x y : V}
    (h : Realizes D π (KPiece.seg a b q :: ms) x y) : Realizes D π (KPiece.seg a' b' q :: ms) x y := by
  subst ea
  subst eb
  exact h

/-- The accepted uncut suffix realization of the whole, on `[3/2, 11/5]`. -/
theorem wW0_real : Realizes rS.ctx tR.key (pieces (3 / 2) wW0) y2 yE :=
  realizes_retime (by norm_num) (by norm_num) W2_real

/-- The accepted uncut suffix realization of the heater, on `[3/2, 11/5]`. -/
theorem wH0_real : Realizes heater id (pieces (3 / 2) wH0) (25 / 4) 8 :=
  realizes_retime (by norm_num) (by norm_num) H2_real

/-- The whole's cut presentation subdivides the accepted uncut one (cell-local agreement only). -/
theorem wW_refines : Refines (3 / 2) wW wW0 :=
  Refines.cut (by norm_num) (by norm_num) (kpOn_agree _ _)
    (Refines.cut (by norm_num) (by norm_num) (kpOn_agree _ _)
      (Refines.last (kpOn_agree _ _) (Refines.nil _)))

/-- The heater's cut presentation subdivides the accepted uncut one (cell-local agreement only). -/
theorem wH_refines : Refines (3 / 2) wH wH0 :=
  Refines.cut (by norm_num) (by norm_num) (hpOn_agree _ _)
    (Refines.cut (by norm_num) (by norm_num) (hpOn_agree _ _)
      (Refines.last (hpOn_agree _ _) (Refines.nil _)))

/-- **The whole's history as presented with its own cuts**, between the accepted presents. -/
theorem wW_real : Realizes rS.ctx tR.key (pieces (3 / 2) wW) y2 yE :=
  (realizes_refines_iff wW_refines).2 wW0_real

/-- **The heater's history as presented with its own cuts**, between the accepted presents. -/
theorem wH_real : Realizes heater id (pieces (3 / 2) wH) (25 / 4) 8 :=
  (realizes_refines_iff wH_refines).2 wH0_real

theorem wW_asc : Asc (3 / 2) wW := ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem wH_asc : Asc (3 / 2) wH := ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem w_endT : endT (3 / 2) wW = endT (3 / 2) wH := rfl

/-- Each presentation has an interior cut the other lacks, and they share the interior cut `19/10`. -/
theorem cuts_differ : (17 / 10 : ℝ) ∈ cuts wW ∧ (17 / 10 : ℝ) ∉ cuts wH ∧ (2 : ℝ) ∈ cuts wH ∧
    (2 : ℝ) ∉ cuts wW ∧ (19 / 10 : ℝ) ∈ cuts wW ∧ (19 / 10 : ℝ) ∈ cuts wH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [wW, wH, cuts]

/-! ## The derived common subdivision -/

/-- **The common subdivision**: four cells.  `[3/2, 17/10]` and `[17/10, 19/10]` lie in the heater's first
segment; `[19/10, 2]` and `[2, 11/5]` lie in the whole's last segment; the shared cut `19/10` ends a cell of
both. -/
theorem thermal_common :
    common wW wH =
      [(17 / 10, kpOn (3 / 2) (17 / 10), hpOn (3 / 2) (19 / 10)),
        (19 / 10, kpOn (17 / 10) (19 / 10), hpOn (3 / 2) (19 / 10)),
        (2, kpOn (19 / 10) (11 / 5), hpOn (19 / 10) 2),
        (11 / 5, kpOn (19 / 10) (11 / 5), hpOn 2 (11 / 5))] := by
  show common [((17 / 10 : ℝ), kpOn (3 / 2) (17 / 10)), ((19 / 10 : ℝ), kpOn (17 / 10) (19 / 10)),
      ((11 / 5 : ℝ), kpOn (19 / 10) (11 / 5))]
    [((19 / 10 : ℝ), hpOn (3 / 2) (19 / 10)), ((2 : ℝ), hpOn (19 / 10) 2),
      ((11 / 5 : ℝ), hpOn 2 (11 / 5))] = _
  rw [common_lt (by norm_num), common_eq, common_gt (by norm_num), common_eq, common_nil_left]

/-! ## The connector premise and non-constancy -/

/-- The accepted coupling on the whole suffix, at the canonical end times. -/
theorem suffix_coupled (t : ℝ) (h1 : 3 / 2 ≤ t) (h2 : t ≤ 11 / 5) : hCR (kp t) (hp t) :=
  J2_compat.1 t (by linarith) (by linarith)

/-- The coupling between a cell profile of the whole and a cell profile of the heater, at a time lying in
BOTH cells.  Each profile is used only on its own cell. -/
theorem coupled_on {s₁ e₁ s₂ e₂ t : ℝ} (h1 : s₁ ≤ t) (h2 : t ≤ e₁) (h3 : s₂ ≤ t) (h4 : t ≤ e₂)
    (ha : 3 / 2 ≤ t) (hb : t ≤ 11 / 5) : hCR (kpOn s₁ e₁ t) (hpOn s₂ e₂ t) := by
  show hCR (kp (clampT s₁ e₁ t)) (hp (clampT s₂ e₂ t))
  rw [clampT_mem h1 h2, clampT_mem h3 h4]
  exact suffix_coupled t ha hb

/-- **The pointwise connector premise** between the two cut presentations. -/
theorem thermal_pcompat : PCompat hCR (3 / 2) wW wH := by
  intro s₁ e₁ q₁ s₂ e₂ q₂ c₁ c₂ t h1 h2 h3 h4
  have c₁' : Cell (3 / 2) [((17 / 10 : ℝ), kpOn (3 / 2) (17 / 10)),
      ((19 / 10 : ℝ), kpOn (17 / 10) (19 / 10)), ((11 / 5 : ℝ), kpOn (19 / 10) (11 / 5))]
      s₁ e₁ q₁ := c₁
  have c₂' : Cell (3 / 2) [((19 / 10 : ℝ), hpOn (3 / 2) (19 / 10)), ((2 : ℝ), hpOn (19 / 10) 2),
      ((11 / 5 : ℝ), hpOn 2 (11 / 5))] s₂ e₂ q₂ := c₂
  rcases c₁' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | c₁' <;>
    rcases c₂' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | c₂' <;>
    first
      | exact False.elim c₁'
      | exact False.elim c₂'
      | exact coupled_on h1 h2 h3 h4 (by linarith) (by linarith)

theorem hp_start : hp (3 / 2) = 25 / 4 := by
  norm_num [hp, DSetup.relTime, ramp2]

theorem hp_end : hp (11 / 5) = 8 := by
  norm_num [hp, DSetup.relTime, ramp2]

/-- **The retained profiles are not constant**: the heater's rises from `25/4` to `8`, and the whole's
response key changes with it (through the coupling). -/
theorem thermal_profile_nonconstant : hp (3 / 2) ≠ hp (11 / 5) ∧ kp (3 / 2) ≠ kp (11 / 5) := by
  have hne : hp (3 / 2) ≠ hp (11 / 5) := by
    rw [hp_start, hp_end]
    norm_num
  refine ⟨hne, fun hk => hne ?_⟩
  have e₁ : (tR.toKey (kp (3 / 2))).2 = hp (3 / 2) :=
    suffix_coupled (3 / 2) (le_refl _) (by norm_num)
  have e₂ : (tR.toKey (kp (11 / 5))).2 = hp (11 / 5) :=
    suffix_coupled (11 / 5) (by norm_num) (le_refl _)
  rw [← e₁, ← e₂, hk]

/-- **The supplied profiles are cell-local**: the heater's first-cell profile and its last-cell profile are
different functions (they differ at `11/5`, outside the first cell). -/
theorem profiles_cell_local : hpOn (3 / 2) (19 / 10) ≠ hpOn 2 (11 / 5) := by
  intro h
  have e := congrFun h (11 / 5)
  have e₁ : hpOn (3 / 2) (19 / 10) (11 / 5) = hp (19 / 10) := by
    show hp (clampT (3 / 2) (19 / 10) (11 / 5)) = hp (19 / 10)
    rw [clampT_above (by norm_num) (by norm_num)]
  have e₂ : hpOn 2 (11 / 5) (11 / 5) = hp (11 / 5) := by
    show hp (clampT 2 (11 / 5) (11 / 5)) = hp (11 / 5)
    rw [clampT_mem (by norm_num) (le_refl _)]
  rw [e₁, e₂, hp_end] at e
  norm_num [hp, DSetup.relTime, ramp2] at e

theorem hp_1710 : hp (17 / 10) = 27 / 4 := by
  norm_num [hp, DSetup.relTime, ramp2]

theorem hp_2 : hp 2 = 15 / 2 := by
  norm_num [hp, DSetup.relTime, ramp2]

/-- The accepted segment takes different presents at times where the heater profile differs. -/
theorem p2_ne {s t : ℝ} (hs1 : 3 / 2 ≤ s) (hs2 : s ≤ 11 / 5) (ht1 : 3 / 2 ≤ t) (ht2 : t ≤ 11 / 5)
    (hne : hp s ≠ hp t) : p2 s ≠ p2 t := by
  intro h
  have c1 : (tR.toKey (kp s)).2 = hp s := suffix_coupled s hs1 hs2
  have c2 : (tR.toKey (kp t)).2 = hp t := suffix_coupled t ht1 ht2
  have hk : kp s = kp t := congrArg tR.key h
  rw [hk] at c1
  exact hne (c1.symm.trans c2)

/-- **The whole's named witnesses are cell-local**: the first-cell witness and the second-cell witness are
different functions (they differ at `3/2`, outside the second cell), although they are equal at the cut
`17/10` (`wW_wreal`). -/
theorem witnesses_cell_local : p2On (3 / 2) (17 / 10) ≠ p2On (17 / 10) (19 / 10) := by
  intro h
  have e := congrFun h (3 / 2)
  have e1 : p2On (3 / 2) (17 / 10) (3 / 2) = p2 (3 / 2) :=
    p2On_agree _ _ _ (le_refl _) (by norm_num)
  have e2 : p2On (17 / 10) (19 / 10) (3 / 2) = p2 (17 / 10) := by
    show p2 (clampT (17 / 10) (19 / 10) (3 / 2)) = p2 (17 / 10)
    unfold clampT
    rw [min_eq_left (by norm_num), max_eq_left (by norm_num)]
  rw [e1, e2] at e
  exact p2_ne (le_refl _) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hp_start, hp_1710]; norm_num) e

/-- **A profile used outside its own cell is NOT coupled.**  The whole's first-cell profile against the
heater's last-cell profile at `t = 2` (inside the heater's cell, outside the whole's): the coupling fails.
So the connector premise could not have been proved by reading a profile beyond its cell. -/
theorem profile_misuse_fails : ¬ hCR (kpOn (3 / 2) (17 / 10) 2) (hpOn 2 (11 / 5) 2) := by
  intro h
  have e1 : kpOn (3 / 2) (17 / 10) 2 = kp (17 / 10) := by
    show kp (clampT (3 / 2) (17 / 10) 2) = kp (17 / 10)
    rw [clampT_above (by norm_num) (by norm_num)]
  have e2 : hpOn 2 (11 / 5) 2 = hp 2 := by
    show hp (clampT 2 (11 / 5) 2) = hp 2
    rw [clampT_mem (le_refl _) (by norm_num)]
  rw [e1, e2] at h
  have c : (tR.toKey (kp (17 / 10))).2 = hp (17 / 10) :=
    suffix_coupled (17 / 10) (by norm_num) (by norm_num)
  have h' : (tR.toKey (kp (17 / 10))).2 = hp 2 := h
  have e : hp (17 / 10) = hp 2 := c.symm.trans h'
  rw [hp_1710, hp_2] at e
  norm_num at e

/-! ## The joint history from the two cut presentations -/

/-- The joint start is coupled: the whole's hot end at `y2` is the heater's `25/4`. -/
theorem start_coupled : hCR (tR.key y2) (id (25 / 4 : ℝ)) :=
  show rS.u y2 = 25 / 4 from y2_u

/-- **Derived alignment and joint run.**  From the two differently cut presentations: the existing `Align`
witness and `JCompat` on the derived common cells, the joint realization from `(y2, 25/4)` to `(yE, 8)` and
the actual joint run over `[3/2, 11/5]`. -/
theorem thermal_joint :
    Align (tR.key y2) (25 / 4 : ℝ) (tR.key yE) (8 : ℝ) (pieces (3 / 2) (cLeft (common wW wH)))
        (pieces (3 / 2) (cRight (common wW wH))) (pieces (3 / 2) (cPair (common wW wH))) ∧
      JCompat hCR (pieces (3 / 2) (cPair (common wW wH))) ∧
      Realizes (pairDyn rS.ctx heater tR.key id hCR) (pairKey tR.key id)
        (pieces (3 / 2) (cPair (common wW wH))) (y2, 25 / 4) (yE, 8) ∧
      Run (pairDyn rS.ctx heater tR.key id hCR) (3 / 2) (11 / 5) (y2, 25 / 4) (yE, 8) := by
  obtain ⟨hal, hjc, -, -, hJ, hrun⟩ :=
    common_assemble wW_asc wH_asc w_endT wW_real wH_real thermal_pcompat start_coupled
  exact ⟨hal, hjc, hJ, hrun⟩

/-! ## The actual presents at the common cuts -/

/-- The accepted segment on the canonical end times. -/
theorem p2_adm : rS.ctx.L.Adm (3 / 2) (11 / 5) p2 := by
  have h := p2_spec.1
  have ea : (1 + 1 / 2 + 0 : ℝ) = 3 / 2 := by norm_num
  have eb : (1 + 1 / 2 + 0 + 7 / 10 : ℝ) = 11 / 5 := by norm_num
  rw [eb, ea] at h
  exact h

theorem p2_start : p2 (3 / 2) = y2 := by
  have h := p2_spec.2.1
  have ea : (1 + 1 / 2 + 0 : ℝ) = 3 / 2 := by norm_num
  rw [ea] at h
  exact h

theorem p2_end : p2 (11 / 5) = yE := by
  have eb : (11 / 5 : ℝ) = 1 + 1 / 2 + 0 + 7 / 10 := by norm_num
  show p2 (11 / 5) = p2 (1 + 1 / 2 + 0 + 7 / 10)
  rw [eb]

/-- A cell-local witness is an admissible segment of the whole on its cell. -/
theorem p2On_adm {s e : ℝ} (hs : 3 / 2 ≤ s) (hse : s ≤ e) (he : e ≤ 11 / 5) :
    rS.ctx.L.Adm s e (p2On s e) :=
  rS.ctx.L.ext (fun t h1 h2 => (p2On_agree s e t h1 h2).symm) (rS.ctx.L.mono hs hse he p2_adm)

theorem p2On_start {s e : ℝ} (hse : s ≤ e) : p2On s e s = p2 s :=
  p2On_agree s e s (le_refl s) hse

theorem p2On_end {s e : ℝ} (hse : s ≤ e) : p2On s e e = p2 e :=
  p2On_agree s e e hse (le_refl e)

/-- **The whole's cut presentation with NAMED, cell-local witnesses.**  One function per cell; each later one
starts at the actual end present of the one before it (they are equal at the cut). -/
theorem wW_wreal :
    WReal rS.ctx tR.key (3 / 2) wW
      [p2On (3 / 2) (17 / 10), p2On (17 / 10) (19 / 10), p2On (19 / 10) (11 / 5)] y2 yE := by
  have hΦ : rS.ctx.Φ (p2On (19 / 10) (11 / 5) (11 / 5)) := by
    rw [p2On_end (by norm_num)]
    exact rS.ctx.formed p2_adm _ (by norm_num) (le_refl _)
  exact ⟨by norm_num, p2On_adm (le_refl _) (by norm_num) (by norm_num),
    (p2On_start (by norm_num)).trans p2_start, fun _ _ _ => rfl,
    by norm_num, p2On_adm (by norm_num) (by norm_num) (by norm_num),
    (p2On_start (by norm_num)).trans (p2On_end (by norm_num)).symm, fun _ _ _ => rfl,
    by norm_num, p2On_adm (by norm_num) (by norm_num) (le_refl _),
    (p2On_start (by norm_num)).trans (p2On_end (by norm_num)).symm, fun _ _ _ => rfl,
    (p2On_end (by norm_num)).trans p2_end, hΦ⟩

/-- **The joint behaviour through the actual presents.**  There are behaviours `g₁` of the whole and `g₂`
of the heater, and named witnesses `ps₂` of the heater's cut presentation, such that the pairing of `g₁`,
`g₂` carries the joint word on the derived common cells with the accepted start and end presents, and:
* `g₁` agrees with each of the whole's three supplied cell-local witnesses on its own cell (`WAgree`), and
  `g₂` with each of the heater's named witnesses on its own cell;
* hence `g₁` is the accepted segment `p2` on the whole span;
* at the heater's cut `2` (absent from the whole's presentation) the whole's present is the value there of
  the supplied witness of the containing cell `[19/10, 11/5]`;
* at the whole's own cut `17/10` and at the shared cut `19/10` the present is the one threaded by BOTH
  neighbouring supplied witnesses.
The three cut statements follow from the `WAgree` conjunct; they are listed for reading. -/
theorem thermal_joint_presents :
    ∃ (g₁ : ℝ → OPres spec.whole) (g₂ : ℝ → ℝ) (ps₂ : List (ℝ → ℝ)),
      WReal heater id (3 / 2) wH ps₂ (25 / 4) 8 ∧
      WAgree g₁ (3 / 2) wW
        [p2On (3 / 2) (17 / 10), p2On (17 / 10) (19 / 10), p2On (19 / 10) (11 / 5)] ∧
      WAgree g₂ (3 / 2) wH ps₂ ∧
      Agree (3 / 2) (11 / 5) g₁ p2 ∧
      g₁ 2 = p2On (19 / 10) (11 / 5) 2 ∧
      (g₁ (17 / 10) = p2On (3 / 2) (17 / 10) (17 / 10) ∧
        g₁ (17 / 10) = p2On (17 / 10) (19 / 10) (17 / 10)) ∧
      (g₁ (19 / 10) = p2On (17 / 10) (19 / 10) (19 / 10) ∧
        g₁ (19 / 10) = p2On (19 / 10) (11 / 5) (19 / 10)) ∧
      g₁ (3 / 2) = y2 ∧ g₂ (3 / 2) = 25 / 4 ∧ g₁ (11 / 5) = yE ∧ g₂ (11 / 5) = 8 ∧
      Carries (pairDyn rS.ctx heater tR.key id hCR) (pairKey tR.key id) (fun t => (g₁ t, g₂ t))
        (3 / 2) (cPair (common wW wH)) := by
  obtain ⟨ps₂, r₂⟩ := realizes_wreal wH_real
  obtain ⟨g₁, g₂, wa₁, wa₂, e₁, e₂, f₁, f₂, -, -, hc⟩ :=
    common_joint_carrier wW_asc wH_asc w_endT wW_wreal r₂ thermal_pcompat start_coupled
  have wa : WAgree g₁ (3 / 2)
      [((17 / 10 : ℝ), kpOn (3 / 2) (17 / 10)), ((19 / 10 : ℝ), kpOn (17 / 10) (19 / 10)),
        ((11 / 5 : ℝ), kpOn (19 / 10) (11 / 5))]
      [p2On (3 / 2) (17 / 10), p2On (17 / 10) (19 / 10), p2On (19 / 10) (11 / 5)] := wa₁
  obtain ⟨a₁, a₂, a₃, -⟩ := wa
  have hag : Agree (3 / 2) (11 / 5) g₁ p2 := by
    intro t h1 h2
    by_cases ht : t ≤ 17 / 10
    · exact (a₁ t h1 ht).trans (p2On_agree _ _ t h1 ht)
    · have ht' : 17 / 10 ≤ t := le_of_lt (not_le.mp ht)
      by_cases hu : t ≤ 19 / 10
      · exact (a₂ t ht' hu).trans (p2On_agree _ _ t ht' hu)
      · have hu' : 19 / 10 ≤ t := le_of_lt (not_le.mp hu)
        exact (a₃ t hu' h2).trans (p2On_agree _ _ t hu' h2)
  exact ⟨g₁, g₂, ps₂, r₂, wa₁, wa₂, hag, a₃ 2 (by norm_num) (by norm_num),
    ⟨a₁ _ (by norm_num) (le_refl _), a₂ _ (le_refl _) (by norm_num)⟩,
    ⟨a₂ _ (by norm_num) (le_refl _), a₃ _ (le_refl _) (by norm_num)⟩, e₁, e₂, f₁, f₂, hc⟩

/-- **Both original presentations are recovered.**  Every joint behaviour that carries the joint word on
the derived common cells gives back the whole's cut presentation, the heater's cut presentation, and the
two uncut accepted presentations, each between the components of the joint start and end. -/
theorem thermal_recover {g : ℝ → OPres spec.whole × ℝ}
    (h : Carries (pairDyn rS.ctx heater tR.key id hCR) (pairKey tR.key id) g (3 / 2)
      (cPair (common wW wH))) :
    Realizes rS.ctx tR.key (pieces (3 / 2) wW) (g (3 / 2)).1 (g (11 / 5)).1 ∧
      Realizes heater id (pieces (3 / 2) wH) (g (3 / 2)).2 (g (11 / 5)).2 ∧
      Realizes rS.ctx tR.key (pieces (3 / 2) wW0) (g (3 / 2)).1 (g (11 / 5)).1 ∧
      Realizes heater id (pieces (3 / 2) wH0) (g (3 / 2)).2 (g (11 / 5)).2 := by
  obtain ⟨-, -, k₁, k₂⟩ := common_recover wW_asc wH_asc w_endT h
  have hE : endT (3 / 2) (cPair (common wW wH)) = 11 / 5 := (common_endT wW_asc wH_asc w_endT).2.2
  rw [hE] at k₁ k₂
  exact ⟨k₁, k₂, (realizes_refines_iff wW_refines).1 k₁, (realizes_refines_iff wH_refines).1 k₂⟩

end

end ASIInterp.Dynamics.TimeSubdivision.Thermal
