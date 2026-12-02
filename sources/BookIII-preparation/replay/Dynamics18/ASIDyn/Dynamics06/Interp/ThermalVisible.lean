import ASIDyn.Dynamics06.Interp.ThermalTwoEvent

/-!
# ASIDyn.Dynamics06.Interp.ThermalVisible — a key-visible edit and a shared `addCold 1`, both orders from the laws

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  An interpretation on the declared thermal pair `thermalM`; every law is an inherited example
premise.  Namespace `ASIInterp.Dynamics.TwoEvent.Thermal` (continued).

## Why a second positive test

In `ThermalTwoEvent` the edit is a re-split, which is silent at the retained joint key: its event piece
records two equal readouts.  Here the edit is Dynamics03's widening `jv = widen (-1) 200`, which changes
the retained key (the installed range is retained).  Dynamics03 proved this swap at route level only
(`visible_exchange`), with existential intermediates and no timed history.

## What is checked

* The same blocks before the instant (`pA₁`, component cuts `1/3` and `1/2`); after it the segment `pV₂`
  on the widened bearer (component cuts `3/2` and `5/4`).  `vFrame`, `vParts`.
* `vJoinI`: the edit-first history from the COMPONENT LAWS at the named intermediate
  `((pA₁ 1).1, solve (βA.rerange (-1) 200) 6)` — widened range, original reference `6`.
* `vJoinS`: the shared-first history from the COMPONENT LAWS at the named intermediate
  `((pV₂ 1).1, solve βA 4)` — original range, new reference `4`.  This is the first use of
  `assemble_sharedFirst_of_law` on a model.
* `vExchanged`, `vMid_I`, `vMid_S`: both orders between the same outer and junction presents; the
  intermediates are `mV` and Dynamics03's `nP`.
* `visible_readouts`: the edit's event piece is NOT a stutter in either order, and the two intermediate
  readouts differ: range `[-1, 200]` with initiator temperature `6` at `mV`; range `[0, 100]` with
  initiator temperature `4` at `nP`.
* `vRecut`: an added cut at `3/4` keeps each order's own intermediate.
* `vExchange_forward`: the generic exchange in the FORWARD direction, from the edit-first history and the
  two premises established independently at the actual junction presents (adapted from the separated
  review, probe P06).  `vPremises` reads the same premises backwards from the pair of histories.

Scope.  One model, concrete numbers.  No replay is exercised here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.TwoEvent.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## The block after the instant, on the widened bearer -/

/-- The joint segment after the events, the passive range widened to `[-1, 200]`. -/
def pV₂ : ℝ → Junction × Junction := pairSeg (βi.add 1) (βA.rerange (-1) 200) h₂

theorem pV₂_adm : thermalM.conn.dyn.L.Adm 1 2 pV₂ := by
  show thermal.conn.dyn.L.Adm 1 2 (pairSeg (βi.add 1) (βA.rerange (-1) 200) h₂)
  exact pairSeg_adm βi'_inst βV_inst h₂
    (fun t h1 h2 => by
      have e : h₂ t = 9 + 3 * t := rfl
      show (0 : ℝ) ≤ h₂ t ∧ h₂ t ≤ 100
      rw [e]
      constructor <;> linarith)
    (fun t h1 h2 => by
      have e : (solve (βi.add 1) (h₂ t)).T = (9 + 3 * t) / 3 := by
        rw [Ti']
        rfl
      show (-1 : ℝ) ≤ (solve (βi.add 1) (h₂ t)).T ∧ (solve (βi.add 1) (h₂ t)).T ≤ 200
      rw [e]
      constructor <;> linarith)

/-- The first present after the events is Dynamics03's `yV`. -/
theorem pV₂_one : pV₂ 1 = yV := by
  have e1 : h₂ 1 = 12 := by norm_num [h₂]
  have e2 : (12 : ℝ) / 3 = 4 := by norm_num
  show (solve (βi.add 1) (h₂ 1), solve (βA.rerange (-1) 200) (solve (βi.add 1) (h₂ 1)).T) =
    (solve (βi.add 1) 12, solve (βA.rerange (-1) 200) 4)
  rw [e1, Ti', e2]

/-- The passive junction's behaviour after the instant, on the widened bearer. -/
def kP₂ : ℝ → Junction := fun t => (pV₂ t).2

/-- The passive word after the instant: cuts `5/4`, `2`. -/
def dvP : SegWord JKey := constWord (fun t => (kP₂ t).key) [5 / 4, 2]

theorem kP₂_adm : passEdDyn.L.Adm 1 2 kP₂ := pV₂_adm.2.1

/-- The initiator's behaviour after the instant does not depend on the passive bearer: it is `gI₂`. -/
theorem gI₂_adm_V : initDyn.L.Adm 1 2 gI₂ := pV₂_adm.1

theorem vFrame : Frame 0 1 cwI cwP cvI dvP :=
  ⟨asc_cwI, asc_cwP, rfl, rfl, asc_cvI, asc_cvP, rfl⟩

theorem vReal_I₂ : Realizes initDyn Junction.key (pieces 1 cvI) (pV₂ 1).1 (pV₂ 2).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := gI₂) gI₂_adm_V asc_cvI rfl).1

theorem vReal_P₂ : Realizes passEdDyn Junction.key (pieces 1 dvP) (pV₂ 1).2 (pV₂ 2).2 :=
  (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := kP₂) kP₂_adm asc_cvP rfl).1

theorem vCompat_post : PCompat thermalM.conn.C 1 cvI dvP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passEdDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := gI₂) gI₂_adm_V (le_refl 1) asc_cvI rfl)
    (segment_carries (D := passEdDyn) (π := Junction.key) (p := kP₂) kP₂_adm (le_refl 1) asc_cvP rfl)
    (fun t h1 h2 => pV₂_adm.2.2 t h1 h2)

/-- **The component data** at `pA₁ 0`, `pA₁ 1`, `pV₂ 1`, `pV₂ 2`. -/
theorem vParts : Parts thermalM.conn 0 1 cwI cwP cvI dvP (pA₁ 0) (pA₁ 1) (pV₂ 1) (pV₂ 2) :=
  ⟨real_I₁, real_P₁, vReal_I₂, vReal_P₂, tCompat_pre, vCompat_post,
    pA₁_adm.2.2 0 (le_refl 0) zero_le_one⟩

/-! ## Both orders from the component laws -/

theorem vConn_post :
    thermalM.W.rin (thermalM.W.π₂ (pV₂ 1).2) = thermalM.W.out (thermalM.W.π₁ (pV₂ 1).1) :=
  pV₂_adm.2.2 1 (le_refl 1) one_le_two

/-- The initiator's local operation between its actual presents (the initiator does not see the passive
bearer). -/
theorem vHop : thermalM.W.Op op (pA₁ 1).1 (pV₂ 1).1 :=
  ASIInterp.Dynamics.EventAssembly.Thermal.hop_actual

/-- The value supplied at the actual post-event present is `4`. -/
theorem vSup_post : thermalW.sup (pV₂ 1).1 = 4 := by
  rw [pV₂_one]
  exact event_values.2.1

/-- The widening's guard on the actual pre-event bearer, at any reference: the new range `[-1, 200]`
contains the installed `[0, 100]`. -/
theorem vGuard (r : ℝ) : pEdit.guard jv (jReform.bearer (pA₁ 1).2) r := by
  show (-1 : ℝ) ≤ 0 ∧ (100 : ℝ) ≤ 200
  constructor <;> norm_num

/-- The idle-first intermediate: initiator not yet moved, range widened, reference still `6`. -/
def mV : Junction × Junction := (solve βi 12, solve (βA.rerange (-1) 200) 6)

/-- **Edit first, from the component laws**, through the named intermediate. -/
theorem vJoinI :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jv) (MOp.shared op) (cPair (common cvI dvP)) (pA₁ 0) (pA₁ 1)
      ((pA₁ 1).1, solve (βA.rerange (-1) 200) 6) (pV₂ 1) (pV₂ 2) :=
  assemble_idleFirst_of_law thermalM_editLaw vFrame vParts vConn_post vHop (vGuard _)
    (m₂ := solve (βA.rerange (-1) 200) 6)
    (solve_formed βV_inst (by show (-1 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 200; norm_num))
    rfl ref_pre.symm rfl

theorem vMid_I : ((pA₁ 1).1, solve (βA.rerange (-1) 200) 6) = mV := by
  rw [pA₁_one]
  rfl

/-- **Shared operation first, from the component laws**, through the named intermediate: the passive
completion `solve βA 4` of the ORIGINAL bearer at the newly supplied reference. -/
theorem vJoinS :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.shared op) (MOp.pass jv) (cPair (common cvI dvP)) (pA₁ 0) (pA₁ 1)
      ((pV₂ 1).1, solve βA 4) (pV₂ 1) (pV₂ 2) :=
  assemble_sharedFirst_of_law thermalM_editLaw vFrame vParts vConn_post vHop (n₂ := solve βA 4)
    (solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num))
    rfl vSup_post.symm (vGuard _) rfl

theorem vMid_S : ((pV₂ 1).1, solve βA 4) = nP := by
  rw [pV₂_one]
  rfl

/-- **Both orders together**, between the same outer presents `pA₁ 0`, `pV₂ 2` and the same junction
presents `pA₁ 1`, `pV₂ 1`, through `mV` and `nP`. -/
theorem vExchanged :
    Exchanged thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jv) (MOp.shared op) (cPair (common cvI dvP)) (pA₁ 0) (pA₁ 1) mV nP (pV₂ 1)
      (pV₂ 2) := by
  have h₁ := vJoinI
  have h₂ := vJoinS
  rw [vMid_I] at h₁
  rw [vMid_S] at h₂
  exact ⟨h₁, h₂⟩

/-- **The edit is visible at the joint key in both orders, and the intermediate readouts differ.**
Edit first: the readout changes across the widening (`pA₁ 1` to `mV`: range `[0, 100]` to `[-1, 200]`).
Shared operation first: it changes across the widening too (`nP` to `pV₂ 1`).  The two intermediates
retain different ranges and different initiator temperatures. -/
theorem visible_readouts :
    thermalM.conn.key (pA₁ 1) ≠ thermalM.conn.key mV ∧
      thermalM.conn.key nP ≠ thermalM.conn.key (pV₂ 1) ∧
      thermalM.conn.key mV ≠ thermalM.conn.key nP ∧
      ((thermalM.conn.key mV).2.lo = -1 ∧ (thermalM.conn.key mV).2.hi = 200 ∧
        (thermalM.conn.key mV).1.T = 6) ∧
      ((thermalM.conn.key nP).2.lo = 0 ∧ (thermalM.conn.key nP).2.hi = 100 ∧
        (thermalM.conn.key nP).1.T = 4) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl, event_values.1⟩, ⟨rfl, rfl, event_values.2.1⟩⟩
  · intro e
    have h1 : (0 : ℝ) = -1 := congrArg (fun k : JKey × JKey => k.2.lo) e
    norm_num at h1
  · intro e
    have h1 : (0 : ℝ) = -1 := congrArg (fun k : JKey × JKey => k.2.lo) e
    norm_num at h1
  · intro e
    have h1 : (-1 : ℝ) = 0 := congrArg (fun k : JKey × JKey => k.2.lo) e
    norm_num at h1

/-- **An added cut keeps each order's own intermediate**: with the first derived block cut further at
`3/4`, the edit-first history is joined through `mV` and the shared-first history through `nP`. -/
theorem vRecut :
    Exchanged thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
      (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jv) (MOp.shared op)
      (cPair (common cvI dvP)) (pA₁ 0) (pA₁ 1) mV nP (pV₂ 1) (pV₂ 2) :=
  (exchanged_recut_iff cutPre (refines_refl _ 1)).2 vExchanged

/-- **The generic exchange, forward.**  From the edit-first history, the completion of the ORIGINAL
bearer at the new reference `4` and the widening's guard there — both established here at the actual
junction presents, without `vJoinS` — the principal exchange theorem gives the shared-first history with
the forced initiating part, bearer and reference of its intermediate. -/
theorem vExchange_forward :
    ∃ N', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.shared op) (MOp.pass jv) (cPair (common cvI dvP)) (pA₁ 0) (pA₁ 1) N' (pV₂ 1) (pV₂ 2) ∧
      N'.1 = (pV₂ 1).1 ∧ thermalM.W.F.bearer N'.2 = thermalM.W.F.bearer (pA₁ 1).2 ∧
      thermalM.W.F.ref N'.2 = thermalM.W.sup (pV₂ 1).1 := by
  have hsolv : thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer (pA₁ 1).2)
      (thermalM.W.sup (pV₂ 1).1) := by
    show jReform.Solv Junction.Formed (pA₁ 1).2.b (thermalW.sup (pV₂ 1).1)
    rw [vSup_post]
    exact ⟨solve βA 4,
      solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num), rfl, rfl⟩
  exact exchange_join_to_sharedFirst thermalM_editLaw vJoinI hsolv (vGuard _)

/-- The exchange criterion of `Math.Exchange` on this history, read backwards: an exchanged history
exists, so both of Dynamics03's premises hold at the actual junction presents. -/
theorem vPremises :
    thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer (pA₁ 1).2) (thermalM.W.sup (pV₂ 1).1) ∧
      pEdit.guard jv (thermalM.W.F.bearer (pA₁ 1).2) (thermalM.W.sup (pV₂ 1).1) :=
  (exchanged_join_exists_iff thermalM_editLaw vExchanged.1).1 ⟨nP, vExchanged.2⟩

end

end ASIInterp.Dynamics.TwoEvent.Thermal
