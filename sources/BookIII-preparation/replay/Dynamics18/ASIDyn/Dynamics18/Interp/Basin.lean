import ASI_Dynamics18
import ASIDyn.Dynamics17.Interp.Basin

/-!
# ASIDyn.Dynamics18.Interp.Basin — consumer check: the basin's 4-versus-2 through the attachment

STATUS: Private candidate of the isolated ASI extension (Dynamics18; not accepted, not promoted; Cascade unchanged).
A consumer of the public entry `ASI_Dynamics18`.  Declared model only.

**Access beyond the public entry** (checked mechanically: separated review `REVIEW_DYN18_A`, probe `P_access`;
re-run as `verification/AccessD18.lean`).  This module imports the retained interpretation module
`ASIDyn.Dynamics17.Interp.Basin` (and through it Dynamics13/15/16 `Interp.Basin` and Dynamics11 `IdealReceiver`).
Definitions used: `Pres`, `Mode`, `BOp`, `BEv`, `basin`, `Case`, `o10`, `dipUp`, `steadyOpen`, `dip` (D13); `Tank`,
`OCase`, `outer`, `attach` (D15); `Receiver` (D11); `Above` (D16); `IndAbove`, `OM`, `liftSteady`, `liftDip`,
`exactRecord`, `indAtLeast` (D17).  Retained results cited in proofs: `dipUp_four` (D13), `steady_above` (`4`),
`dip_above` (`2`) (D16).  Retained results cited only in `recovered_equals_retained`: `liftSteady_time`,
`liftDip_time`, `exactRecord_mixed` (D17).  Generic steps through the public entry:
`HistMap.timeIn_hist_of_agree`, `HistMap.ops_hist`, `Dur.atLeast_iff`, `Mixed.intro`.  The recovered statements are `steady_four`, `dip_two`, `same_record_mixed`.

## What is checked

| step | generic equipment (entry §) | statement |
|---|---|---|
| level → indication along the attachment `attach 2 false β` | `HistMap.timeIn_hist_of_agree` (§3–4): agreement at the actual visits | `ind_iff_level` |
| exact amounts `4` and `2` on `[0, 4]` for indication at least `8 + β` | the same, with Dynamics16 `steady_above`, `dip_above` | `steady_four`, `dip_two` |
| same endpoint presents, both typed logs exactly empty | `HistMap.ops_hist` (§3) | `same_endpoints_empty_logs` |
| "at least `3`" on that one record fiber is mixed | `Dur.atLeast_iff`, `Mixed.intro` (§4) | `same_record_mixed` |
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics18.Basin

open ASIMath ASIMath.Dynamics ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics15.Basin ASIInterp.Dynamics16.Basin ASIInterp.Dynamics17.Basin
open ASIInterp.Dynamics.Thermal.Downstream

noncomputable section

variable (β : ℝ)

/-- **Indication time is level time** along the attachment, on every basin history and window: at every visited
present the attached indication is `level + β` (the attachment's fixed offset). -/
theorem ind_iff_level (θ : ℝ) (h : Case 2 false) {s e d : ℝ} :
    ((attach 2 false β).hist h.hist).TimeIn (IndAbove (θ + β)) s e d ↔ h.hist.TimeIn (Above θ) s e d :=
  (attach 2 false β).timeIn_hist_of_agree h.hist (IndAbove (θ + β)) (Above θ) fun _ v _ _ _ => by
    show θ + β ≤ v.level + β ↔ θ ≤ v.level
    constructor <;> intro hh <;> linarith

/-- **`4`**: the held history lifted on `β` spends all of `[0, 4]` with indication at least `8 + β`. -/
theorem steady_four : (liftSteady β).hist.TimeIn (IndAbove (8 + β)) 0 4 4 :=
  (ind_iff_level β 8 steadyOpen).2 steady_above

/-- **`2`**: the dipping history lifted on the same `β` spends `2`. -/
theorem dip_two : (liftDip β).hist.TimeIn (IndAbove (8 + β)) 0 4 2 :=
  (ind_iff_level β 8 dip).2 dip_above

/-- **One record fiber**: same endpoint presents, and both typed logs are exactly empty. -/
theorem same_endpoints_empty_logs :
    (liftSteady β).endpoints = (liftDip β).endpoints ∧ (liftSteady β).ops = [] ∧ (liftDip β).ops = [] := by
  refine ⟨?_, ((attach 2 false β).ops_hist steadyOpen.hist).trans rfl,
    ((attach 2 false β).ops_hist dip.hist).trans rfl⟩
  show ((attach 2 false β).f o10, (attach 2 false β).f o10) =
    ((attach 2 false β).f o10, (attach 2 false β).f (dipUp 4))
  rw [dipUp_four]

/-- **The mixed finding** on the exact-empty-log record, through the generic rules. -/
theorem same_record_mixed : Mixed OM (exactRecord β) (indAtLeast β 3) := by
  obtain ⟨he, hs, hd⟩ := same_endpoints_empty_logs β
  refine Mixed.intro (liftSteady β) (liftDip β) trivial ⟨rfl, hs⟩ ((steady_four β).atLeast_iff.2 (by norm_num))
    trivial ⟨he.symm, hd⟩ fun hq => ?_
  have := (dip_two β).atLeast_iff.1 hq
  norm_num at this

/-- The recovered statements are the retained ones (same propositions, independent proofs). -/
theorem recovered_equals_retained :
    ((liftSteady β).hist.TimeIn (IndAbove (8 + β)) 0 4 4 ∧ (liftDip β).hist.TimeIn (IndAbove (8 + β)) 0 4 2 ∧
      Mixed OM (exactRecord β) (indAtLeast β 3)) ∧
    ((liftSteady β).hist.TimeIn (IndAbove (8 + β)) 0 4 4 ∧ (liftDip β).hist.TimeIn (IndAbove (8 + β)) 0 4 2 ∧
      Mixed OM (exactRecord β) (indAtLeast β 3)) :=
  ⟨⟨steady_four β, dip_two β, same_record_mixed β⟩, ⟨liftSteady_time β, liftDip_time β, exactRecord_mixed β⟩⟩

end

end ASIInterp.Dynamics18.Basin
