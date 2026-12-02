import ASI_Dynamics18
import ASIDyn.Dynamics15.Interp.Schedule

/-!
# ASIDyn.Dynamics18.Interp.Schedule — consumer check: the thermal schedule at named junctions

STATUS: Private candidate of the isolated ASI extension (Dynamics18; not accepted, not promoted; Cascade unchanged).
A consumer of the public entry `ASI_Dynamics18`.  Declared thermal junction pair only; no thermal theory.

**Access beyond the public entry** (checked mechanically: separated review `REVIEW_DYN18_A`, probe `P_access`;
re-run as `verification/AccessD18.lean`).  This module imports the retained interpretation module
`ASIDyn.Dynamics15.Interp.Schedule` (and through it Dynamics10 `ThermalSchedule`, `ThermalUnshared`).  Definitions
used: `Junction`, `Bearer`, `JKey`, `JOp`, `PEd`, `thermalM`, `jr`, `op`, `mP`, `pA₁`, `pC₂` (thermal pair);
`cwI`, `cwP` (D06); `JJ`, `TOp`, `op2`, `pE₃`, `sFrame`, `stages`, `wits` (D10 `ThermalSchedule`); `witsU` (D10
`ThermalUnshared`); `JD`, `JE`, `namedSteps` (D15).  Retained results cited in proofs: `joined` (the realized
schedule assembly, D10) and `schedEnd_three`, `rec_sides`, `unshared_no_history` (D15).  The actual history is rebuilt here through the generic `schedJoin_hist` (entry §2), and
the log order through the generic `Hist.stepList_stamp`.

## What is preserved

* `named_history`: an actual history over `[0, 3]` whose occurrences are EXACTLY the three named junction steps
  (`jr` from `pA₁ 1` to the named intermediate `mP`, `op` from `mP` to `pC₂ 1`, `op2` from `pC₂ 2` to `pE₃ 2`), with
  the log order `jr, op` at `1` and `op2` at `2`.
* `shared_intermediate`: on every such history the present after the first occurrence and before the second is the
  SAME named present `mP` (Dynamics15 `rec_sides`).
* `unshared_adverse`: matching retained readouts do not identify the junctions; no actual history has the unshared
  junction list as its occurrences (Dynamics15 `unshared_no_history`, at its scope).
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics18.Schedule

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision ASIMath.Dynamics.Readings
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIMath.Dynamics.Schedule ASIMath.Inquiry
open ASIInterp.Dynamics.Thermal ASIInterp.Dynamics.TwoEvent.Thermal ASIInterp.Dynamics.Schedule.Thermal
open ASIInterp.Dynamics.Thermal.Downstream ASIInterp.Dynamics.Schedule.ThermalUnshared
open ASIInterp.Dynamics15.Schedule

noncomputable section

/-- **The schedule as one actual history at named junctions**, rebuilt through the generic bridge. -/
theorem named_history :
    ∃ h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3),
      h.stepList = namedSteps ∧ h.ops = [(1, MOp.pass jr), (1, MOp.shared op), (2, MOp.shared op2)] := by
  have r : ∃ h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3),
      Tracks thermalM.conn.key
          (schedWord 0 (cPair (common cwI cwP)) (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) wits)) h ∧
        h.stepList = namedSteps :=
    schedJoin_hist (SFrame.tframe sFrame) schedEnd_three joined
  obtain ⟨h, -, hs⟩ := r
  refine ⟨h, hs, ?_⟩
  rw [← Hist.stepList_stamp, hs]
  rfl

/-- **The named intermediate is shared**: after the first occurrence and before the second, the same `mP`. -/
theorem shared_intermediate (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3)) (hs : h.stepList = namedSteps) (v : JJ) :
    (h.Eligible (Window.after 0) v ↔ v = mP) ∧ (h.Eligible (Window.before 1) v ↔ v = mP) :=
  ⟨(rec_sides h hs v).2.1, (rec_sides h hs v).2.2.1⟩

/-- **Adverse, kept at its scope**: same readouts, no actual history through the unshared junctions. -/
theorem unshared_adverse :
    keysOf thermalM.conn.key (pA₁ 1) witsU = keysOf thermalM.conn.key (pA₁ 1) wits ∧
      ∀ {a c : ℝ} {x y : JJ} (h : Hist JD JE a c x y),
        h.stepList ≠ schedSteps (pA₁ 1) (jointStages stages) witsU :=
  unshared_no_history

end

end ASIInterp.Dynamics18.Schedule
