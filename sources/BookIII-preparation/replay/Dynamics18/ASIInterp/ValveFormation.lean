import ASIInterp.ValveCoupling
import ASIMath.CoupledFormation

/-!
# ASIInterp.ValveFormation — the actual C30 valve consumed through coupled formation

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-12 construction.  The read-only `Cascade` 3.0.0 reference (which imports Mathlib); no direct Mathlib import.

## What this file does

`ASIInterp.ValveCoupling` ports the actual frozen C30 motor-operated-valve account: the joint element
account `jAccR` over configurations `Cfg`, the two kind accounts `cmM` (stored command) and `pmM`
(obturator position) built from the actual `CMStep`/`PMStep` relations, their coupling `valveK`, and the
proved bisimulation `valve_bisim` (for any supplied cross-kind admissibility `K`).  `ASIMath.CoupledFormation`
shows that an admissible edge of a coupling is exactly a valid present of an organized whole whose
**shared assignment is the pair of cross-read readouts**.  This file joins them:

* `valve_step_present_valid` — every admissible step of the actual joint valve account is a **valid
  present** of the coupled valve whole (the readout pair `(cm, pm)` is the shared assignment: the limit
  switch's read of the position and the actuation's read of the stored command are the cross-reads).
* `valve_present_lifts` — conversely every valid present of the coupled valve whole whose borne states
  are the image of an admissible joint configuration comes from an admissible joint step on some
  external input (the lifting half of `valve_bisim`).
* `valve_Kopen_not_formed` — the actual supplied constraint `Kopen` of `MV_Kopen_deadlock` leaves a
  borne state, admissible in the supplied sense, at which **no present is formed** on a particular input:
  formation is not the supplied admissibility.  (Totality of the two kind accounts is **not** proved here and is not
  claimed; `cm_functional` gives only functionality of the control-kind step.)

## Qualifications

Everything physical is a supplied toy premise (`EPar`, `Cfg` over `Int`, `K`), exactly as in the frozen C30
account; nothing here is observed evidence or a real-house validation.  `valve_bisim` is conditional on
`ParOK` and `ValveShape`; the borne states of the formed whole are the kind states, not further
mechanism.  A formed present is an instant-level admissible step edge: it asserts nothing about
persistence, elapsed time or transport.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Valve

open ASIMath ASIMath.CoupledFormation

/-- The coupled valve whole: members `cmM` and `pmM`, joint admissibility `K` on the kind states. -/
abbrev valveWhole (P : EPar) (K : Cfg → Prop) : OWhole :=
  whole (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩)

/-- **Every admissible step of the actual joint valve account is a valid present** of the coupled valve
whole, at the readout pair as shared assignment. -/
theorem valve_step_present_valid (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop)
    (c : Cfg) (e : {e : Ext // ExtAdm P e}) (c' : Cfg)
    (hc : (jAccR P K).adm c) (hst : (jAccR P K).step c e c') (hc' : (jAccR P K).adm c') :
    (present (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩)
        (c.cm, c.pm) (e.1.cmd, e.1.dropV) (c'.cm, c'.pm)).Valid := by
  rw [valid_iff]
  have hb := valve_bisim P hP hs K
  exact ⟨hb.1.1 c hc, hb.1.2.1 c e c' hc hst hc', hb.1.1 c' hc'⟩

/-- **Lifting.**  A valid present of the coupled valve whole starting at the image of an admissible
joint configuration comes from an admissible joint step on some external input. -/
theorem valve_present_lifts (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop)
    (c : Cfg) (hc : (jAccR P K).adm c) (x : Int × Int) (t : Int × Int)
    (hv : (present (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩) (c.cm, c.pm) x t).Valid) :
    ∃ (e : {e : Ext // ExtAdm P e}) (c' : Cfg),
      (jAccR P K).step c e c' ∧ (jAccR P K).adm c' ∧ (e.1.cmd, e.1.dropV) = x ∧
        (c'.cm, c'.pm) = t := by
  have hb := valve_bisim P hP hs K
  obtain ⟨-, h1, h2⟩ := (valid_iff _ _ _ _ _ _).1 hv
  obtain ⟨e, c', hx, hst, hadm, hf⟩ := hb.2 c hc x t h1 h2
  exact ⟨e, c', hst, hadm, hx, hf⟩

/-- **No formed present at a supplied-admissible borne state.**  For the supplied valve `MV` with the
constraint `Kopen`, the borne state `(cm, pm) = (0, 6)` is admissible but, on the input `(2, 0)`, no
present is formed (no admissible successor exists on that input, so by `formed_iff_hasSucc` the state is not formed).
No totality of the kind accounts is asserted. -/
theorem valve_Kopen_not_formed :
    (valveK MV Kopen).adm ((0 : Int), (6 : Int)) ∧
    ∃ x, ¬ PresentConfig.Formed (W := valveWhole MV Kopen) x ()
      (asg (cmM MV) (pmM MV) ((0 : Int), (6 : Int))) := by
  obtain ⟨hadm, x, hx⟩ := MV_Kopen_deadlock
  refine ⟨hadm, x, fun hf => ?_⟩
  obtain ⟨-, s', h1, h2⟩ := (formed_iff_hasSucc (cmM MV) (pmM MV)
    (fun a b => Kopen ⟨a, b, 0, 0, 0⟩) ((0 : Int), (6 : Int)) x).1 hf
  exact hx s' ⟨h1, h2⟩

end ASIInterp.Valve
