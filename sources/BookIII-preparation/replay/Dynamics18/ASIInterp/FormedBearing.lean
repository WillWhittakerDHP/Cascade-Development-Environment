import ASIMath.Formed
import ASIInterp.BearingR

/-!
# ASIInterp.FormedBearing — the second interpretation tests a limit of the formed interface

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
MathDev-03 consumer of `ASIMath.Formed` for the unilateral-contact whole `BearingR.bDyn`.

Scope: ONLY the Boolean-boundary limit is established here.  The Boolean question "member 1 is
strictly engaged" (`1 < σ`) is *not* a continuation-sufficient boundary of `bDyn`, at positive
duration, by the same mechanism as in the thermal whole (`σ − t` cannot increase,
`bearing_maintains`).  This shows the limit is not a thermal artefact.

Not established in THIS file: continuation sufficiency of the bearer interface of `bDyn`.  It needs the
transferability premise `hxfer` of `ASIMath.orgDyn_contSufficient_bearer`, i.e. a jointly formed
completion at a new organization from a piecewise-linear balance with a kink.  That premise is proved
later, in `ASIInterp.BearingSolve` (`bearing_xfer`, by the intermediate value theorem), which gives
`bearing_bearer_contSufficient`; the value-reading contexts are in `ASIInterp.BearingContext`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.BearingR

open ASIMath ASIMath.Move

noncomputable section

/-- "Member 1 is strictly engaged." -/
def Eng (p : OPres spec.whole) : Prop := 1 < p.σ

/-- **The engagement answer is not a continuation-sufficient boundary.**  `seg1 (9/10)` (`σ = 9/10`)
and `seg1 0` (`σ = 0`) are formed and not engaged.  A run of length `7/10` from `seg1 (9/10)` reaches
`seg1 (8/5)` (`σ = 13/10`, engaged).  Every run of length `7/10` from `seg1 0` ends with
`σ ≤ 7/10` (`bearing_maintains`), so it ends not engaged. -/
theorem not_contSufficient_Eng : ¬ ContSufficient bDyn Eng := by
  intro h
  have r : Run bDyn (9 / 10) (8 / 5) (seg1 (9 / 10)) (seg1 (8 / 5)) :=
    Run.seg (by norm_num) (seg1_adm (by norm_num))
  have hb : Eng (seg1 (9 / 10)) = Eng (seg1 0) := by
    apply propext
    unfold Eng seg1
    simp only [spec, Opt3Spec.pres, σ1]
    norm_num
  obtain ⟨y', r', hy'⟩ := h (9 / 10) (8 / 5) (seg1 (9 / 10)) (seg1 0) (seg1 (8 / 5))
    (seg1_valid (by norm_num)) hb r
  have hm := bearing_maintains r' (-(9 / 10)) (by simp [seg1, spec, Opt3Spec.pres, σ1])
  have hE : Eng (seg1 (8 / 5)) := by
    unfold Eng seg1
    simp only [spec, Opt3Spec.pres, σ1]
    norm_num
  have h3 : Eng y' := hy' ▸ hE
  unfold Eng at h3
  linarith

end

end ASIInterp.BearingR
