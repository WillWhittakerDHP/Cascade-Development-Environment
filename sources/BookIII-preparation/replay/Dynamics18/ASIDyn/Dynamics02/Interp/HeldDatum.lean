import ASIDyn.Dynamics02.Math.Adverse

/-!
# ASIDyn.Dynamics02.Interp.HeldDatum — an installed datum that a boundary reading does not show

Module path `ASIDyn.Dynamics02.Interp.HeldDatum` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIInterp.+` glob).  Declarations stay in the namespace
`ASIInterp.Dynamics.TimeSubdivision.HeldDatum`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Interpreted reading of the adverse case `ASIMath.Dynamics.TimeSubdivision.heldDyn`.

## Reading

A member is described at its boundary by a temperature reading (the retained value, `ℝ`) and carries an
INSTALLED conductance (the held datum, `ℝ`).  SUPPLIED LAW (an idealization, stated here and not derived):
within an event-free block the installed conductance does not change; only an event (a replacement or
admission, outside this block) could change it.  The boundary reading may follow any profile.  The same
situation — two presents with one retained key and different installed data — occurs in the accepted
thermal whole (`ASIInterp.ResponseBoundaryThermalJoint.pS_key`); that file is not imported here and nothing
is claimed about its segment law.

## The case

Reading profile `20 + t` on `[0, 2]` (not constant), cut at `1`.  The first piece is realized with
installed conductance `1`, the second with `3/2`.  At the cut both pieces read `21`.

* `reading_agrees_installed_differs`: the two neighbouring pieces are each realized, their readings at the
  cut are equal, their full presents differ, and the retained-level run of the two-piece history exists.
* `no_history_between_anchors`: there is NO realization, of the cut history or of the uncut one, from
  `(20, 1)` at time `0` to `(22, 3/2)` at time `2`.  This refutes existence for the required anchors, not
  merely the gluing of the two chosen witnesses (`chosen_witnesses_do_not_glue` states the latter).
* `fitted_history_derived`, `fitted_history_keeps_start_datum`: fitting from the chosen start does give a
  history with the same reading profile, ending at `(22, 1)` — the start's installed conductance, not the
  anchor's.  The first is derived through `held_segFit`; the second is the direct construction.

Limit of the reading.  "Temperature reading" and "installed conductance" are labels on the two components
of `heldDyn ℝ ℝ`.  No law in this file links the reading to the conductance; the only law is that the held
component does not change within the block.  The case discriminates the mathematics, not a thermal model.

What would remove the obstruction: equality of the full presents at the cut (then the pieces glue by the
existing `ILaw.join_adm_iff`), or an event at the cut that changes the installed datum (outside this
event-free scope).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.TimeSubdivision.HeldDatum

open ASIMath ASIMath.TimedInput ASIMath.Dynamics.TimeSubdivision

noncomputable section

/-- The member: boundary temperature reading with an installed conductance held within the block. -/
abbrev member : Dyn ℝ (ℝ × ℝ) := heldDyn ℝ ℝ

/-- The boundary reading profile. -/
def reading : ℝ → ℝ := fun t => 20 + t

theorem reading_nonconstant : reading 0 ≠ reading 2 := by
  norm_num [reading]

theorem reading_agrees_installed_differs :
    Realizes member Prod.fst (pieces 0 [(1, reading)]) (reading 0, 1) (reading 1, 1) ∧
      Realizes member Prod.fst (pieces 1 [(2, reading)]) (reading 1, 3 / 2) (reading 2, 3 / 2) ∧
      Prod.fst (reading 1, (1 : ℝ)) = Prod.fst (reading 1, (3 / 2 : ℝ)) ∧
      (reading 1, (1 : ℝ)) ≠ (reading 1, (3 / 2 : ℝ)) ∧
      KRun member Prod.fst (pieces 0 [(1, reading), (2, reading)]) (reading 0) (reading 2) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ :=
    cut_keys_agree_not_glue (K := ℝ) (H := ℝ) reading (h := 1) (h' := 3 / 2) (by norm_num)
      (a := 0) (c := 1) (b := 2) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem chosen_witnesses_do_not_glue :
    ¬ member.L.Adm 0 2 (join (fun t => (reading t, (1 : ℝ))) (fun t => (reading t, (3 / 2 : ℝ))) 1) :=
  held_no_join reading (by norm_num) (by norm_num) (by norm_num)

theorem no_history_between_anchors :
    ¬ Realizes member Prod.fst (pieces 0 [(1, reading), (2, reading)]) (reading 0, 1) (reading 2, 3 / 2) ∧
      ¬ Realizes member Prod.fst (pieces 0 [(2, reading)]) (reading 0, 1) (reading 2, 3 / 2) := by
  obtain ⟨-, -, -, -, -, -, h7, h8⟩ :=
    cut_keys_agree_not_glue (K := ℝ) (H := ℝ) reading (h := 1) (h' := 3 / 2) (by norm_num)
      (a := 0) (c := 1) (b := 2) (by norm_num) (by norm_num)
  exact ⟨h7, h8⟩

/-- The same, DERIVED through fitting: starting from the history that holds the other conductance `3/2`,
`SegFit` refits from `(20, 1)`; the fitted history reads `22` at the end and still holds conductance `1`. -/
theorem fitted_history_derived :
    ∃ y' : ℝ × ℝ, Realizes member Prod.fst (pieces 0 [(1, reading), (2, reading)]) (reading 0, 1) y' ∧
      y'.1 = reading 2 ∧ y'.2 = 1 :=
  held_refit reading 1 (3 / 2) (by norm_num) (by norm_num)

theorem fitted_history_keeps_start_datum :
    Realizes member Prod.fst (pieces 0 [(1, reading), (2, reading)]) (reading 0, 1) (reading 2, 1) :=
  held_fit_other_end reading 1 (by norm_num) (by norm_num)

end

end ASIInterp.Dynamics.TimeSubdivision.HeldDatum
