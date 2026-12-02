import ASIDyn.Dynamics03.Interp.ThermalExchange

/-!
# ASIDyn.Dynamics03.Interp.ThermalGuard — a model in which the edit's GUARD alone blocks the exchange

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 interpretation: an adverse control for `ASIDyn.Dynamics03.Math.Exchange`.  Adopted from the separated
review (probe P7), which found that no model in the reviewed candidate made the guard premise discriminate: both
declared guards of `ThermalMixed` ignore the reference.

## The declared example law

The same junction pair, with ONE passive-side edit whose guard READS the reference (`gEdit`):
"re-split the cold branches to `(3, 1)`, permitted only while the hot-side reference is at least `5`".
The update is the re-split of `ThermalMixed`.  The reference threshold is an example premise chosen to make the
guard fail at the reference the shared operation supplies; it models nothing.

## What is proved

* `guard_alone_blocks`: from `x₀` (passive reference `6`) the idle-first route "edit, then shared `addCold 1`"
  reaches `yP`; the alternate intermediate completion EXISTS (the original bearer is formable at the new reference
  `4`); the guard FAILS at `4`; and there is no shared-first route to `yP`.  So of the two exchange premises it is
  the guard, not formation, that fails here.  Compare `ThermalExchange.completion_alone_blocks`, where the guard
  holds and formation fails.  The two premises are independent.
* `guard_alone_blocks_idleFirst`: from `nP` (passive reference `4`) the edited bearer is formable at the current
  reference, the guard fails, and no idle-first route leaves `nP`.

Scope.  A control model under a declared law.  No physical claim.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.GuardModel

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIInterp.Dynamics.Thermal

noncomputable section

/-- A passive edit whose guard reads the reference: re-split to `(3, 1)`, permitted only while the hot-side
reference is at least `5`. -/
def gEdit : BEdit Bearer ℝ Unit := ⟨fun _ _ r => 5 ≤ r, fun _ β => β.resplit [3, 1]⟩

/-- Its edit step. -/
def GRel : Unit → Junction → Junction → Prop := gEdit.Rel jReform Junction.Formed

theorem gEv_formed {x y : Junction} (h : ∃ j, GRel j x y) : x.Formed ∧ y.Formed := by
  obtain ⟨j, h⟩ := h
  exact ⟨h.1, h.2.1⟩

/-- The passive junction with that edit as its only event. -/
def gDyn : Dyn ℝ Junction := jDyn (fun x y => ∃ j, GRel j x y) gEv_formed

/-- The one-way pair on it. -/
def gW : OneWay Junction Junction JKey JKey JOp Bearer ℝ where
  D₁ := initDyn
  D₂ := gDyn
  π₁ := Junction.key
  π₂ := Junction.key
  Op := OpRel
  op_ev := fun o _ _ h => ⟨o, h⟩
  F := jReform
  out := JKey.T
  rin := JKey.ref
  rin_ref := fun _ => rfl

/-- The mixed pair with the reference-reading edit. -/
def gM : Mixed Junction Junction JKey JKey JOp JOp Unit Bearer ℝ where
  W := gW
  L₁ := OpRel
  l₁_ev := fun o _ _ h => ⟨o, h⟩
  L₂ := GRel
  l₂_ev := fun j _ _ h => ⟨j, h⟩

theorem gM_editLaw : gM.EditLaw gEdit := fun _ _ _ => Iff.rfl

/-- Joint formation is that of Dynamics01's `thermal`. -/
theorem gM_Φ (x : Junction × Junction) : gM.conn.Φ x ↔ thermal.conn.Φ x := Iff.rfl

/-- This guard does read the reference: it is not a frame guard. -/
theorem gEdit_not_frame : ¬ gEdit.GuardFrame () := by
  intro h
  have h5 : gEdit.guard () βA (5 : ℝ) := by
    show (5 : ℝ) ≤ 5
    norm_num
  have h4 : (5 : ℝ) ≤ 4 := h βA 5 4 h5
  norm_num at h4

/-- **The guard premise alone blocks the exchange.**  The idle-first route exists; the alternate intermediate
completion exists; the edit's guard fails at the new reference; there is no shared-first route to the same final
present. -/
theorem guard_alone_blocks :
    (∃ m, gM.IdleFirst op () x₀ yP m) ∧
      jReform.Solv Junction.Formed (jReform.bearer x₀.2) (gW.sup yP.1) ∧
      ¬ gEdit.guard () (jReform.bearer x₀.2) (gW.sup yP.1) ∧
      ¬ ∃ n, gM.SharedFirst op () x₀ yP n := by
  have hsup : gW.sup yP.1 = 4 := event_values.2.1
  have hng : ¬ gEdit.guard () (jReform.bearer x₀.2) (gW.sup yP.1) := by
    intro h
    have h' : (5 : ℝ) ≤ gW.sup yP.1 := h
    rw [hsup] at h'
    norm_num at h'
  refine ⟨?_, ?_, hng, Mixed.sharedFirst_blocked_guard gM_editLaw hng⟩
  · have hop : OpRel op x₀.1 yP.1 := shared_first.1
    have hx : gM.conn.Φ x₀ := x₀_formed
    have hy : gM.conn.Φ yP := yP_formed
    have hg : gEdit.guard () (jReform.bearer x₀.2) (jReform.ref x₀.2) := by
      show (5 : ℝ) ≤ 6
      norm_num
    have hs : jReform.Solv Junction.Formed (gEdit.upd () (jReform.bearer x₀.2)) (jReform.ref x₀.2) :=
      ⟨solve βC 6, solve_formed βC_inst (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num),
        rfl, rfl⟩
    exact (Mixed.idleFirst_iff gM_editLaw op () x₀ yP).2 ⟨hop, hx, hy, hg, hs, rfl⟩
  · rw [hsup]
    exact ⟨solve βA 4, solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩

/-- The guard clause of the idle-first characterization is likewise independent of its completion clause: from
`nP` (passive reference `4`) the edited bearer IS formable at the current reference, the guard fails there, and no
idle-first route leaves `nP` to any endpoint. -/
theorem guard_alone_blocks_idleFirst (y : Junction × Junction) :
    jReform.Solv Junction.Formed (gEdit.upd () (jReform.bearer nP.2)) (jReform.ref nP.2) ∧
      ¬ ∃ m, gM.IdleFirst op () nP y m := by
  constructor
  · exact ⟨solve βC 4, solve_formed βC_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩
  · refine Mixed.idleFirst_blocked_guard gM_editLaw ?_
    intro h
    have h' : (5 : ℝ) ≤ 4 := h
    norm_num at h'

end

end ASIInterp.Dynamics.Thermal.GuardModel
