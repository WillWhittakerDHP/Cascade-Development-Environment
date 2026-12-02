import BookIII.Furnace.Field

/-!
# BookIII.Furnace.Bucket — the same-clock record criterion on the furnace, and the premise the draft omitted

* `window_premise_needed`: the draft's Proposition 11.2 as written (same start value, same stamps, same
  operations at each stamp, composites agreeing) is false without a common span: two histories that hold the
  burner on, with empty logs, over `[0, 1]` and `[0, 2]`, satisfy every stated premise and fire for `1` and
  `2`.  The repaired statement is `Cascade.History.timeIn_iff_of_after_eq` (ONE span).  Inside the furnace
  family the span is supplied by the type of a case (`RCase` is histories over `[0, 15]`).
* `firing_after_differs`: at clock `4` the burner's composites differ at the value reached — the criterion
  fails, as it must (`field_at_four`).
* `demand_after_agrees`, `call_maps_do_not_commute`, `demand_timeIn_iff`: for the call the composites agree at
  the value reached although the step maps do not commute; the criterion applies and the two histories spend
  the same time under demand over every window.
-/

set_option autoImplicit false

namespace Cascade.History.Furnace

open ASIMath ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace

/-- Hold the burner on over `[0, c]`: one segment, no operation. -/
noncomputable def onFor (c : ℝ) (hc : 0 ≤ c) : Hist fur Ev 0 c sR sR :=
  hold sR_formed hc (Hist.done c sR sR_formed)

theorem onFor_ops (c : ℝ) (hc : 0 ≤ c) : (onFor c hc).ops = [] := rfl

theorem onFor_firing (c : ℝ) (hc : 0 ≤ c) : (onFor c hc).TimeIn Firing 0 c c :=
  (firing_of_log (onFor c hc) (onFor_ops c hc)).of_eq (by simp [Hist.logScan, sR])

/-- **The common span is a premise.**  Two histories with the same start present, no stamp and no operation —
so the same stamps, the same (empty) multiset at every stamp, and nothing to compose — fire for `1` and for
`2`: over their own spans, and also over the common window `[0, 2]`. -/
theorem window_premise_needed :
    (onFor 1 (by norm_num)).ops = (onFor 2 (by norm_num)).ops ∧
      (onFor 1 (by norm_num)).TimeIn Firing 0 1 1 ∧ (onFor 2 (by norm_num)).TimeIn Firing 0 2 2 ∧
      (onFor 1 (by norm_num)).TimeIn Firing 0 2 1 := by
  refine ⟨rfl, onFor_firing 1 _, onFor_firing 2 _, ?_⟩
  exact (Dur.cat (onFor_firing 1 (by norm_num))
    (Hist.timesAny_dur_after (onFor 1 (by norm_num)) Firing (le_refl 1) (by norm_num))).of_eq (by norm_num)

/-- So no statement of the form "same start value, stamps and same-stamp composites ⟹ same time in every
condition" can hold across spans: the durations over the common window `[0, 2]` differ. -/
theorem no_bucket_criterion_across_spans :
    ¬ ∀ d, (onFor 1 (by norm_num)).TimeIn Firing 0 2 d ↔ (onFor 2 (by norm_num)).TimeIn Firing 0 2 d := fun h => by
  have := ((h 1).1 window_premise_needed.2.2.2).unique (onFor_firing 2 (by norm_num))
  norm_num at this

/-! ## The criterion at clock 4 -/

/-- **For the burner the composites differ at the value reached**: after clock `4` the value is "on" after
release-then-fire and "off" after fire-then-release. -/
theorem firing_after_differs {t : ℝ} (ht : 4 ≤ t) :
    after burnerStep false relThenFire.ops t = true ∧ after burnerStep false fireThenRel.ops t = false := by
  rw [relThenFire_ops, fireThenRel_ops]
  simp [after, ht, burnerStep]

/-- **For the call the composites agree at the value reached**, at every time. -/
theorem demand_after_agrees (t : ℝ) :
    after callStep true relThenFire.ops t = after callStep true fireThenRel.ops t := by
  rw [relThenFire_ops, fireThenRel_ops]
  by_cases ht : (4 : ℝ) ≤ t <;> simp [after, ht, callStep]

/-- ... although the call's step maps do not commute. -/
theorem call_maps_do_not_commute :
    callStep Op.callOff (callStep Op.callOn true) ≠ callStep Op.callOn (callStep Op.callOff true) := by
  decide

/-- **The repaired criterion, applied**: the two histories at clock `4` spend the same time under demand, and
in every condition on the call, over every window. -/
theorem demand_timeIn_iff (Q : Bool → Prop) {s e d : ℝ} :
    relThenFire.hist.TimeIn (fun v => Q v.call) s e d ↔ fireThenRel.hist.TimeIn (fun v => Q v.call) s e d :=
  timeIn_iff_of_after_eq (fun v : Pres => v.call) callStep call_law relThenFire.hist fireThenRel.hist
    (keptOnSegments_of_constant fur_segmentsConstant _ _) (keptOnSegments_of_constant fur_segmentsConstant _ _)
    (fun t _ _ _ _ => demand_after_agrees t) Q

/-- By the exact form of the criterion, the two histories must differ on some duration question about the
burner; `field_at_four` exhibits it. -/
theorem firing_not_all_durations_equal :
    ¬ ∀ (Q : Bool → Prop) (s e d : ℝ),
      relThenFire.hist.TimeIn (fun v => Q v.burner) s e d ↔ fireThenRel.hist.TimeIn (fun v => Q v.burner) s e d :=
  fun H => by
    have := after_eq_of_timeIn_iff (fun v : Pres => v.burner) burnerStep burner_law relThenFire.hist
      fireThenRel.hist (keptOnSegments_of_constant fur_segmentsConstant _ _)
      (keptOnSegments_of_constant fur_segmentsConstant _ _) H 5 (by norm_num) (by norm_num)
      (fun hst => by
        obtain ⟨e, he, h5⟩ := (stepAt_iff_stamp relThenFire.hist 5).1 hst
        rw [show relThenFire.hist.ops = _ from relThenFire_ops] at he
        simp at he
        rcases he with rfl | rfl | rfl | rfl <;> norm_num at h5)
      (fun hst => by
        obtain ⟨e, he, h5⟩ := (stepAt_iff_stamp fireThenRel.hist 5).1 hst
        rw [show fireThenRel.hist.ops = _ from fireThenRel_ops] at he
        simp at he
        rcases he with rfl | rfl | rfl | rfl <;> norm_num at h5)
    have h5 := firing_after_differs (t := 5) (by norm_num)
    rw [show relThenFire.hist.ops = relThenFire.ops from rfl, show fireThenRel.hist.ops = fireThenRel.ops from rfl,
      show relThenFire.start.burner = false from rfl, show fireThenRel.start.burner = false from rfl,
      h5.1, h5.2] at this
    exact Bool.noConfusion this

end Cascade.History.Furnace
