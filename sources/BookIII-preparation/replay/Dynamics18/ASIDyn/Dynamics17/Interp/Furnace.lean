import ASIDyn.Dynamics17.Math.Joint
import ASIDyn.Dynamics16.Interp.Furnace

/-!
# ASIDyn.Dynamics17.Interp.Furnace — burner time, event sides and joint readings on one history

STATUS: Private candidate of the isolated ASI extension (Dynamics17; not accepted, not promoted; Cascade unchanged).
An interpretation on the declared Dynamics12 furnace (`fur`, `Ev`) through the Dynamics14 model `M` (actual histories
over `[0, 15]` from `s0`) and the Dynamics16 witnesses.  No warm-up law and no inference about an appliance.

## Results

| result | declaration |
|---|---|
| **exact inference**: on `M` (start burner condition fixed by the model: start `s0`, burner off) the exact ordered log determines the burner time; two cases with the same log have the same certificates | `exactLog_same_time`, `exactLog_answers` |
| the same from the reduced burner monitor | `monitor_same_time` |
| **order at one stamp, carried**: the order-erasing record gives `11` against `0` (Dynamics16 `order_mixed`) | `order_eleven_zero` |
| **event side versus following interval**: both histories visit a firing present at the stamp `4`; they agree on `(0, 4)`, and differ on the whole following interval `(4, 15]` (the stop instant included): firing against not | `order_event_side`, `order_before`, `order_following` |
| **opposite sides at one stamp**: at `4` in `fireThenRel` the burner fires on the pre-side of `callOff` and the call is off on its post-side; no visited present has both | `noCall_overlap_at_four` |
| **the overlap at a stamp is blind to order too**: in `relThenFire` the call is released BEFORE ignition, and `4` is still in the overlap | `relThenFire_overlap_at_four` |
| **the distinction disappears from elapsed time**: "firing without a call" has joint time `0` on every furnace history and window (formation), and so does the overlap | `noCall_joint_zero`, `noCall_overlap_zero` |
| **joint time from the exact log**: "calling, not firing" via the product state scan | `callNotFiring_of_log`; `steady` `12`, `interrupted` `8`, `relThenFire` `4`, `fireThenRel` `15` |
| under law F the joint amount "calling, not firing" IS demand time minus firing time, on every history and window: a coupling law makes separate amounts determine this joint amount | `callNotFiring_eq_diff` |
| the joint amount depends on order at one stamp: the order-erasing record leaves `4` against `15` (the separate firing amounts differ too, `11` against `0`) | `order_joint_differs` |

**Why the joint scan works here.**  The pair `(call, burner)` is a function of the present that is constant on every
segment (law S) and has a step law (`callStep`, `burnerStep`), so the product state scan (`Hist.timeIn_logScanS`)
applies to any question on the pair.  The formation law (`Formed`: firing only in `run`, `run` only under a call)
is what makes "firing without a call" hold at no visited present; the opposite-side overlap at a stamp is not a
violation of it.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics17.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace

noncomputable section

/-! ## Exact inference from the ordered log -/

/-- **Two cases of `M` with the same exact ordered log have the same burner time**, every certificate.  The start
burner condition ("off") is fixed by the model `M` (start `s0`), not read from a record. -/
theorem exactLog_same_time (h h' : RCase) (hadm : M.Adm h) (hadm' : M.Adm h') (hl : h.ops = h'.ops) {d : ℝ} :
    h.hist.TimeIn Firing 0 15 d ↔ h'.hist.TimeIn Firing 0 15 d := by
  have c := firing_in_M h hadm
  have c' := firing_in_M h' hadm'
  rw [← hl] at c'
  exact ⟨fun hd => (c'.of_eq (hd.unique c).symm), fun hd => (c.of_eq (hd.unique c').symm)⟩

/-- **The exact log answers every threshold question**: on the record "the log is `l`", "fired at least `τ`" is
determined true when `τ` is at most the scan, determined false otherwise (given one case with that log). -/
theorem exactLog_answers (l : List (ℝ × Op)) (τ : ℝ) (h₀ : RCase) (hadm : M.Adm h₀) (hl : h₀.ops = l) :
    (τ ≤ Hist.logScan burnerStep false 0 15 l →
      DeterminedTrue M (fun h => h.ops = l) (firedAtLeast τ)) ∧
    (¬ τ ≤ Hist.logScan burnerStep false 0 15 l →
      DeterminedFalse M (fun h => h.ops = l) (firedAtLeast τ)) := by
  constructor
  · intro hτ
    exact DeterminedTrue.intro h₀ hadm hl fun h ha hh => (firedAtLeast_iff τ h ha).2 (hh ▸ hτ)
  · intro hτ
    exact DeterminedFalse.intro h₀ hadm hl fun h ha hh hq => hτ (hh ▸ (firedAtLeast_iff τ h ha).1 hq)

/-- The same from the reduced monitor record. -/
theorem monitor_same_time (h h' : RCase) (hadm : M.Adm h) (hadm' : M.Adm h') (hm : monitor h = monitor h') {d : ℝ} :
    h.hist.TimeIn Firing 0 15 d ↔ h'.hist.TimeIn Firing 0 15 d := by
  have c := firing_of_monitor h hadm rfl
  have c' := firing_of_monitor h' hadm' rfl
  rw [← hm] at c'
  exact ⟨fun hd => (c'.of_eq (hd.unique c).symm), fun hd => (c.of_eq (hd.unique c').symm)⟩

/-! ## Order at one stamp: event side against the following interval -/

/-- **Carried**: the order-erasing record gives `11` and `0`. -/
theorem order_eleven_zero :
    relThenFire.hist.TimeIn Firing 0 15 11 ∧ fireThenRel.hist.TimeIn Firing 0 15 0 ∧
      Mixed M (logUpToOrder [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)]) (firedAtLeast 1) :=
  ⟨relThenFire_firing, fireThenRel_firing, order_mixed⟩

/-- **The same event-side truth**: both histories visit a firing present at the stamp `4`. -/
theorem order_event_side :
    (4 : ℝ) ∈ relThenFire.hist.timesAny Firing ∧ (4 : ℝ) ∈ fireThenRel.hist.timesAny Firing :=
  ⟨⟨sR, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_refl _, by norm_num, rfl⟩))))), rfl⟩,
    ⟨sR, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩⟩

theorem relThenFire_visits_after {t : ℝ} (h4 : 4 < t) (v : Pres) (hv : relThenFire.hist.Visits t v) : v = sR := by
  simp only [relThenFire, relThenFireHist, hold, Hist.Visits] at hv
  rcases hv with ⟨_, h, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rfl
  · rfl

theorem fireThenRel_visits_after {t : ℝ} (h4 : 4 < t) (v : Pres) (hv : fireThenRel.hist.Visits t v) : v = s0 := by
  simp only [fireThenRel, fireThenRelHist, hold, Hist.Visits] at hv
  rcases hv with ⟨_, h, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rfl
  · rfl

theorem relThenFire_visits_before {t : ℝ} (h4 : t < 4) (v : Pres) (hv : relThenFire.hist.Visits t v) : v = s0 := by
  simp only [relThenFire, relThenFireHist, hold, Hist.Visits] at hv
  rcases hv with ⟨_, _, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨h, _, _⟩ | ⟨e, _⟩
  · rfl
  all_goals linarith

theorem fireThenRel_visits_before {t : ℝ} (h4 : t < 4) (v : Pres) (hv : fireThenRel.hist.Visits t v) : v = s0 := by
  simp only [fireThenRel, fireThenRelHist, hold, Hist.Visits] at hv
  rcases hv with ⟨_, _, rfl⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨h, _, _⟩ | ⟨e, _⟩
  · rfl
  all_goals linarith

/-- **Before the stamp the two agree**: no firing on `(0, 4)` in either. -/
theorem order_before :
    relThenFire.hist.TimeIn Firing 0 4 0 ∧ fireThenRel.hist.TimeIn Firing 0 4 0 :=
  ⟨Dur.empty (by norm_num) fun t _ h2 ⟨v, hv, hf⟩ => by
      rw [relThenFire_visits_before h2 v hv] at hf; exact absurd hf (by decide),
    Dur.empty (by norm_num) fun t _ h2 ⟨v, hv, hf⟩ => by
      rw [fireThenRel_visits_before h2 v hv] at hf; exact absurd hf (by decide)⟩

/-- **The order changes the following interval**: on `(4, 15]` (the stop instant included) `relThenFire` fires and
`fireThenRel` does not; in duration `11` against `0` on `[4, 15]`. -/
theorem order_following :
    (∀ t, 4 < t → t ≤ 15 → t ∈ relThenFire.hist.timesAny Firing ∧ t ∉ fireThenRel.hist.timesAny Firing) ∧
      relThenFire.hist.TimeIn Firing 4 15 11 ∧ fireThenRel.hist.TimeIn Firing 4 15 0 := by
  have pt : ∀ t, 4 < t → t ≤ 15 → t ∈ relThenFire.hist.timesAny Firing ∧ t ∉ fireThenRel.hist.timesAny Firing :=
    fun t h1 h2 => ⟨⟨sR, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_lt h1, h2, rfl⟩))))),
      rfl⟩, fun ⟨v, hv, hf⟩ => by rw [fireThenRel_visits_after h1 v hv] at hf; exact absurd hf (by decide)⟩
  exact ⟨pt, (Dur.full (by norm_num) fun t h1 h2 => (pt t h1 (le_of_lt h2)).1).of_eq (by norm_num),
    Dur.empty (by norm_num) fun t h1 h2 => (pt t h1 (le_of_lt h2)).2⟩

/-! ## Opposite sides at one stamp: firing without a call -/

/-- The call is off. -/
abbrev NoCall (x : Pres) : Prop := x.call = false

/-- **No formed present fires without a call** (law F). -/
theorem formed_not_firing_noCall {x : Pres} (hx : Formed x) : ¬ (Firing x ∧ NoCall x) := by
  rintro ⟨hb, hc⟩
  have hr : x.ctrl = Ctrl.run := hx.1.1 hb
  have hcall : x.call = true := hx.2 (by rw [hr]; decide)
  rw [hc] at hcall
  exact Bool.false_ne_true hcall

/-- Every visited present of a furnace history is formed. -/
theorem visits_formed_fur {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {t : ℝ} {v : Pres} (hv : h.Visits t v) :
    Formed v :=
  Hist.visits_formed (fun _ _ _ hE => ev_formed hE) h hv

/-- **At the stamp `4` of `fireThenRel`**: the burner fires on the pre-side of `callOff` (`sR`), the call is off on
its post-side (`sQ`); `4` is in the overlap of the two time sets and not in the joint time set. -/
theorem noCall_overlap_at_four :
    (4 : ℝ) ∈ fireThenRel.hist.timesAny Firing ∩ fireThenRel.hist.timesAny NoCall ∧
      (4 : ℝ) ∉ fireThenRel.hist.timesAny (fun v => Firing v ∧ NoCall v) :=
  Hist.overlap_at_step fireThenRel.hist Firing NoCall (o := Op.callOff) (u := sR) (w := sQ)
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) rfl rfl
    fun _ hv => formed_not_firing_noCall (visits_formed_fur fireThenRel.hist hv)

/-- **The joint time of "firing without a call" is `0` on every furnace history and window.** -/
theorem noCall_joint_zero {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {s e : ℝ} (hse : s ≤ e) :
    h.TimeIn (fun v => Firing v ∧ NoCall v) s e 0 :=
  Hist.timeIn_joint_zero_of_never h _ _ hse fun _ _ hv => formed_not_firing_noCall (visits_formed_fur h hv)

/-- **… and the overlap occupies `0` too**, on every furnace history and window: the stamp instants disappear from
elapsed time.  (Generalized from `fireThenRel` on `[0, 15]` after the separated review, `REVIEW_DYN17_A`, F7.) -/
theorem noCall_overlap_zero {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {s e : ℝ} (hse : s ≤ e) :
    Dur (h.timesAny Firing ∩ h.timesAny NoCall) s e 0 :=
  (Hist.timeIn_joint_iff_overlap h Firing NoCall).1 (noCall_joint_zero h hse)

/-- **The overlap at a stamp is blind to order as well as to sides**: in `relThenFire` the call is released and
restored BEFORE the ignition at `4`, and `4` is still in the overlap — it pairs the post-side of `callOff` with the
post-side of `ignite`.  (Adopted from the separated review, `REVIEW_DYN17_A`, probe `P4`.) -/
theorem relThenFire_overlap_at_four :
    (4 : ℝ) ∈ relThenFire.hist.timesAny Firing ∩ relThenFire.hist.timesAny NoCall ∧
      (4 : ℝ) ∉ relThenFire.hist.timesAny (fun v => Firing v ∧ NoCall v) := by
  refine ⟨⟨(order_event_side).1, ⟨sQ, ?_, rfl⟩⟩, fun ⟨v, hv, hpq⟩ =>
    formed_not_firing_noCall (visits_formed_fur relThenFire.hist hv) hpq⟩
  simp only [relThenFire, relThenFireHist, hold, Hist.Visits]
  norm_num

/-! ## Joint time from the exact log -/

/-- The pair (call, burner). -/
def cb (x : Pres) : Bool × Bool := (x.call, x.burner)

/-- The joint step law on the pair. -/
def cbStep (o : Op) (s : Bool × Bool) : Bool × Bool := (callStep o s.1, burnerStep o s.2)

theorem cb_law : ∀ o u w, Ev o u w → cb w = cbStep o (cb u) := fun o u w h => by
  show (w.call, w.burner) = (callStep o u.call, burnerStep o u.burner)
  rw [call_law o u w h, burner_law o u w h]

/-- Law S on the pair. -/
theorem segConstS_fur {σ : Type} (α : Pres → σ) :
    ∀ {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y), h.SegConstS α
  | _, _, _, _, Hist.done _ _ _ => trivial
  | _, _, _, _, Hist.seg _ _ hp _ rest => ⟨fun _ h1 h2 => congrArg α (seg_const hp h1 h2), segConstS_fur α rest⟩
  | _, _, _, _, Hist.evt _ _ rest => segConstS_fur α rest

/-- Calling and not firing. -/
def callNotFiringQ (s : Bool × Bool) : Bool := s.1 && !s.2

/-- **The joint time of "calling, not firing" from the start pair and the exact ordered log.** -/
theorem callNotFiring_of_log {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.TimeIn (fun v => callNotFiringQ (cb v) = true) a c (Hist.logScanS cbStep callNotFiringQ (cb x) a c l) :=
  Hist.timeIn_of_logS cb cbStep callNotFiringQ cb_law h (segConstS_fur cb h) rfl hl

theorem steady_callNotFiring : steady.hist.TimeIn (fun v => callNotFiringQ (cb v) = true) 0 15 12 :=
  (callNotFiring_of_log steady.hist steady_ops).of_eq
    (by norm_num [Hist.logScanS, steadyLog, cbStep, callStep, burnerStep, callNotFiringQ, cb, steady, s0])

theorem interrupted_callNotFiring : interrupted.hist.TimeIn (fun v => callNotFiringQ (cb v) = true) 0 15 8 :=
  (callNotFiring_of_log interrupted.hist interrupted_ops).of_eq
    (by norm_num [Hist.logScanS, interruptedLog, cbStep, callStep, burnerStep, callNotFiringQ, cb, interrupted, s0])

theorem relThenFire_callNotFiring : relThenFire.hist.TimeIn (fun v => callNotFiringQ (cb v) = true) 0 15 4 :=
  (callNotFiring_of_log relThenFire.hist relThenFire_ops).of_eq
    (by norm_num [Hist.logScanS, cbStep, callStep, burnerStep, callNotFiringQ, cb, relThenFire, s0])

theorem fireThenRel_callNotFiring : fireThenRel.hist.TimeIn (fun v => callNotFiringQ (cb v) = true) 0 15 15 :=
  (callNotFiring_of_log fireThenRel.hist fireThenRel_ops).of_eq
    (by norm_num [Hist.logScanS, cbStep, callStep, burnerStep, callNotFiringQ, cb, fireThenRel, s0])

/-- Under law F a visited firing present is calling.  (Adopted from the separated review, `REVIEW_DYN17_A`,
probe `P2`.) -/
theorem firing_demand {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {t : ℝ} {v : Pres} (hv : h.Visits t v)
    (hf : Firing v) : Demand v := by
  have := formed_not_firing_noCall (visits_formed_fur h hv)
  cases hc : v.call
  · exact absurd ⟨hf, hc⟩ this
  · exact hc

/-- **A coupling law makes separate amounts determine a joint amount**: on every furnace history and window,
"calling, not firing" occupies demand time minus firing time.  (Adopted from the separated review,
`REVIEW_DYN17_A`, F1, probe `P2`.) -/
theorem callNotFiring_eq_diff {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {s e dC dF : ℝ}
    (hC : h.TimeIn Demand s e dC) (hF : h.TimeIn Firing s e dF) :
    h.TimeIn (fun v => callNotFiringQ (cb v) = true) s e (dC - dF) := by
  have hd := hC.diff_of_sub hF fun t _ _ ⟨v, hv, hf⟩ => ⟨v, hv, firing_demand h hv hf⟩
  refine hd.modify_list h.stamps fun t _ _ hl => ?_
  have hn : ¬ h.StepAt t := fun hst => hl ((Hist.mem_stamps_iff h t).2 hst)
  constructor
  · rintro ⟨⟨v, hv, hc⟩, hnf⟩
    refine ⟨v, hv, ?_⟩
    have hb : v.burner = false := by
      cases hb : v.burner
      · rfl
      · exact absurd ⟨v, hv, hb⟩ hnf
    simp [callNotFiringQ, cb, hc, hb]
  · rintro ⟨v, hv, hq⟩
    have hq' : v.call = true ∧ v.burner = false := by
      simpa [callNotFiringQ, cb] using hq
    refine ⟨⟨v, hv, hq'.1⟩, fun ⟨w, hw, hf⟩ => ?_⟩
    have := Hist.visits_unique_of_no_step h hn hv hw
    subst this
    have hf' : v.burner = true := hf
    rw [hq'.2] at hf'
    exact Bool.false_ne_true hf'

/-- **The joint amount also depends on the order at one stamp**: the order-erasing record leaves "calling, not
firing" at `4` against `15`.  This is order dependence, not a separate-versus-joint discriminator: the separate
firing amounts differ too (`11` against `0`), and under law F the joint amount is their difference from the demand
amount (`callNotFiring_eq_diff`). -/
theorem order_joint_differs :
    relThenFire.ops.Perm fireThenRel.ops ∧
      relThenFire.hist.TimeIn (fun v => callNotFiringQ (cb v) = true) 0 15 4 ∧
      fireThenRel.hist.TimeIn (fun v => callNotFiringQ (cb v) = true) 0 15 15 := by
  refine ⟨?_, relThenFire_callNotFiring, fireThenRel_callNotFiring⟩
  rw [relThenFire_ops, fireThenRel_ops]
  exact List.perm_append_comm (l₁ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])
    (l₂ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])

end

end ASIInterp.Dynamics17.Furnace
