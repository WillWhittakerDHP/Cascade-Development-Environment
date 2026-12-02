import ASIDyn.Dynamics11.Interp.ThermalHiddenRange

/-!
# ASIDyn.Dynamics11.Interp.ReceiverScope — what the Dynamics11 thermal witnesses do and do NOT show

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 interpretation.  Added after the separated review (REVIEW_DYN11_A, findings F2, F3, F4, F5, F9): these
checks and their proofs are the reviewer's probes `P04`, `P07`, `P08`, `P09`, adopted with light renaming.

## The adverse record, exactly

* `PA₁_one_lit`, `X₂_lit`: the two adverse presents written out.
* `adverse_starts_differ_only_in_lo`: they have the same initiating junction, the same receiver, and the same passive
  reference, temperature, hot conductance, cold BRANCH LIST and `hi`; they differ in the passive `lo` only (`5`
  against `0`).  `adverse_flows_equal`: their branch heat flows are equal.  So the adverse record does not use the
  branch-allocation omission that the native key already carries.
* `native_key_iff_κc`: two inner presents have the same native joint key iff they have the same compressed key and
  the same passive `lo` and `hi`.  The compressed key forgets exactly those two numbers.  The witness exercises `lo`
  only; `hi` is `100` on both sides.
* `X₂_has_other_event`: the range-limited start is not a dead present.  An outer event of `addCold (2/5)` exists
  from it (new initiator temperature exactly `5`).  The block is specific to the operand `1`.
* `outerC_not_segFit`: segment fitting of the OUTER dynamics also fails at the compressed outer record.

## Non-loading, sharpened

* `recv_completion_unique`: over every formed thermal present and for every offset there is exactly one receiver
  present that completes it.  `outer_sev_receiver`: in every outer event the receiver's successor is forced and the
  inner event is the pair's own.  `outer_runs_from`: from any formed outer present, the inner presents reachable by
  outer runs are exactly those reachable by runs of the thermal pair.

## What the separations do NOT show

* `outer_no_idle_run_at_instant` with `outer_idle_positive_span_route`: at the instant no idle-partner run of the
  outer pair joins the two event presents; over the positive span `[1, 3]` one does (lower the hot-side reference to
  `0`, install the branch there with the passive junction and the receiver held, raise it again).  The shared event
  is needed for the supplied history, not for reachability of the after-present.
* `outer_jump_inside_segment`: the receiver's `6/5 → 4/5` change can occur inside ONE outer segment with no event.
  Neither the passive junction's law nor the receiver's has a continuity condition.  In this model the event is
  forced by the initiating junction's installed change.
* `thermal_hsame_fails`: the output-keeping premise of `recvNest_run_iff_pair` fails in the named context, so that
  recovery theorem has no thermal instance.
* `converse_fails_with_receiver_events`: for a receiver that has an event of its own (here: it may change its
  installed offset by itself), runs of `right3` are NOT all runs of the receiver nest, although receiver formation
  is determinate and every inner event keeps the output.  So the eventless premise of
  `recvNest_idle_run_iff_right3` cannot be dropped.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.Downstream.ReceiverScope

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIInterp.Dynamics.Thermal ASIInterp.Dynamics.Thermal.Downstream

noncomputable section

/-- The outer present over an inner present, receiver at offset `δ₀`. -/
abbrev ov (x : Junction × Junction) : (Junction × Junction) × Receiver :=
  recvTotal.over thermal.conn.key outT δ₀ x

/-! ## The adverse record, exactly -/

theorem βX_T6 : (solve βX 6).T = 6 / 5 := by
  rw [solve_T, βX_G]
  norm_num [βX]

/-- The witnessed present before the event, written out. -/
theorem PA₁_one_lit : PA₁ 1 = ((solve βi 12, solve βA 6), rcv δ₀ (6 / 5)) := by
  have h : PA₁ 1 = (pA₁ 1, rcv δ₀ (pA₁ 1).2.T) := rfl
  rw [h, pA₁_one]
  have e : (solve βA 6).T = 6 / 5 := event_values.2.2.1
  simp only [e]

/-- The range-limited present, written out. -/
theorem X₂_lit : X₂ = ((solve βi 12, solve βX 6), rcv δ₀ (6 / 5)) := by
  have h : X₂ = (xX, rcv δ₀ xX.2.T) := rfl
  have hx : xX = (solve βi 12, solve βX 6) := rfl
  rw [h, hx]
  simp only [βX_T6]

/-- **The two adverse presents differ in the passive `lo` only.**  Same initiating junction, same receiver, same
passive reference, temperature, hot conductance, cold branch list and `hi`. -/
theorem adverse_starts_differ_only_in_lo :
    X₂.1.1 = (PA₁ 1).1.1 ∧ X₂.2 = (PA₁ 1).2 ∧ X₂.1.2.ref = (PA₁ 1).1.2.ref ∧ X₂.1.2.T = (PA₁ 1).1.2.T ∧
      X₂.1.2.b.gh = (PA₁ 1).1.2.b.gh ∧ X₂.1.2.b.cold = (PA₁ 1).1.2.b.cold ∧ X₂.1.2.b.hi = (PA₁ 1).1.2.b.hi ∧
      X₂.1.2.b.lo = 5 ∧ (PA₁ 1).1.2.b.lo = 0 := by
  rw [X₂_lit, PA₁_one_lit]
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  show (solve βX 6).T = (solve βA 6).T
  rw [βX_T6, event_values.2.2.1]

/-- The branch heat flows of the two passive junctions are equal: the inherited omission is not in play. -/
theorem adverse_flows_equal : X₂.1.2.flows = (PA₁ 1).1.2.flows := by
  obtain ⟨-, -, -, hT, -, hc, -, -, -⟩ := adverse_starts_differ_only_in_lo
  show X₂.1.2.b.cold.map (fun g => g * X₂.1.2.T) = (PA₁ 1).1.2.b.cold.map (fun g => g * (PA₁ 1).1.2.T)
  rw [hc, hT]

/-- **The compressed key forgets exactly the passive `lo` and `hi`.** -/
theorem native_key_iff_κc (x y : Junction × Junction) :
    thermal.conn.key x = thermal.conn.key y ↔ κc x = κc y ∧ x.2.b.lo = y.2.b.lo ∧ x.2.b.hi = y.2.b.hi := by
  constructor
  · intro h
    have h1 : x.1.key = y.1.key := congrArg Prod.fst h
    have h2 : x.2.key = y.2.key := congrArg Prod.snd h
    obtain ⟨⟨a, b, c, d⟩, e, f⟩ := (key_eq_iff _ _).1 h2
    refine ⟨Prod.ext h1 ?_, c, d⟩
    show (x.2.b.gh, x.2.b.G, x.2.ref, x.2.T) = (y.2.b.gh, y.2.b.G, y.2.ref, y.2.T)
    rw [a, b, e, f]
  · rintro ⟨h, c, d⟩
    have h1 : x.1.key = y.1.key := congrArg Prod.fst h
    have h2 : ckey x.2 = ckey y.2 := congrArg Prod.snd h
    have a : x.2.b.gh = y.2.b.gh := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.1) h2
    have b : x.2.b.G = y.2.b.G := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.1) h2
    have e : x.2.ref = y.2.ref := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.2.1) h2
    have f : x.2.T = y.2.T := congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.2.2) h2
    exact Prod.ext h1 ((key_eq_iff _ _).2 ⟨⟨a, b, c, d⟩, e, f⟩)

/-- **The block is specific to the operand.**  From the range-limited start an outer event of `addCold (2/5)` does
exist: the new initiator temperature is exactly `5`, inside the hidden range `[5, 100]`. -/
theorem X₂_has_other_event : ∃ Y, outerC.conn.SEv (JOp.addCold (2 / 5)) X₂ Y := by
  have hT : (solve (βi.add (2 / 5)) 12).T = 5 := by
    rw [solve_T, Bearer.add_G, βi_G]
    norm_num [Bearer.add, βi]
  have hin : thermal.conn.SEv (JOp.addCold (2 / 5)) xX
      (solve (xX.1.b.add (2 / 5)) xX.1.ref, solve xX.2.b (solve (xX.1.b.add (2 / 5)) xX.1.ref).T) := by
    refine sev_addCold (by norm_num) xX_formed ?_ ?_
    · show (5 : ℝ) ≤ (solve (βi.add (2 / 5)) 12).T
      rw [hT]
    · show (solve (βi.add (2 / 5)) 12).T ≤ (100 : ℝ)
      rw [hT]
      norm_num
  exact ⟨_, recvNest_lift_sev thermal.conn κc outC recvTotal δ₀ hin⟩

/-- **Segment fitting of the outer dynamics also fails at the compressed outer record.** -/
theorem outerC_not_segFit : ¬ SegFit outerC.conn.dyn outerC.conn.key := by
  intro hs
  have hin : thermal.conn.dyn.L.Adm 0 1 (pairSeg βi βA (fun t => 12 - 4 * t)) :=
    pairSeg_adm βi_inst βA_inst _
      (fun t h1 h2 => by
        show (0 : ℝ) ≤ 12 - 4 * t ∧ 12 - 4 * t ≤ 100
        constructor <;> linarith)
      (fun t h1 h2 => by
        show (0 : ℝ) ≤ (solve βi (12 - 4 * t)).T ∧ (solve βi (12 - 4 * t)).T ≤ 100
        rw [Ti]
        constructor <;> linarith)
  have hadm : outerC.conn.dyn.L.Adm 0 1 (fun t => ov (pairSeg βi βA (fun t => 12 - 4 * t) t)) :=
    recvNest_lift_adm thermal.conn thermal.conn.key outT recvTotal δ₀ zero_le_one hin
  have p0 : pairSeg βi βA (fun t => 12 - 4 * t) 0 = (solve βi 12, solve βA 6) := by
    show (solve βi (12 - 4 * 0), solve βA (solve βi (12 - 4 * 0)).T) = _
    have e : (12 : ℝ) - 4 * 0 = 12 := by norm_num
    rw [e, Ti]
    norm_num
  have p1 : (pairSeg βi βA (fun t => 12 - 4 * t) 1).2.ref = 4 := by
    show (solve βi (12 - 4 * 1)).T = 4
    rw [Ti]
    norm_num
  have hkey : outerC.conn.key X₂ = outerC.conn.key (ov (pairSeg βi βA (fun t => 12 - 4 * t) 0)) := by
    rw [p0]
    have h := X₂_key
    have e1 : PA₁ 1 = ov (solve βi 12, solve βA 6) := by
      show ov (pA₁ 1) = _
      rw [pA₁_one]
    rw [e1] at h
    exact h
  obtain ⟨p', hp', hstart, hag⟩ := hs zero_le_one hadm X₂ X₂_formed hkey
  have hb : (p' 1).1.2.b = (p' 0).1.2.b := hp'.1.2.1.2 1 zero_le_one (le_refl 1)
  have hb0 : (p' 0).1.2.b = βX := congrArg (fun X : (Junction × Junction) × Receiver => X.1.2.b) hstart
  have hf : (p' 1).1.2.Formed := hp'.1.2.1.1 1 zero_le_one (le_refl 1)
  have hk1 := hag 1 zero_le_one (le_refl 1)
  have hr : (p' 1).1.2.ref = (pairSeg βi βA (fun t => 12 - 4 * t) 1).2.ref :=
    congrArg (fun k : (JKey × (ℝ × ℝ × ℝ × ℝ)) × Receiver => k.1.2.2.2.1) hk1
  have h5 : (p' 1).1.2.b.lo ≤ (p' 1).1.2.ref := hf.2.1
  rw [hb, hb0, hr, p1] at h5
  have h6 : (5 : ℝ) ≤ 4 := h5
  norm_num at h6

/-! ## Non-loading, sharpened -/

/-- **Exactly one receiver per offset** over every formed thermal present. -/
theorem recv_completion_unique (x : Junction × Junction) (hx : thermal.conn.Φ x) (δ : ℝ) :
    ∃! r : Receiver, outer.conn.Φ (x, r) ∧ r.off = δ := by
  refine ⟨rcv δ x.2.T, ⟨recvNest_lift_Φ thermal.conn thermal.conn.key outT recvTotal δ hx, rfl⟩, ?_⟩
  rintro r ⟨hr, ho⟩
  obtain ⟨-, -, hf, -, href⟩ := (outer_Φ_iff (x, r)).1 hr
  have hf' : r.Formed := hf
  have href' : r.ref = x.2.T := href
  rw [hf'.eq_rcv, ho, href']

/-- **In every outer event the receiver's successor is forced**, and the inner event is the thermal pair's own. -/
theorem outer_sev_receiver {o : JOp} {X Y : (Junction × Junction) × Receiver} (h : outer.conn.SEv o X Y) :
    Y.2 = rcv X.2.off Y.1.2.T ∧ thermal.conn.SEv o X.1 Y.1 := by
  have hb : Y.2.off = X.2.off := recvNest_bearer _ _ _ _ h
  obtain ⟨-, -, hf, -, href⟩ := (outer_Φ_iff Y).1 h.post
  have hf' : Y.2.Formed := hf
  have href' : Y.2.ref = Y.1.2.T := href
  refine ⟨?_, h.1⟩
  rw [hf'.eq_rcv, hb, href']

/-- **From any formed outer present**, the inner presents reachable by outer runs are exactly those reachable by
runs of the thermal pair. -/
theorem outer_runs_from (a c : ℝ) (X : (Junction × Junction) × Receiver) (hX : outer.conn.Φ X)
    (y : Junction × Junction) :
    (∃ r, Run outer.conn.dyn a c X (y, r)) ↔ Run thermal.conn.dyn a c X.1 y :=
  ⟨fun ⟨_, h⟩ => outer.run_init h, fun h => ⟨_, outer_run_from hX h⟩⟩

/-! ## What the separations do not show -/

/-- **The receiver's change `6/5 → 4/5` can occur inside one outer segment, with no event.** -/
theorem outer_jump_inside_segment :
    outer.conn.dyn.L.Adm 0 2 (fun t => ov (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) t)) ∧
      (ov (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) 1)).2 = rcv δ₀ (6 / 5) ∧
      (ov (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) 2)).2 = rcv δ₀ (4 / 5) := by
  obtain ⟨hadm, h1, h2⟩ := ThermalScope.jump_inside_segment
  refine ⟨recvNest_lift_adm thermal.conn thermal.conn.key outT recvTotal δ₀ (by norm_num) hadm, ?_, ?_⟩
  · show rcv δ₀ (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) 1).2.T = rcv δ₀ (6 / 5)
    rw [h1, event_values.2.2.1]
  · show rcv δ₀ (pairSeg βi βA (fun t => if t ≤ 1 then 12 else 8) 2).2.T = rcv δ₀ (4 / 5)
    rw [h2, event_values.2.2.2]

/-- A run of the idle-partner thermal pair extends to a run of the idle-partner OUTER pair. -/
theorem lift_pair_run {a c : ℝ} {x y : Junction × Junction} (r : Run thermal.conn.pair a c x y) :
    Run outer.conn.pair a c (ov x) (ov y) := by
  induction r with
  | @seg a b p hab hp =>
    exact Run.seg (D := outer.conn.pair) (p := fun t => ov (p t)) hab
      (recvNest_lift_adm thermal.conn thermal.conn.key outT recvTotal δ₀ hab hp)
  | @ev a x y hE =>
    obtain ⟨hcase, hx, hy⟩ := hE
    rcases hcase with ⟨⟨o, ho⟩, h2⟩ | ⟨h, -⟩
    · have hsev : thermal.conn.SEv o x y := ⟨ho, Reform.re_of_idle hx.2.1 h2, hx, hy⟩
      have hkeep : (ov y).2 = (ov x).2 := by
        show rcv δ₀ y.2.T = rcv δ₀ x.2.T
        rw [h2]
      exact Run.ev (D := outer.conn.pair) ⟨Or.inl ⟨⟨o, hsev⟩, hkeep⟩,
        recvNest_lift_Φ thermal.conn thermal.conn.key outT recvTotal δ₀ hx,
        recvNest_lift_Φ thermal.conn thermal.conn.key outT recvTotal δ₀ hy⟩
    · exact h.elim
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Over a positive span the idle-partner outer pair DOES join the two event presents** (the inherited
`ThermalScope.idle_positive_span_route`, extended to the receiver). -/
theorem outer_idle_positive_span_route : Run outer.conn.pair 1 3 (PA₁ 1) (PA₂ 1) := by
  have h := lift_pair_run ThermalScope.idle_positive_span_route
  have e1 : PA₁ 1 = ov (solve βi 12, solve βA 6) := by
    show ov (pA₁ 1) = _
    rw [pA₁_one]
  have e2 : PA₂ 1 = ov (solve (βi.add 1) 12, solve βA 4) := by
    show ov (pA₂ 1) = _
    rw [pA₂_one]
  rw [e1, e2]
  exact h

/-- **At the instant it does not.** -/
theorem outer_no_idle_run_at_instant : ¬ Run outer.conn.pair 1 1 (PA₁ 1) (PA₂ 1) := outer_event_not_idle.2.2

/-- The output-keeping premise of `recvNest_run_iff_pair` fails in the named context. -/
theorem thermal_hsame_fails :
    ¬ ∀ o x y, thermal.conn.SEv o x y → outT (thermal.conn.key y) = outT (thermal.conn.key x) := by
  intro h
  have h' := h op (pA₁ 1) (pA₂ 1) evA
  have e1 : outT (thermal.conn.key (pA₂ 1)) = 4 / 5 := pA₂_one_T
  have e2 : outT (thermal.conn.key (pA₁ 1)) = 6 / 5 := pA₁_one_T
  rw [e1, e2] at h'
  norm_num at h'

/-! ### The eventless premise of the two-way idle recovery cannot be dropped -/

theorem rE_formed {x y : Receiver} (h : x.Formed ∧ y.Formed) : x.Formed ∧ y.Formed := h

/-- The ideal receiver with one more law: it may change its installed offset in an event of its own. -/
def recvDynE : Dyn ℝ Receiver :=
  Dyn.ofFormation Receiver.Formed (ConstOn Receiver.off) (fun x y => x.Formed ∧ y.Formed)
    (fun a x _ => constOn_unit Receiver.off a x) rE_formed

def recvE : Recv Receiver Receiver ℝ ℝ where
  D := recvDynE
  π := id
  F := rReform
  rin := Receiver.ref
  rin_ref := fun _ => rfl

/-- An idle-partner pair of two eventless junctions with no connector. -/
abbrev S0 : Conn Junction Junction JKey JKey Side :=
  idleConn passDyn passDyn Junction.key Junction.key (fun _ _ => True)

/-- The receiver nest over it, with constant output. -/
abbrev N0 : OneWay (Junction × Junction) Receiver (JKey × JKey) Receiver Side ℝ ℝ :=
  recvNest S0 (pairKey Junction.key Junction.key) (fun _ => (0 : ℝ)) recvE

theorem N0_no_event (X Y : (Junction × Junction) × Receiver) : ¬ N0.conn.dyn.E X Y := by
  rintro ⟨s, ⟨a1, a2, -, -⟩, -⟩
  cases s with
  | left => exact a1
  | right => exact a2

theorem N0_zero_span {a c : ℝ} {X Y : (Junction × Junction) × Receiver} (r : Run N0.conn.dyn a c X Y)
    (hac : a = c) : Y = X := by
  induction r with
  | @seg a b p hab hp =>
    subst hac
    rfl
  | @ev a x y hE => exact (N0_no_event _ _ hE).elim
  | @seq a b c x y z r₁ r₂ ih₁ ih₂ =>
    have hab : a = b := le_antisymm r₁.le (by rw [hac]; exact r₂.le)
    have hbc : b = c := by rw [← hab]; exact hac
    rw [ih₂ hbc, ih₁ hab]

/-- **The converse fails without the eventless premise**: determinate receiver formation and output-keeping inner
events hold, a run of `right3` exists, and there is no run of the receiver nest between the same presents. -/
theorem converse_fails_with_receiver_events :
    recvE.F.Det recvE.D.Φ ∧
      (∀ s x y, S0.SEv s x y → (fun _ : JKey × JKey => (0 : ℝ)) (pairKey Junction.key Junction.key y) =
        (fun _ : JKey × JKey => (0 : ℝ)) (pairKey Junction.key Junction.key x)) ∧
      ∃ X Y : (Junction × Junction) × Receiver,
        Run (right3 passDyn passDyn recvE.D Junction.key Junction.key recvE.π
          (mergedC (fun _ _ => True) (fun k k₃ => recvE.rin k₃ = (fun _ : JKey × JKey => (0 : ℝ)) k))) 0 0
          (assoc3 X) (assoc3 Y) ∧ ¬ Run N0.conn.dyn 0 0 X Y := by
  refine ⟨rcv_det, fun _ _ _ _ => rfl, ((solve βA 3, solve βA 3), rcv 0 0),
    ((solve βA 3, solve βA 3), rcv 1 0), ?_, ?_⟩
  · have hj : (solve βA 3).Formed :=
      solve_formed βA_inst (by show (0 : ℝ) ≤ 3; norm_num) (by show (3 : ℝ) ≤ 100; norm_num)
    refine Run.ev ⟨Or.inr ⟨⟨Or.inr ⟨⟨rcv_formed 0 0, rcv_formed 1 0⟩, rfl⟩, ⟨hj, rcv_formed 0 0, trivial⟩,
      ⟨hj, rcv_formed 1 0, trivial⟩⟩, rfl⟩, ⟨hj, ⟨hj, rcv_formed 0 0, trivial⟩, trivial, rfl⟩,
      ⟨hj, ⟨hj, rcv_formed 1 0, trivial⟩, trivial, rfl⟩⟩
  · intro r
    have h := N0_zero_span r rfl
    have h2 : (rcv 1 0).off = (rcv 0 0).off :=
      congrArg (fun X : (Junction × Junction) × Receiver => X.2.off) h
    have h3 : (1 : ℝ) = 0 := h2
    norm_num at h3

end

end ASIInterp.Dynamics.Thermal.Downstream.ReceiverScope
