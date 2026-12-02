import ASIDyn.Dynamics11.Interp.IdealReceiver

/-!
# ASIDyn.Dynamics11.Interp.ThermalReceiver — the Dynamics01 thermal pair feeding an ideal non-loading receiver

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 interpretation.  Concrete numbers in the declared models of `ThermalJunction` and `IdealReceiver`.

## The named context

The inherited thermal pair (`thermal.conn`: an initiating junction whose temperature is the hot-side reference of a
passive junction) is the INITIATOR.  Its retained key is its native joint key.  The output map `outT` reads the
PASSIVE junction's temperature from that key.  An ideal receiver (`IdealReceiver`) takes that temperature as its
reference.  The connection is directed: the receiver's law places no condition on either junction.

* `outer` — the one-way pair "thermal pair → receiver" (`recvNest thermal.conn thermal.conn.key outT recv`).
* `flatT` — the flat three-part account of the same data; `outer_conn : outer.conn = flatT.nested`.

## Results

The laws, in the model's own terms.
* `outer_Φ_iff`, `flat_Φ_iff`: both junctions and the receiver formed, passive reference = initiator temperature,
  receiver reference = passive temperature.
* `flat_sev_iff`: the flat event of `addCold g` — the initiating junction's operation, the passive junction formed
  before and after on its kept bearer, the receiver formed before and after on its kept offset, and flat formation
  (both connectors) before and after.
* `outer_sev_flat`, `outer_L_flat`, `outer_ses_flat`: nested and flat agree on the event, on segments and on a
  labelled history (instances of `Nest`/`History`).

Solvability and non-loading.
* `outer_sev_exists_iff`: from a formed outer present an outer event of `o` exists iff the thermal pair has a shared
  event of `o`.  `outer_nonloading`: the thermal pair's timed run relation inside the outer pair is its run relation
  alone.  `outer_run_from`: from any formed outer present, every run of the thermal pair is the projection of an
  outer run from that present on the receiver's own offset.

Fitting at the native key.
* `outer_segFit`, `outer_opFitAt`; `flat_segFit`, `flat_opFitAt` (from the three parts' own `PFit`).

The witness (reusing `sesA`, `event_values`, `xB`).
* `sesO`: the inherited history extended to the receiver at offset `δ₀`: segment on `[0, 1]`, `addCold 1` at `1`,
  segment on `[1, 2]`.  `flat_sesO`: the same history in the flat account.
* `outer_event_values`: at the event the receiver's reference changes `6/5 → 4/5`, its indication
  `6/5 + δ₀ → 4/5 + δ₀`, its offset is kept.  `receiver_ref_varies`: the reference also varies during both segments.
* `outer_event_not_idle`: the event changes the output, so AT ITS INSTANT it is not an idle-partner event of the
  outer pair, no two idle-partner events make it, and no zero-span idle-partner run does.  (Not a reachability
  separation: see `ReceiverScope`.)
* `XB_formed`, `XB_key`, `XB_ne`, `replayO`, `replayO_content`: from the different actual inner start `xB` (same
  native key, other branch allocations) the same outer history replays; in every such replay the passive junction
  keeps its `(2, 2)` bearer through the event and the receiver goes `6/5 → 4/5` on the same offset.
  `replayO_initiator`: the initiating junction's event presents in every such replay.  `flat_replayO`: the same
  replay in the flat account.

Scope.  One model, one operation, one history, one offset.  The receiver is ideal by declaration.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.Downstream

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## The outer pair and the flat account -/

/-- The output of the thermal pair read by the receiver: the PASSIVE junction's temperature. -/
def outT : JKey × JKey → ℝ := fun k => k.2.T

/-- **The thermal pair as initiator for the receiver**, at the pair's native joint key. -/
def outer : OneWay (Junction × Junction) Receiver (JKey × JKey) Receiver JOp ℝ ℝ :=
  recvNest thermal.conn thermal.conn.key outT recv

/-- **The flat three-part account**: initiating junction, passive junction, receiver. -/
def flatT : Flat3 Junction Junction Receiver JKey JKey Receiver JOp := recvFlat thermal.conn outT recv

/-- The one-way outer pair is the nest of the flat account. -/
theorem outer_conn : outer.conn = flatT.nested := rfl

/-- The value supplied to the receiver is the passive junction's temperature. -/
theorem outer_sup (x : Junction × Junction) : outer.sup x = x.2.T := rfl

/-! ## The laws in the model's own terms -/

/-- **Outer formation.** -/
theorem outer_Φ_iff (x : (Junction × Junction) × Receiver) :
    outer.conn.Φ x ↔
      x.1.1.Formed ∧ x.1.2.Formed ∧ x.2.Formed ∧ x.1.2.ref = x.1.1.T ∧ x.2.ref = x.1.2.T :=
  recvNest_Φ_iff thermal.conn thermal.conn.key outT recv x

/-- **Flat formation**: three local formation laws and both connectors. -/
theorem flat_Φ_iff (x : Junction × Junction × Receiver) :
    flatT.Φ x ↔ x.1.Formed ∧ x.2.1.Formed ∧ x.2.2.Formed ∧ x.2.1.ref = x.1.T ∧ x.2.2.ref = x.2.1.T :=
  Iff.rfl

/-- **Flat segments**: three local segment laws and both connectors at every time. -/
theorem flat_L_iff (a b : ℝ) (p : ℝ → Junction × Junction × Receiver) :
    flatT.dyn.L.Adm a b p ↔
      jLaw.Adm a b (fun t => (p t).1) ∧ jLaw.Adm a b (fun t => (p t).2.1) ∧
        recvDyn.L.Adm a b (fun t => (p t).2.2) ∧
        (∀ t, a ≤ t → t ≤ b → (p t).2.1.ref = (p t).1.T) ∧
        ∀ t, a ≤ t → t ≤ b → (p t).2.2.ref = (p t).2.1.T :=
  Iff.rfl

/-- **The flat typed event of `addCold g`**: the initiating junction's operation; the passive junction formed before
and after on its kept bearer; the receiver formed before and after on its kept offset; flat formation, with both
connectors, before and after. -/
theorem flat_sev_iff (g : ℝ) (x y : Junction × Junction × Receiver) :
    flatT.SEv (JOp.addCold g) x y ↔
      OpRel (JOp.addCold g) x.1 y.1 ∧ (x.2.1.Formed ∧ y.2.1.Formed ∧ y.2.1.b = x.2.1.b) ∧
        (x.2.2.Formed ∧ y.2.2.Formed ∧ y.2.2.off = x.2.2.off) ∧ flatT.Φ x ∧ flatT.Φ y :=
  Iff.rfl

/-- Nested and flat event, at the actual presents. -/
theorem outer_sev_flat (o : JOp) (x y : (Junction × Junction) × Receiver) :
    outer.conn.SEv o x y ↔ flatT.SEv o (assoc3 x) (assoc3 y) :=
  flatT.nested_sev_iff o x y

/-- Nested and flat segments. -/
theorem outer_L_flat {a b : ℝ} (p : ℝ → (Junction × Junction) × Receiver) :
    outer.conn.dyn.L.Adm a b p ↔ flatT.dyn.L.Adm a b (fun t => assoc3 (p t)) :=
  flatT.nested_L_iff p

/-- Nested and flat formation. -/
theorem outer_Φ_flat (x : (Junction × Junction) × Receiver) : outer.conn.Φ x ↔ flatT.Φ (assoc3 x) :=
  flatT.nested_Φ_iff x

/-- One labelled history, nested and flat. -/
theorem outer_ses_flat {a b c : ℝ} {q₁ q₂ : ℝ → (JKey × JKey) × Receiver} {o : JOp}
    {x' : (Junction × Junction) × Receiver} {p₁ p₂ : ℝ → (Junction × Junction) × Receiver} :
    SESReal outer.conn.dyn outer.conn.SEv outer.conn.key a b c q₁ q₂ o x' p₁ p₂ ↔
      SESReal flatT.dyn flatT.SEv flatT.key a b c (fun t => assoc3 (q₁ t)) (fun t => assoc3 (q₂ t)) o
        (assoc3 x') (fun t => assoc3 (p₁ t)) (fun t => assoc3 (p₂ t)) :=
  flatT.nested_ses_iff

/-! ## Solvability and non-loading -/

/-- **From a formed outer present, an outer event of `o` exists iff the thermal pair has one.**  The receiver
neither blocks a shared event of the pair nor supplies a missing one. -/
theorem outer_sev_exists_iff {o : JOp} {X : (Junction × Junction) × Receiver} (hX : outer.conn.Φ X) :
    (∃ Y, outer.conn.SEv o X Y) ↔ ∃ y, thermal.conn.SEv o X.1 y :=
  recvNest_sev_exists_total thermal.conn thermal.conn.key outT recvTotal hX

/-- **Non-loading**: the thermal pair's timed run relation inside the outer pair is its run relation alone. -/
theorem outer_nonloading {a c : ℝ} (x y : Junction × Junction) :
    Run thermal.conn.dyn a c x y ↔ ∃ x₃ y₃, Run outer.conn.dyn a c (x, x₃) (y, y₃) :=
  recvNest_nonloading thermal.conn thermal.conn.key outT recvTotal 0 x y

/-- **From any actual formed outer start**, every run of the thermal pair from its inner present is the projection
of an outer run from that start, the receiver keeping its installed offset. -/
theorem outer_run_from {a c : ℝ} {X : (Junction × Junction) × Receiver} {y : Junction × Junction}
    (hX : outer.conn.Φ X) (r : Run thermal.conn.dyn a c X.1 y) :
    Run outer.conn.dyn a c X (y, rcv X.2.off y.2.T) :=
  recvNest_run_from thermal.conn thermal.conn.key outT recvTotal recv_Det hX r

/-- The receiver has no events of its own. -/
theorem recv_no_events (x y : Receiver) : ¬ recvDyn.E x y := fun h => h

/-! ## Fitting at the native key -/

/-- Outer segment fitting from the thermal pair's and the receiver's. -/
theorem outer_segFit : SegFit outer.conn.dyn outer.conn.key :=
  Conn.segFit (S := outer.conn) thermal_segFit recvDyn_segFit

/-- **The outer event of every operation replays at the native outer key**: the inherited inner replay
(`thermal_opFitAt`) through the bridge, with the receiver's existence and readout fitting. -/
theorem outer_opFitAt (o : JOp) : OpFitAt outer.conn.dyn outer.conn.SEv outer.conn.key o :=
  recvNest_opFitAt thermal.conn thermal.conn.key outT recv (thermal_opFitAt o)
    (fun x y x' h _ hx' hπ => recv_hex x y x' h hx' hπ)
    (fun x y x' y' h _ h' hπ hr => recv_hread x y x' y' h h' hπ hr)

/-- Flat segment fitting from the three parts. -/
theorem flat_segFit : SegFit flatT.dyn flatT.key :=
  flatT.segFit initDyn_segFit passDyn_segFit recvDyn_segFit

/-- **The flat event replays at the flat key, from the three parts' own replay**: the initiating junction's
operation, the passive junction's re-formation, the receiver's re-formation. -/
theorem flat_opFitAt (o : JOp) : OpFitAt flatT.dyn flatT.SEv flatT.key o :=
  flatT.opFitAt_of_parts (op_pfit o)
    (Reform.pfit (F := jReform) (Φ := Junction.Formed) (π := Junction.key) passive_hex passive_hread o)
    (recv_pfit o)

/-! ## The witness -/

/-- The installed offset of the witness receiver. -/
def δ₀ : ℝ := 1 / 4

/-- The outer segment before the event: the inherited joint segment with the receiver following the passive
junction's temperature at offset `δ₀`. -/
def PA₁ : ℝ → (Junction × Junction) × Receiver :=
  fun t => recvTotal.over thermal.conn.key outT δ₀ (pA₁ t)

/-- The outer segment after the event. -/
def PA₂ : ℝ → (Junction × Junction) × Receiver :=
  fun t => recvTotal.over thermal.conn.key outT δ₀ (pA₂ t)

theorem PA₁_apply (t : ℝ) : PA₁ t = (pA₁ t, rcv δ₀ (pA₁ t).2.T) := rfl

theorem PA₂_apply (t : ℝ) : PA₂ t = (pA₂ t, rcv δ₀ (pA₂ t).2.T) := rfl

/-- The retained outer profile before the event. -/
def QA₁ : ℝ → (JKey × JKey) × Receiver := fun t => outer.conn.key (PA₁ t)

/-- The retained outer profile after the event. -/
def QA₂ : ℝ → (JKey × JKey) × Receiver := fun t => outer.conn.key (PA₂ t)

/-- **The witnessed outer history**: segment on `[0, 1]`, `addCold 1` at `1`, segment on `[1, 2]`. -/
theorem sesO : SESReal outer.conn.dyn outer.conn.SEv outer.conn.key 0 1 2 QA₁ QA₂ op (PA₁ 0) PA₁ PA₂ :=
  recvNest_lift_ses thermal.conn thermal.conn.key outT recvTotal δ₀ sesA

/-- **The same history in the flat account.** -/
theorem flat_sesO :
    SESReal flatT.dyn flatT.SEv flatT.key 0 1 2 (fun t => assoc3 (QA₁ t)) (fun t => assoc3 (QA₂ t)) op
      (assoc3 (PA₁ 0)) (fun t => assoc3 (PA₁ t)) (fun t => assoc3 (PA₂ t)) :=
  flatT.nested_ses sesO

/-- The outer event, between the actual end of the first segment and the actual start of the second. -/
theorem evO : outer.conn.SEv op (PA₁ 1) (PA₂ 1) := sesO.ev

/-- The same event in the flat account. -/
theorem flat_evO : flatT.SEv op (assoc3 (PA₁ 1)) (assoc3 (PA₂ 1)) := (outer_sev_flat op _ _).1 evO

theorem pA₁_one_T : (pA₁ 1).2.T = 6 / 5 := by
  rw [pA₁_one]
  exact event_values.2.2.1

theorem pA₂_one_T : (pA₂ 1).2.T = 4 / 5 := by
  rw [pA₂_one]
  exact event_values.2.2.2

/-- **The receiver at the event.**  Its reference changes `6/5 → 4/5`, its indication `6/5 + δ₀ → 4/5 + δ₀`, and its
installed offset is kept. -/
theorem outer_event_values :
    (PA₁ 1).2 = rcv δ₀ (6 / 5) ∧ (PA₂ 1).2 = rcv δ₀ (4 / 5) ∧ (PA₁ 1).2.ref = 6 / 5 ∧
      (PA₂ 1).2.ref = 4 / 5 ∧ (PA₁ 1).2.ind = 6 / 5 + δ₀ ∧ (PA₂ 1).2.ind = 4 / 5 + δ₀ ∧
      (PA₂ 1).2.off = (PA₁ 1).2.off := by
  have e1 : (PA₁ 1).2 = rcv δ₀ (6 / 5) := by
    show rcv δ₀ (pA₁ 1).2.T = rcv δ₀ (6 / 5)
    rw [pA₁_one_T]
  have e2 : (PA₂ 1).2 = rcv δ₀ (4 / 5) := by
    show rcv δ₀ (pA₂ 1).2.T = rcv δ₀ (4 / 5)
    rw [pA₂_one_T]
  refine ⟨e1, e2, ?_, ?_, ?_, ?_, rfl⟩
  · rw [e1]
    rfl
  · rw [e2]
    rfl
  · rw [e1]
    rfl
  · rw [e2]
    rfl

/-- The receiver's reference also varies during both segments (it is not held between events). -/
theorem receiver_ref_varies : (PA₁ 0).2.ref ≠ (PA₁ 1).2.ref ∧ (PA₂ 1).2.ref ≠ (PA₂ 2).2.ref := by
  obtain ⟨-, n2, -, n4⟩ := profiles_nonconstant
  exact ⟨n2, n4⟩

/-- The output changes across the event. -/
theorem outer_sup_changes : outer.sup (PA₂ 1).1 ≠ outer.sup (PA₁ 1).1 := by
  show (pA₂ 1).2.T ≠ (pA₁ 1).2.T
  rw [pA₁_one_T, pA₂_one_T]
  norm_num

/-- **At its instant the outer event is not an idle-partner step.**  It is not an event of the idle-partner outer
pair, no two idle-partner events join its presents even with the receiver's re-formation admitted as a separate
event, and no zero-span idle-partner run of any length joins them.  (Over a positive span the idle-partner outer
pair does join them: `ReceiverScope.outer_idle_positive_span_route`.) -/
theorem outer_event_not_idle :
    ¬ outer.conn.pair.E (PA₁ 1) (PA₂ 1) ∧
      (¬ ∃ m, outer.interleaved.E (PA₁ 1) m ∧ outer.interleaved.E m (PA₂ 1)) ∧
      ¬ Run outer.conn.pair 1 1 (PA₁ 1) (PA₂ 1) :=
  ⟨(recvNest_changed_not_idle thermal.conn thermal.conn.key outT recv outer_sup_changes).1,
    (recvNest_changed_not_idle thermal.conn thermal.conn.key outT recv outer_sup_changes).2,
    fun r => outer_sup_changes (recvNest_no_idle_run_at_instant thermal.conn thermal.conn.key outT recv r rfl)⟩

/-! ## Replay from a different actual inner start with the same native key -/

/-- The other outer start: the inherited `xB` (initiator cold split `(1/2, 1/2)`, passive split `(2, 2)`) with the
receiver at offset `δ₀`. -/
def XB : (Junction × Junction) × Receiver := recvTotal.over thermal.conn.key outT δ₀ xB

theorem XB_formed : outer.conn.Φ XB :=
  recvNest_lift_Φ thermal.conn thermal.conn.key outT recvTotal δ₀ xB_formed

/-- The same native outer key as the witnessed start. -/
theorem XB_key : outer.conn.key XB = QA₁ 0 := by
  have hk : thermal.conn.key xB = thermal.conn.key (pA₁ 0) := xB_key
  have hT : xB.2.T = (pA₁ 0).2.T := congrArg (fun k : JKey × JKey => k.2.T) hk
  have h2 : rcv δ₀ xB.2.T = rcv δ₀ (pA₁ 0).2.T := congrArg (rcv δ₀) hT
  exact Prod.ext hk h2

/-- A different outer present: the inner presents differ. -/
theorem XB_ne : XB ≠ PA₁ 0 := fun h => xB_ne (congrArg Prod.fst h)

/-- The supplied retained outer history. -/
theorem hkO :
    OpKRun outer.conn.dyn outer.conn.SEv outer.conn.key (sesWord 0 1 2 QA₁ QA₂ op) (QA₁ 0)
      (outer.conn.key (PA₂ 2)) :=
  opRealizes_kRun _ _ _ sesO.realizes

/-- **Replay.**  The supplied outer history is realized from the other start: the same profiles, the same operation
at time `1` between the actual end of the first segment and the actual start of the second, the same retained end,
as a timed outer run over `[0, 2]`, with the receiver's offset kept across the event. -/
theorem replayO :
    ∃ p₁ p₂ : ℝ → (Junction × Junction) × Receiver,
      SESReal outer.conn.dyn outer.conn.SEv outer.conn.key 0 1 2 QA₁ QA₂ op XB p₁ p₂ ∧
        outer.conn.key (p₂ 2) = outer.conn.key (PA₂ 2) ∧ Run outer.conn.dyn 0 2 XB (p₂ 2) ∧
        (p₂ 1).2.off = (p₁ 1).2.off :=
  recvNest_ses_replay thermal.conn thermal.conn.key outT recv thermal_segFit recvDyn_segFit
    (thermal_opFitAt op) (fun x y x' h _ hx' hπ => recv_hex x y x' h hx' hπ)
    (fun x y x' y' h _ h' hπ hr => recv_hread x y x' y' h h' hπ hr) hkO XB XB_formed XB_key

/-- **What every replay from the other start contains.**  The inner event is the thermal pair's shared event of the
same operation; the passive junction keeps its `(2, 2)` bearer through it (reference `6 → 4`, temperature
`6/5 → 4/5`); the receiver re-forms on the same offset at reference `6/5` before and `4/5` after. -/
theorem replayO_content {p₁ p₂ : ℝ → (Junction × Junction) × Receiver}
    (h : SESReal outer.conn.dyn outer.conn.SEv outer.conn.key 0 1 2 QA₁ QA₂ op XB p₁ p₂) :
    thermal.conn.SEv op (p₁ 1).1 (p₂ 1).1 ∧ (p₁ 1).1.2 = ⟨βB, 6, 6 / 5⟩ ∧ (p₂ 1).1.2 = ⟨βB, 4, 4 / 5⟩ ∧
      (p₁ 1).2 = rcv δ₀ (6 / 5) ∧ (p₂ 1).2 = rcv δ₀ (4 / 5) := by
  have hin : SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB
      (fun t => (p₁ t).1) (fun t => (p₂ t).1) :=
    recvNest_ses_inner thermal.conn thermal.conn.key outT recv h
  obtain ⟨hb1, hb2⟩ := replay_B_event hin
  have r1 : (outer.conn.key (p₁ 1)).2 = (QA₁ 1).2 := congrArg Prod.snd h.readouts.1
  have r2 : (outer.conn.key (p₂ 1)).2 = (QA₂ 1).2 := congrArg Prod.snd h.readouts.2
  have k1 : (p₁ 1).2 = (PA₁ 1).2 := r1
  have k2 : (p₂ 1).2 = (PA₂ 1).2 := r2
  exact ⟨h.ev.1, hb1, hb2, k1.trans outer_event_values.1, k2.trans outer_event_values.2.1⟩

/-- **The initiating junction in every replay from the other start**: the same operation acts on the start's own
bearer `(1/2, 1/2)` at the kept reference `12`, temperature `6 → 4` (the inherited `replay_B_initiator` through
`recvNest_ses_inner`; adopted from the separated review, finding F8). -/
theorem replayO_initiator {p₁ p₂ : ℝ → (Junction × Junction) × Receiver}
    (h : SESReal outer.conn.dyn outer.conn.SEv outer.conn.key 0 1 2 QA₁ QA₂ op XB p₁ p₂) :
    (p₁ 1).1.1 = ⟨βi₂, 12, 6⟩ ∧ (p₂ 1).1.1 = ⟨βi₂.add 1, 12, 4⟩ := by
  have hin : SESReal thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 1 2 qA₁ qA₂ op xB
      (fun t => (p₁ t).1) (fun t => (p₂ t).1) :=
    recvNest_ses_inner thermal.conn thermal.conn.key outT recv h
  have h3 := replay_B_initiator hin
  exact ⟨h3.1, h3.2.1⟩

/-- **The same replay in the flat account.** -/
theorem flat_replayO :
    ∃ p₁ p₂ : ℝ → Junction × Junction × Receiver,
      SESReal flatT.dyn flatT.SEv flatT.key 0 1 2 (fun t => assoc3 (QA₁ t)) (fun t => assoc3 (QA₂ t)) op
        (assoc3 XB) p₁ p₂ ∧ flatT.key (p₂ 2) = flatT.key (assoc3 (PA₂ 2)) :=
  flatT.ses_replay flat_segFit (flat_opFitAt op) flat_sesO ((outer_Φ_flat XB).1 XB_formed)
    (congrArg assoc3 XB_key)

end

end ASIInterp.Dynamics.Thermal.Downstream
