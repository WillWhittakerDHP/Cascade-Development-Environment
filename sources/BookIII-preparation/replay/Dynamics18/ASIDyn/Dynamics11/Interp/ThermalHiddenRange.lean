import ASIDyn.Dynamics01.Interp.ThermalScope
import ASIDyn.Dynamics11.Interp.ThermalReceiver

/-!
# ASIDyn.Dynamics11.Interp.ThermalHiddenRange — hiding the inner passive range, in the same outer context

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 interpretation.  Concrete numbers in the declared models.

## The omission tested

The native joint key of the thermal pair already omits how each junction's cold conductance is split among branches.
That omission is INHERITED and is harmless for replay (`outer_opFitAt`, `replayO`).  The NEW omission here is one
further item: the installed allowed range `[lo, hi]` of the INNER PASSIVE junction.

* `κc` — the compressed key of the pair: the initiating junction's native key, and for the passive junction only
  `(gh, G, ref, T)` (Dynamics01's `ckey`).  `outC` reads the passive temperature from it; `outC_κc`: the receiver's
  input is still readable, and equal to the native output.
* `outerC` — the same outer pair with the compressed key.  `outerC_Φ_iff`, `outerC_sev_iff`, `outerC_L_iff`: the
  LAWS are unchanged (formation, event, segments are literally those of `outer`); only the retained record differs.
  `outerC_key`: the compressed outer record is the native one with exactly `lo` and `hi` of the passive junction
  dropped.

## The adverse record (event-only)

Two outer presents AT ONE INSTANT, no segment involved:

* `PA₁ 1` — the witnessed present just before the event (passive range `[0, 100]`), receiver at reference `6/5`;
* `X₂` — the inherited range-limited start `xX` (passive range `[5, 100]`) with the same receiver.

`hidden_range_outer`: both are formed; they have the SAME compressed outer record; the outer operation `addCold 1`
is witnessed at the first (`evO`); there is NO outer event of `addCold 1` from the second; so the outer operation
does not replay at the compressed outer key.

`failed_inner_reformation` names the failure.  At `X₂` the initiating junction's operation IS available and would
supply the passive junction the new reference `4`; the passive junction's own law has no completion of its kept
bearer at `4` (its range is `[5, 100]`).  The receiver's law is solvable at every offset and every reference.  That
does not help: an outer event needs both actual inner participations (`recvNest_sev_exists_iff`), and from a formed
outer present an outer event exists iff an inner one does (`outer_sev_exists_iff`).  The reference `4/5` the receiver
would re-form at is the temperature of a passive completion that does not exist.

`native_keys_differ`: the two presents do NOT have the same native outer key, so there is no clash with
`outer_opFitAt`.  `outerC_lift_iff_inner`: at the compressed key the outer lift is equivalent to the inner lift;
`inner_not_opFitAt_κc`: the inner lift fails at `κc`.  The witness pair is the one of Dynamics01's
`coarse_key_hidden_guard`; the key here is FINER than Dynamics01's coarse key (which drops the range of both
junctions), so the statement is slightly stronger: dropping the passive range alone already breaks the lift.

What the two presents differ in, and what the witness exercises, is stated in
`ASIDyn.Dynamics11.Interp.ReceiverScope`: they differ in the passive `lo` only (`5` against `0`), with the same
branch allocation and the same branch flows; `hi` is dropped by `κc` but is `100` on both sides and is not exercised.

## A disclosed limit: segments

`passDyn_not_segFit_ckey`: with the range dropped, SEGMENT fitting of the passive junction fails too (a reference
profile may leave the hidden range during a segment); the outer-level statement is
`ReceiverScope.outerC_not_segFit`.  The adverse record above does not use it: it compares two presents at one
instant and one event, so the failure shown is a failure of event replay.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.Downstream

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## The compressed key -/

/-- **The compressed key of the thermal pair**: the initiating junction's native key; for the passive junction the
hot conductance, total cold conductance, reference and temperature — NOT its installed range. -/
def κc : Junction × Junction → JKey × (ℝ × ℝ × ℝ × ℝ) := fun x => (x.1.key, ckey x.2)

/-- The passive temperature, read from the compressed key. -/
def outC : JKey × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun k => k.2.2.2.2

/-- **The receiver's input is still readable** from the compressed key, and is the native output. -/
theorem outC_κc (x : Junction × Junction) : outC (κc x) = outT (thermal.conn.key x) := rfl

/-- The same outer pair, retaining the compressed key of the thermal pair. -/
def outerC : OneWay (Junction × Junction) Receiver (JKey × (ℝ × ℝ × ℝ × ℝ)) Receiver JOp ℝ ℝ :=
  recvNest thermal.conn κc outC recv

/-- The compressed outer record as a function of the native one: `lo` and `hi` of the passive junction dropped. -/
def coarsen (k : (JKey × JKey) × Receiver) : (JKey × (ℝ × ℝ × ℝ × ℝ)) × Receiver :=
  ((k.1.1, (k.1.2.gh, k.1.2.G, k.1.2.ref, k.1.2.T)), k.2)

theorem outerC_key (x : (Junction × Junction) × Receiver) :
    outerC.conn.key x = coarsen (outer.conn.key x) := rfl

/-- The omission changes the record, not the laws: formation. -/
theorem outerC_Φ_iff (x : (Junction × Junction) × Receiver) : outerC.conn.Φ x ↔ outer.conn.Φ x := Iff.rfl

/-- … the typed event. -/
theorem outerC_sev_iff (o : JOp) (x y : (Junction × Junction) × Receiver) :
    outerC.conn.SEv o x y ↔ outer.conn.SEv o x y := Iff.rfl

/-- … segments. -/
theorem outerC_L_iff (a b : ℝ) (p : ℝ → (Junction × Junction) × Receiver) :
    outerC.conn.dyn.L.Adm a b p ↔ outer.conn.dyn.L.Adm a b p := Iff.rfl

/-! ## The adverse record -/

/-- The range-limited inner start of Dynamics01 (`xX`: passive range `[5, 100]`), with the receiver at offset
`δ₀`. -/
def X₂ : (Junction × Junction) × Receiver := recvTotal.over thermal.conn.key outT δ₀ xX

theorem X₂_formed : outer.conn.Φ X₂ :=
  recvNest_lift_Φ thermal.conn thermal.conn.key outT recvTotal δ₀ xX_formed

/-- **The same compressed outer record** as the witnessed present before the event. -/
theorem X₂_key : outerC.conn.key X₂ = outerC.conn.key (PA₁ 1) := by
  have h1 : pA₁ 1 = (solve βi 12, solve βA 6) := pA₁_one
  show outerC.conn.key (recvTotal.over thermal.conn.key outT δ₀ xX) =
    outerC.conn.key (recvTotal.over thermal.conn.key outT δ₀ (pA₁ 1))
  rw [h1]
  rfl

/-- The receivers of the two presents are the same present: offset `δ₀`, reference `6/5`. -/
theorem X₂_receiver : X₂.2 = rcv δ₀ (6 / 5) ∧ (PA₁ 1).2 = rcv δ₀ (6 / 5) := by
  refine ⟨?_, outer_event_values.1⟩
  have h := congrArg Prod.snd X₂_key
  exact h.trans outer_event_values.1

/-- No shared event of the thermal pair from the range-limited start (Dynamics01's `blocked_reformation`). -/
theorem X₂_inner_blocked : ¬ ∃ y, thermal.conn.SEv op X₂.1 y := blocked_reformation.2.2

/-- **The hidden range, in the outer context (event-only).**  Two formed outer presents with the same compressed
outer record; the outer operation `addCold 1` witnessed at the first; no outer event of it from the second; hence
the outer operation does not replay at the compressed outer key. -/
theorem hidden_range_outer :
    outerC.conn.Φ (PA₁ 1) ∧ outerC.conn.Φ X₂ ∧ outerC.conn.key X₂ = outerC.conn.key (PA₁ 1) ∧
      outerC.conn.SEv op (PA₁ 1) (PA₂ 1) ∧ (¬ ∃ Y, outerC.conn.SEv op X₂ Y) ∧
      ¬ OpFitAt outerC.conn.dyn outerC.conn.SEv outerC.conn.key op := by
  have hw : outerC.conn.SEv op (PA₁ 1) (PA₂ 1) := evO
  have hX₂ : outerC.conn.Φ X₂ := X₂_formed
  exact ⟨hw.pre, hX₂, X₂_key, hw, recvNest_blocked_inner thermal.conn κc outC recv X₂_inner_blocked,
    recvNest_not_opFitAt thermal.conn κc outC recv hw hX₂ X₂_key X₂_inner_blocked⟩

/-- **The failed inner re-formation, and why the receiver cannot discharge it.**
1. The initiating junction's operation is available at the range-limited start.
2. It would supply the passive junction the reference `4`.
3. The passive junction's law has NO completion of its kept bearer at `4`.
4. The receiver's law is solvable at every offset and every reference.
5. From the formed outer present `X₂` an outer event of `addCold 1` exists iff an inner shared event does.
6. There is none. -/
theorem failed_inner_reformation :
    OpRel op X₂.1.1 (solve (βi.add 1) 12) ∧ thermal.sup (solve (βi.add 1) 12) = 4 ∧
      ¬ jReform.Solv Junction.Formed X₂.1.2.b 4 ∧ (∀ δ r : ℝ, rReform.Solv Receiver.Formed δ r) ∧
      ((∃ Y, outer.conn.SEv op X₂ Y) ↔ ∃ y, thermal.conn.SEv op X₂.1 y) ∧
      ¬ ∃ Y, outer.conn.SEv op X₂ Y := by
  have hop : OpRel op X₂.1.1 (solve (βi.add 1) 12) :=
    op_intro one_pos ((thermal_Φ_iff xX).1 xX_formed).1
  have hsup : thermal.sup (solve (βi.add 1) 12) = 4 := event_values.2.1
  have hns : ¬ jReform.Solv Junction.Formed X₂.1.2.b 4 := by
    rintro ⟨y, hy, hb, hr⟩
    have hb' : y.b = βX := hb
    have hr' : y.ref = 4 := hr
    have h5 : y.b.lo ≤ y.ref := hy.2.1
    rw [hb', hr'] at h5
    have h6 : (5 : ℝ) ≤ 4 := h5
    norm_num at h6
  exact ⟨hop, hsup, hns, recv_solv, outer_sev_exists_iff X₂_formed,
    recvNest_blocked_inner thermal.conn thermal.conn.key outT recv X₂_inner_blocked⟩

/-- The two presents do NOT share the native outer key: the native key keeps the passive range. -/
theorem native_keys_differ : outer.conn.key X₂ ≠ outer.conn.key (PA₁ 1) := fun h =>
  ThermalScope.xX_fine_key_ne (congrArg Prod.fst h)

/-- **At the compressed key the outer lift IS the inner lift**: the receiver adds no obstruction and removes none. -/
theorem outerC_lift_iff_inner (o : JOp) :
    OpFitAt outerC.conn.dyn outerC.conn.SEv outerC.conn.key o ↔
      OpFitAt thermal.conn.dyn thermal.conn.SEv κc o :=
  recvNest_opFitAt_iff_total thermal.conn κc outC recvTotal δ₀
    (fun x y x' y' h h' hπ hr => recv_hread x y x' y' h h' hπ hr)

/-- So the shared event of the thermal pair does not replay at the compressed pair key either. -/
theorem inner_not_opFitAt_κc : ¬ OpFitAt thermal.conn.dyn thermal.conn.SEv κc op := fun h =>
  hidden_range_outer.2.2.2.2.2 ((outerC_lift_iff_inner op).2 h)

/-! ## A disclosed limit: segment fitting also fails at the compressed key -/

/-- **With the range dropped, the passive junction's segments do not fit either.**  A reference profile `6 → 4` is
admissible on the bearer with range `[0, 100]`; the start with range `[5, 100]` has the same compressed key and
cannot follow it.  (Not used by `hidden_range_outer`.) -/
theorem passDyn_not_segFit_ckey : ¬ SegFit passDyn ckey := by
  intro hs
  have hadm : passDyn.L.Adm 0 1 (fun t => solve βA (6 - 2 * t)) :=
    quasi_adm βA_inst (fun t => 6 - 2 * t) (fun t h1 h2 => by
      show (0 : ℝ) ≤ 6 - 2 * t ∧ 6 - 2 * t ≤ 100
      constructor <;> linarith)
  have hform : (solve βX 6).Formed :=
    solve_formed βX_inst (by show (5 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num)
  have e0 : (6 : ℝ) - 2 * 0 = 6 := by norm_num
  have hkey : ckey (solve βX 6) = ckey ((fun t : ℝ => solve βA (6 - 2 * t)) 0) := by
    show ckey (solve βX 6) = ckey (solve βA (6 - 2 * 0))
    rw [e0]
    rfl
  obtain ⟨p', hp', hstart, hag⟩ := hs zero_le_one hadm (solve βX 6) hform hkey
  have hb1 : (p' 1).b = βX :=
    (hp'.2 1 zero_le_one (le_refl 1)).trans (congrArg Junction.b hstart)
  have hr1 : (p' 1).ref = 6 - 2 * 1 :=
    congrArg (fun k : ℝ × ℝ × ℝ × ℝ => k.2.2.1) (hag 1 zero_le_one (le_refl 1))
  have h5 : (p' 1).b.lo ≤ (p' 1).ref := (hp'.1 1 zero_le_one (le_refl 1)).2.1
  rw [hb1, hr1] at h5
  have h6 : (5 : ℝ) ≤ 6 - 2 * 1 := h5
  norm_num at h6

end

end ASIInterp.Dynamics.Thermal.Downstream
