import ASIDyn.Dynamics01.Interp.ThermalWitness
import ASIDyn.Dynamics07.Math.Exact

/-!
# ASIDyn.Dynamics07.Interp.ThermalRecord — the bridge on the thermal junction pair, and a hidden range

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 interpretation.  The declared model and numbers of `Dynamics01.Interp.ThermalJunction` and
`ThermalWitness`, unchanged; nothing there is re-proved.

## Positive: the full joint key

* `thermal_hasAnswerKey`, `thermal_determines`: with the full joint key (summary, installed range, reference and
  temperature of both junctions) the bridge of `Record` applies to every class and all bounds, from the inherited
  `thermal_segFit` and `thermal_opFitAt`.
* `sesA_attained`: the inherited labelled witness `sesA` (segment on `[0, 1]`, `addCold 1` at `1`, segment on
  `[1, 2]`, both profiles nonconstant) is a member of the question at its own start.
* `sesA_attained_at_xB`, `sesA_run_at_xB`: by the determination it is a member at the other formed start `xB` (cold
  splits `(1/2, 1/2)` and `(2, 2)`, same key), realized there as a timed joint run over `[0, 2]`.  The hidden
  splits differ and the answer does not.

## Adverse: the coarse key that drops the installed range

The pair is the inherited one of `coarse_key_hidden_guard`: the witnessed present `pA₁ 1` and `xX`, whose passive
junction allows references in `[5, 100]` only.  The question is event-only (no segment occurs), so segment
fitting plays no part in the verdict.

* `feasible_conflated`: `Cascade.Determination.Conflates` for feasibility of `addCold 1` at the coarse key.
  `feasible_not_determined`: `¬ Determines`, by Cascade's `not_determines_of_conflates`.
* `succKeys_not_determined`, `event_question_conflated`, `event_question_not_determined`: the same verdict for
  the coarse successor keys and for the one-event question of file `Record` at stamp `1`, read at the coarse key.
* `not_opFitAt_coarse`: the inherited failure of replay (last conjunct of `coarse_key_hidden_guard`), recovered
  from the verdict.  `allWords_not_determined_at_event`: the question for the class of all words is already
  undetermined at the single bounds `(1, 1)`; `allWords_not_determined_coarse` is the "for all bounds" corollary.

## The comparison: one family, one question, two records

In `attain D Ev π a c W` the key `π` is both the record and part of the question (profiles and readouts are
`π`-values), so `thermal_determines` (full-key readouts) and the coarse-key `attain` verdicts above are NOT one
question under two records.  The same-question comparisons are these two:

* feasibility of `addCold 1`: `feasible_determined_full` against `feasible_not_determined`;
* the coarse successor keys of `addCold 1`: `coarse_succ_determined_by_full` against `succKeys_not_determined`
  (`succ_contrast`), by `succKeys_coarse_determines`.

`full_key_separates`, `range_retained`: the two presents of the conflated pair have different full keys; the
retained lower range end is `0` at the witnessed present and `5` at the range-limited one.

Scope.  One model, one operation, one pair.  The hidden condition is the installed range of the passive junction,
as declared in `ThermalJunction`; no further physical claim is made.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.Record

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## Positive: the full joint key -/

/-- Every class fits: every operation replays at the full joint key. -/
theorem thermal_classFit (W : List (OpPiece ℝ (JKey × JKey) JOp) → Prop) :
    ClassFit thermal.conn.dyn thermal.conn.SEv thermal.conn.key W :=
  fun ms _ => wordFit_of_opFit thermal_opFitAt ms

/-- **Answer key** at the full joint key, for every class and all bounds. -/
theorem thermal_hasAnswerKey (a c : ℝ) (W : List (OpPiece ℝ (JKey × JKey) JOp) → Prop) :
    Cascade.AnswerKey.HasAnswerKey (formedStarts thermal.conn.dyn) thermal.conn.key
      (attain thermal.conn.dyn thermal.conn.SEv thermal.conn.key a c W) :=
  attain_hasAnswerKey_formed thermal.conn.labels thermal_segFit (thermal_classFit W) a c

/-- **Determination** at the full joint key, for every class and all bounds. -/
theorem thermal_determines (a c : ℝ) (W : List (OpPiece ℝ (JKey × JKey) JOp) → Prop) :
    Cascade.Determination.Determines (formedStarts thermal.conn.dyn) thermal.conn.key
      (attain thermal.conn.dyn thermal.conn.SEv thermal.conn.key a c W) :=
  attain_determines_formed thermal.conn.labels thermal_segFit (thermal_classFit W) a c

/-- The inherited segment–event–segment word. -/
def wA : List (OpPiece ℝ (JKey × JKey) JOp) := sesWord 0 1 2 qA₁ qA₂ op

/-- The start of the witnessed history is formed. -/
theorem pA₁_zero_formed : thermal.conn.dyn.Φ (pA₁ 0) :=
  thermal.conn.dyn.formed pA₁_adm 0 (le_refl 0) zero_le_one

/-- **The inherited labelled witness is a member of the question** at its own start. -/
theorem sesA_attained :
    (wA, thermal.conn.key (pA₂ 2)) ∈
      attain thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 2 (fun w => w = wA) (pA₁ 0) :=
  mem_attain.2 ⟨rfl, sesWord_chain 0 1 2 qA₁ qA₂ op, pA₂ 2, sesA.realizes, rfl⟩

/-- **By the determination it is a member at the other start `xB`.** -/
theorem sesA_attained_at_xB :
    (wA, thermal.conn.key (pA₂ 2)) ∈
      attain thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 2 (fun w => w = wA) xB := by
  have e := (determines_formed_iff thermal.conn.dyn thermal.conn.key _).1
    (thermal_determines 0 2 (fun w => w = wA)) (pA₁ 0) xB pA₁_zero_formed xB_formed xB_key.symm
  rw [← e]
  exact sesA_attained

/-- **Realized from `xB` as a timed joint run over `[0, 2]`**, the labelled realization kept. -/
theorem sesA_run_at_xB :
    ∃ y : Junction × Junction, OpRealizes thermal.conn.dyn thermal.conn.SEv thermal.conn.key wA xB y ∧
      thermal.conn.key y = thermal.conn.key (pA₂ 2) ∧ Run thermal.conn.dyn 0 2 xB y :=
  attain_run thermal.conn.labels sesA_attained_at_xB

/-- The two starts are different presents with different branch flows (inherited). -/
theorem hidden_difference : xB ≠ pA₁ 0 ∧ xB.2.flows ≠ (pA₁ 0).2.flows := by
  refine ⟨xB_ne, ?_⟩
  rw [start_flows_differ.1, start_flows_differ.2]
  intro h
  have h1 : (6 / 5 : ℝ) = 3 / 5 := (List.cons.inj h).1
  norm_num at h1

/-! ## Adverse: the coarse key, an event-only question -/

/-- The operation is feasible at the witnessed present and not at the range-limited one. -/
theorem feasible_at_witness : opFeasible thermal.conn.SEv op (pA₁ 1) := ⟨pA₂ 1, evA⟩

theorem not_feasible_at_xX : ¬ opFeasible thermal.conn.SEv op xX := blocked_reformation.2.2

/-- The two presents have the same coarse joint key (inherited). -/
theorem coarse_key_eq : pairKey ckey ckey (pA₁ 1) = pairKey ckey ckey xX :=
  coarse_key_hidden_guard.2.2.1.symm

/-- **The coarse key conflates the two formed presents on feasibility of the operation.** -/
theorem feasible_conflated :
    Cascade.Determination.Conflates (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (opFeasible thermal.conn.SEv op) := by
  refine ⟨⟨pA₁ 1, evA.pre⟩, ⟨xX, xX_formed⟩, ?_, coarse_key_eq⟩
  intro h
  have h' : opFeasible thermal.conn.SEv op (pA₁ 1) = opFeasible thermal.conn.SEv op xX := h
  have hf := feasible_at_witness
  rw [h'] at hf
  exact not_feasible_at_xX hf

/-- **The coarse key does not determine feasibility of the operation**, by Cascade. -/
theorem feasible_not_determined :
    ¬ Cascade.Determination.Determines (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (opFeasible thermal.conn.SEv op) :=
  Cascade.Determination.not_determines_of_conflates feasible_conflated

/-- Nor the successor keys: feasibility would follow. -/
theorem succKeys_not_determined :
    ¬ Cascade.Determination.Determines (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (succKeys thermal.conn.SEv (pairKey ckey ckey) op) :=
  fun h => feasible_not_determined (opFeasible_determines_of_succKeys _ h)

/-- The inherited failure of replay at the coarse key, recovered from the verdict. -/
theorem not_opFitAt_coarse : ¬ OpFitAt thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) op :=
  fun h => feasible_not_determined (opFeasible_determines _ h (fun j => j.2))

/-- The one-event word of the witnessed event at the coarse key. -/
def wE : List (OpPiece ℝ ((ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)) JOp) :=
  [OpPiece.evt 1 op (pairKey ckey ckey (pA₁ 1)) (pairKey ckey ckey (pA₂ 1))]

theorem wE_attained :
    (wE, pairKey ckey ckey (pA₂ 1)) ∈
      attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) (pA₁ 1) :=
  evt_mem_attain_iff.2 ⟨⟨_, _, rfl⟩, ⟨rfl, rfl⟩, pA₂ 1, evA, rfl, rfl, evA.post, rfl⟩

theorem wE_not_attained_at_xX :
    (wE, pairKey ckey ckey (pA₂ 1)) ∉
      attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) xX := by
  intro h
  obtain ⟨-, -, z, hE, -⟩ := evt_mem_attain_iff.1 h
  exact not_feasible_at_xX ⟨z, hE⟩

/-- **The coarse key conflates the two presents on the one-event question** of `Record` at stamp `1`. -/
theorem event_question_conflated :
    Cascade.Determination.Conflates (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op)) := by
  refine ⟨⟨pA₁ 1, evA.pre⟩, ⟨xX, xX_formed⟩, ?_, coarse_key_eq⟩
  intro h
  have h' : attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) (pA₁ 1) =
      attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op) xX := h
  have hm := wE_attained
  rw [h'] at hm
  exact wE_not_attained_at_xX hm

theorem event_question_not_determined :
    ¬ Cascade.Determination.Determines (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (evtClass 1 op)) :=
  Cascade.Determination.not_determines_of_conflates event_question_conflated

/-- **The question for the class of all words is undetermined at the single bounds `(1, 1)`** at the coarse key:
the one-event question is a sub-class of it.  (Pointwise form from the separated review of v1, `REVIEW_DYN07_A` in the
Dynamics07 return, probe `P04`.) -/
theorem allWords_not_determined_at_event :
    ¬ Cascade.Determination.Determines (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) 1 1 (fun _ => True)) :=
  fun h => event_question_not_determined (attain_determines_subclass _ (fun _ _ => trivial) 1 1 h)

/-- Hence not for all bounds. -/
theorem allWords_not_determined_coarse :
    ¬ ∀ a c : ℝ, Cascade.Determination.Determines (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
      (attain thermal.conn.dyn thermal.conn.SEv (pairKey ckey ckey) a c (fun _ => True)) :=
  fun h => allWords_not_determined_at_event (h 1 1)

/-! ## The comparison: one family, one question, two records -/

/-- The coarse joint key is a function of the full joint key: it drops the two installed ranges. -/
def dropRange (k : JKey × JKey) : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
  ((k.1.gh, k.1.G, k.1.ref, k.1.T), (k.2.gh, k.2.G, k.2.ref, k.2.T))

theorem coarse_factors :
    (pairKey ckey ckey : Junction × Junction → _) = fun x => dropRange (thermal.conn.key x) := rfl

/-- **The coarse successor keys of the operation are determined by the full key.**  (Adopted from the separated
review, probe `P07`.) -/
theorem coarse_succ_determined_by_full :
    Cascade.Determination.Determines (formedStarts thermal.conn.dyn) thermal.conn.key
      (succKeys thermal.conn.SEv (pairKey ckey ckey) op) := by
  rw [coarse_factors]
  exact succKeys_coarse_determines dropRange (thermal_opFitAt op)

/-- **One family, one question, two records**: the coarse successor keys of `addCold 1` are determined by the full
key and not by the coarse key. -/
theorem succ_contrast :
    Cascade.Determination.Determines (formedStarts thermal.conn.dyn) thermal.conn.key
        (succKeys thermal.conn.SEv (pairKey ckey ckey) op) ∧
      ¬ Cascade.Determination.Determines (formedStarts thermal.conn.dyn) (pairKey ckey ckey)
        (succKeys thermal.conn.SEv (pairKey ckey ckey) op) :=
  ⟨coarse_succ_determined_by_full, succKeys_not_determined⟩


/-- At the full joint key feasibility of the operation is determined: the same question as `feasible_not_determined`,
another record. -/
theorem feasible_determined_full :
    Cascade.Determination.Determines (formedStarts thermal.conn.dyn) thermal.conn.key
      (opFeasible thermal.conn.SEv op) :=
  opFeasible_determines _ (thermal_opFitAt op) (fun j => j.2)

/-- So the two presents of the conflated pair have different full keys. -/
theorem full_key_separates : thermal.conn.key (pA₁ 1) ≠ thermal.conn.key xX := by
  intro h
  have e := (determines_formed_iff thermal.conn.dyn thermal.conn.key _).1 feasible_determined_full
    (pA₁ 1) xX evA.pre xX_formed h
  have hf := feasible_at_witness
  rw [e] at hf
  exact not_feasible_at_xX hf

/-- **What the full key retains and the coarse key drops**: the passive junction's lower range end, `0` at the
witnessed present and `5` at the range-limited one. -/
theorem range_retained : (thermal.conn.key (pA₁ 1)).2.lo = 0 ∧ (thermal.conn.key xX).2.lo = 5 := ⟨rfl, rfl⟩

end

end ASIInterp.Dynamics.Thermal.Record
