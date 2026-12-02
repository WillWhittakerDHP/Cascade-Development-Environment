import ASIDyn.Dynamics13.Math.History
import ASIMath.Context

/-!
# ASIDyn.Dynamics13.Interp.Event — easy event: a fully recorded typed event history

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 interpretation.  A declared model; nothing here describes an installed device.

## Declared model

A dial holds a natural number.  Time is counted in ticks (`ℕ`).  Between events the dial keeps its value (inherited
`ConstOn`).  Two typed operations: `setTo n` (label `set`, operand `n`) leaves the dial at `n`; `reset` leaves it at
`0`.  Cases are actual labelled histories over `[0, 2]` from the declared start `0`
(`histModelFrom dial DEv 0 2 (· = 0)`).  The model does not limit the number of operations at one instant.

## Same entry points as every case

| | |
|---|---|
| model | `M` |
| observations | `fullLog` (complete log, operation with operand), `labelLog` (complete log, operand erased, via `HistCase.logVia`), `otherLog`, `partial3`, `partial4` (partial logs, via `HistCase.logged`) |
| questions | `labelClaim` (a `set` occurred at tick 1), `operandClaim` (`setTo 3` occurred at tick 1) |

## Results

| record | question | finding | controlling declaration |
|---|---|---|---|
| `fullLog` | `labelClaim` | determined true | interface `determinedTrue_of_log` |
| `fullLog` | `operandClaim` | determined true | interface `determinedTrue_of_log` |
| `labelLog` (operand erased) | `labelClaim` | determined true | `labelClaim_of_labelLog` (bespoke, three lines) |
| `labelLog` (operand erased) | `operandClaim` | mixed | interface `Mixed.intro`, witnesses `setOnce 3`, `setOnce 4` |
| `fullLog` and `otherLog` (two complete logs, operands 3 and 4) | — | impossible | interface `impossible_of_two_logs` |
| `partial3` and `partial4` (two partial logs, operands 3 and 4) | `operandClaim` | determined true, not impossible | interface `determinedTrue_of_logged`, surviving case `setTwice` |

The two full-log findings are read from the list of timed operations of the case (`HistCase.ops`).  That list is
the operations of the typed word (`fullLog_word`, by the interface's `Hist.opsOf_word`): on every case with the
full log, the retained word at the full key realizes lawfully (inherited `OpRealizes`), is chained in time over
`[0, 2]`, and its timed operations are exactly the logged one.  `fullLog_step` then reads the actual typed step:
there are actual presents `u`, `w` with a `setTo 3` step from `u` to `w` at tick 1, and its lawful realization
gives `w = 3`.  `setOnce_word`, `setOnce_realizes` show the retained word of the witness.

The model is not vacant (`model_feasible`), so the impossible finding below is about the record.  The label log
still tells a `set` from a `reset` (`labelLog_excludes_reset`); what it loses is the operand.

`one_per_instant_pending` names the premise under which two conflicting partial entries at one tick would be
impossible (at most one operation per instant) and `one_per_instant_refuted` shows this model does not satisfy it.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics13.Event

open ASIMath ASIMath.Dynamics ASIMath.Inquiry

/-! ## Declared model -/

/-- The label of an operation. -/
inductive Label : Type
  | set
  | reset
  deriving DecidableEq

/-- A typed operation: a label with its operand. -/
inductive DOp : Type
  | setTo (n : ℕ)
  | reset
  deriving DecidableEq

/-- Erasing the operand. -/
def DOp.label : DOp → Label
  | DOp.setTo _ => Label.set
  | DOp.reset => Label.reset

/-- Typed steps: `setTo n` leaves the dial at `n`, `reset` at `0`. -/
def DEv : DOp → ℕ → ℕ → Prop
  | DOp.setTo n, _, y => y = n
  | DOp.reset, _, y => y = 0

/-- The dial: every value formed, constant between events, events are the typed steps. -/
def dial : Dyn ℕ ℕ :=
  Dyn.ofFormation (fun _ => True) (ConstOn (fun x : ℕ => x)) (fun x y => ∃ o, DEv o x y)
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

theorem dEv_event : ∀ o x y, DEv o x y → dial.E x y := fun o _ _ h => ⟨o, h⟩

/-- Holding a value is an admissible segment. -/
theorem hold (a b n : ℕ) : dial.L.Adm a b (fun _ => n) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩

/-- The model: actual labelled histories over `[0, 2]` from the declared start `0`. -/
def M : Model (HistCase dial DEv 0 2) := histModelFrom dial DEv 0 2 (fun x => x = 0)

/-! ## Witness histories -/

/-- Hold `0` on `[0, 1]`, `setTo n` at tick 1, hold `n` on `[1, 2]`. -/
def setOnce (n : ℕ) : HistCase dial DEv 0 2 :=
  ⟨0, n,
    Hist.seg (fun _ => 0) (by decide) (hold 0 1 0) rfl
      (Hist.evt (DOp.setTo n) (rfl : DEv (DOp.setTo n) 0 n)
        (Hist.seg (fun _ => n) (by decide) (hold 1 2 n) rfl (Hist.done 2 n trivial)))⟩

/-- Hold `0` on `[0, 1]`, `setTo 3` and then `setTo 4` at tick 1, hold `4` on `[1, 2]`. -/
def setTwice : HistCase dial DEv 0 2 :=
  ⟨0, 4,
    Hist.seg (fun _ => 0) (by decide) (hold 0 1 0) rfl
      (Hist.evt (DOp.setTo 3) (rfl : DEv (DOp.setTo 3) 0 3)
        (Hist.evt (DOp.setTo 4) (rfl : DEv (DOp.setTo 4) 3 4)
          (Hist.seg (fun _ => 4) (by decide) (hold 1 2 4) rfl (Hist.done 2 4 trivial))))⟩

/-- Hold `0` on `[0, 1]`, `reset` at tick 1, hold `0` on `[1, 2]`. -/
def resetOnce : HistCase dial DEv 0 2 :=
  ⟨0, 0,
    Hist.seg (fun _ => 0) (by decide) (hold 0 1 0) rfl
      (Hist.evt DOp.reset (rfl : DEv DOp.reset 0 0)
        (Hist.seg (fun _ => 0) (by decide) (hold 1 2 0) rfl (Hist.done 2 0 trivial)))⟩

theorem setOnce_adm (n : ℕ) : M.Adm (setOnce n) := rfl

theorem resetOnce_adm : M.Adm resetOnce := rfl

/-- The model has an admissible case. -/
theorem model_feasible : Feasible M Obs.none := ⟨setOnce 3, setOnce_adm 3, trivial⟩

theorem setTwice_adm : M.Adm setTwice := rfl

theorem setOnce_ops (n : ℕ) : (setOnce n).ops = [(1, DOp.setTo n)] := rfl

theorem setTwice_ops : setTwice.ops = [(1, DOp.setTo 3), (1, DOp.setTo 4)] := rfl

/-- The retained word of the witness at the full key: two profiles and one typed event with its readouts. -/
theorem setOnce_word (n : ℕ) :
    (setOnce n).hist.word id =
      [OpPiece.seg 0 1 (fun _ => 0), OpPiece.evt 1 (DOp.setTo n) 0 n, OpPiece.seg 1 2 (fun _ => n)] :=
  rfl

/-- The witness realizes its word (inherited `OpRealizes`) and is a run (inherited `opRealizes_run`). -/
theorem setOnce_realizes (n : ℕ) :
    OpRealizes dial DEv id ((setOnce n).hist.word id) 0 n ∧ Run dial 0 2 0 n :=
  ⟨(setOnce n).hist.realizes id, (setOnce n).hist.run dEv_event⟩

/-! ## Observations and questions -/

/-- The complete log with the operand. -/
def fullLog : Obs (HistCase dial DEv 0 2) := HistCase.log [(1, DOp.setTo 3)]

/-- A second complete log, with a different operand. -/
def otherLog : Obs (HistCase dial DEv 0 2) := HistCase.log [(1, DOp.setTo 4)]

/-- The log read with the operand erased. -/
def eraseOperand (e : ℕ × DOp) : ℕ × Label := (e.1, e.2.label)

/-- The complete log with the operand erased. -/
def labelLog : Obs (HistCase dial DEv 0 2) := HistCase.logVia eraseOperand [(1, Label.set)]

/-- Partial logs: one recorded entry each. -/
def partial3 : Obs (HistCase dial DEv 0 2) := HistCase.logged [(1, DOp.setTo 3)]

def partial4 : Obs (HistCase dial DEv 0 2) := HistCase.logged [(1, DOp.setTo 4)]

/-- The label claim: a `set` occurred at tick 1. -/
def labelClaim : HistCase dial DEv 0 2 → Prop := HistCase.occurs fun t o => t = 1 ∧ o.label = Label.set

/-- The operand claim: `setTo 3` occurred at tick 1. -/
def operandClaim : HistCase dial DEv 0 2 → Prop := HistCase.occurs fun t o => t = 1 ∧ o = DOp.setTo 3

/-! ## The fully recorded history -/

theorem fullLog_setOnce : fullLog (setOnce 3) := rfl

/-- **Label, full log: determined true.** -/
theorem label_full : DeterminedTrue M fullLog labelClaim :=
  determinedTrue_of_log (setOnce 3) (setOnce_adm 3) fullLog_setOnce
    ⟨(1, DOp.setTo 3), List.mem_cons_self, rfl, rfl⟩

/-- **Operand, full log: determined true.** -/
theorem operand_full : DeterminedTrue M fullLog operandClaim :=
  determinedTrue_of_log (setOnce 3) (setOnce_adm 3) fullLog_setOnce
    ⟨(1, DOp.setTo 3), List.mem_cons_self, rfl, rfl⟩

/-- **The typed word of an arbitrary case with the full log.**  Its retained word at the full key realizes
lawfully between the case's endpoints (inherited `OpRealizes`), is chained in time over `[0, 2]` (inherited
`KChain`), and its timed operations (inherited `opsOf`) are exactly the logged operation with its operand. -/
theorem fullLog_word (h : HistCase dial DEv 0 2) (hl : fullLog h) :
    OpRealizes dial DEv id (h.hist.word id) h.start h.stop ∧
      KChain 0 ((h.hist.word id).map OpPiece.forget) 2 ∧
      opsOf (h.hist.word id) = [(1, DOp.setTo 3)] :=
  ⟨h.hist.realizes id, h.hist.chain id, (Hist.opsOf_word id h.hist).trans (show h.hist.ops = _ from hl)⟩

/-- **The claim read off the actual typed step.**  On every case with the full log, a `setTo 3` step was taken
at tick 1 between actual presents `u` and `w`, and its lawful realization gives `w = 3`. -/
theorem fullLog_step (h : HistCase dial DEv 0 2) (hl : fullLog h) :
    ∃ u w, h.hist.Steps 1 (DOp.setTo 3) u w ∧ w = 3 := by
  have hm : ((1 : ℕ), DOp.setTo 3) ∈ h.hist.ops := by
    have e : h.hist.ops = [(1, DOp.setTo 3)] := hl
    rw [e]
    exact List.mem_cons_self
  obtain ⟨u, w, hs⟩ := (Hist.mem_ops_iff h.hist).1 hm
  exact ⟨u, w, hs, Hist.steps_ev h.hist hs⟩

/-! ## Operand erased -/

theorem labelLog_setOnce (n : ℕ) : labelLog (setOnce n) := rfl

/-- With the label log, some operation at tick 1 has the label `set`. -/
theorem labelClaim_of_labelLog (h : HistCase dial DEv 0 2) (hl : labelLog h) : labelClaim h := by
  have hm : ((1 : ℕ), Label.set) ∈ h.ops.map eraseOperand := by
    have e : h.ops.map eraseOperand = [(1, Label.set)] := hl
    rw [e]
    exact List.mem_cons_self
  obtain ⟨e, he, hf⟩ := List.mem_map.1 hm
  exact ⟨e, he, congrArg Prod.fst hf, congrArg Prod.snd hf⟩

/-- The label log excludes a history whose operation at tick 1 is a `reset`: erasing the operand keeps the
label. -/
theorem labelLog_excludes_reset : ¬ labelLog resetOnce := by
  intro h
  have e : [((1 : ℕ), Label.reset)] = [(1, Label.set)] := h
  exact absurd e (by decide)

/-- **Label, operand erased: still determined true.** -/
theorem label_erased : DeterminedTrue M labelLog labelClaim :=
  DeterminedTrue.intro (setOnce 3) (setOnce_adm 3) (labelLog_setOnce 3) fun h _ hl =>
    labelClaim_of_labelLog h hl

theorem operandClaim_setOnce3 : operandClaim (setOnce 3) :=
  ⟨(1, DOp.setTo 3), List.mem_cons_self, rfl, rfl⟩

theorem not_operandClaim_setOnce4 : ¬ operandClaim (setOnce 4) := by
  rintro ⟨e, he, -, h3⟩
  have he' : e ∈ [((1 : ℕ), DOp.setTo 4)] := he
  have e4 : e = (1, DOp.setTo 4) := List.mem_singleton.1 he'
  rw [e4] at h3
  exact absurd h3 (by decide)

/-- **Operand, operand erased: mixed.**  `setOnce 3` and `setOnce 4` have the same label log. -/
theorem operand_erased : Mixed M labelLog operandClaim :=
  Mixed.intro (setOnce 3) (setOnce 4) (setOnce_adm 3) (labelLog_setOnce 3) operandClaim_setOnce3
    (setOnce_adm 4) (labelLog_setOnce 4) not_operandClaim_setOnce4

/-- The full log refines the label log. -/
theorem labelLog_of_fullLog (h : HistCase dial DEv 0 2) (hl : fullLog h) : labelLog h :=
  HistCase.logVia_of_log eraseOperand hl

/-- Erasing the operand loses the determination: the label log is a record that conflates two admissible cases
on the operand claim (inherited `Cascade.Determination.Conflates`). -/
theorem erased_conflates :
    Cascade.Determination.Conflates M.family
      (fun h : HistCase dial DEv 0 2 => h.ops.map eraseOperand) operandClaim :=
  operand_erased.conflates

/-! ## Conflicting recorded operands -/

/-- **Two complete logs with different operands: impossible.**  The model has cases (`model_feasible`); it is the
record that no case satisfies. -/
theorem conflicting_full : Impossible M (fullLog.and otherLog) :=
  impossible_of_two_logs (by decide)

theorem partial3_setTwice : partial3 setTwice := by
  intro e he
  have e3 : e = (1, DOp.setTo 3) := List.mem_singleton.1 he
  rw [e3]
  exact List.mem_cons_self

theorem partial4_setTwice : partial4 setTwice := by
  intro e he
  have e4 : e = (1, DOp.setTo 4) := List.mem_singleton.1 he
  rw [e4]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **Two partial entries with different operands at one tick: not impossible.**  `setTwice` has both. -/
theorem conflicting_partial_possible : ¬ Impossible M (partial3.and partial4) :=
  fun h => h ⟨setTwice, setTwice_adm, partial3_setTwice, partial4_setTwice⟩

/-- **Two partial entries: the operand claim is determined true** (the recorded `setTo 3` occurred). -/
theorem operand_partial : DeterminedTrue M (partial3.and partial4) operandClaim :=
  DeterminedTrue.refine (fun _ hc ho => ⟨hc, ho.1⟩) setTwice setTwice_adm
    ⟨partial3_setTwice, partial4_setTwice⟩
    (determinedTrue_of_logged (M := M) setTwice setTwice_adm partial3_setTwice
      ⟨(1, DOp.setTo 3), List.mem_cons_self, rfl, rfl⟩)

/-- The premise that would make two conflicting partial entries impossible: at most one operation per instant. -/
def OnePerInstant : Prop :=
  ∀ h : HistCase dial DEv 0 2, M.Adm h → ∀ e e', e ∈ h.ops → e' ∈ h.ops → e.1 = e'.1 → e = e'

/-- **Unresolved application.**  The impossibility rule for the two partial entries is pending on
`OnePerInstant`; the step from that premise is checked. -/
def one_per_instant_pending : Pending (Impossible M (partial3.and partial4)) :=
  ⟨OnePerInstant, fun hone => Impossible.intro fun h hc ho =>
    absurd (hone h hc _ _ (ho.1 _ List.mem_cons_self) (ho.2 _ List.mem_cons_self) rfl) (by decide)⟩

/-- The pending premise is false in this model (`setTwice`), so that rule is unavailable here; and the record is
in fact not impossible (`conflicting_partial_possible`). -/
theorem one_per_instant_refuted : ¬ one_per_instant_pending.Missing :=
  fun hone => absurd (hone setTwice setTwice_adm (1, DOp.setTo 3) (1, DOp.setTo 4) List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl) (by decide)

end ASIInterp.Dynamics13.Event
