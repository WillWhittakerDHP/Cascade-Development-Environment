import ASIDyn.Dynamics07.Math.Exact
import ASIDyn.Dynamics12.Interp.FurnaceRecord

/-!
# ASIDyn.Dynamics12.Interp.FurnaceAttainable — the Dynamics07 bridge on the furnace model

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 interpretation.  The Dynamics07 bridge (`RecordBridge.attain`, `answer`, `attain_eq_answer`,
`attain_determines_formed`, `attain_transfer`, `opFitAt_iff_succKeys_determines_of_events`) applied to the
furnace model.  Nothing in Dynamics07 is re-proved.

## Two questions, kept apart

| | Cases | Record | Question |
|---|---|---|---|
| Dynamics07 | formed starts | a key of the start present | the SET of attainable (word, end) pairs |
| This commission | presentations of actual histories | the inspection record of the history | did THIS history fire |

## 1. A Dynamics07 verdict with content: the key that forgets the blower

`noBlower x = (call, controller, burner, air)`.  Two different formed starts share it (`noBlower_coarser`).

* `opFit_noBlower`: every operation other than the two blower operations replays at this key.
  `not_opFit_noBlower_blowerOn`: `blowerOn` does not, so the boundary is exact.
* `noBlower_determines`, `noBlower_hasAnswerKey`: by the Dynamics07 theorem, on the full family of formed
  starts the blower-forgetting key determines the attainable blower-free words over `[0, 15]`, with an answer
  key.  Premises: event inclusion, `fur_segFit`, `classFit_blowerFree`.
* `fail_attained_noBlower`, `fire_attained_noBlower`: the two commissioned histories, retained at this key,
  are members at `s0`.  `both_transfer`: by `attain_transfer` they are realized, as timed runs, from the OTHER
  start with that key (`s0'`, blower off).
* **`determined_set_has_both_answers`**: the determined set at `s0` has a member that fired and a member that
  did not, with equal inspection records.  The firing is read on the retained word (`FiredK`), which is the
  history's own answer (`firedK_retain`).  Determining the set of possibilities says nothing about which member
  was realized.

`noBlower_sets_equal`, `noBlower_sets_differ`, `both_answers_at_other_start`: the determined sets at `s0` and
`s0'` are equal; the set at `sL` is a different one, so the question is not constant; and the both-answers
statement holds at `s0'`, a start from which neither commissioned history was realized.

This is also what the blower contributes on the attainable side, for words with no blower operation: nothing.
The blower-free possibilities are the same with the blower on or off.  For the class of ALL words the key does
not determine the attainable set over `[0, 15]` (`noBlower_not_determined_allWords`): which blower operation
can come first depends on the blower.

## 2. The identity key: the map between the two questions

At the identity key the Dynamics07 premises hold for every dynamics and the determination has no content
(`ActualHistory`).  It is used here only as the carrier of the map.

* `fail_attained`, `fire_attained`: both commissioned histories are attainable from the ONE start `s0`, with the
  same end `sL`.  These are the attaining witnesses behind the mixed-history result.  `both_in_answer`: they
  are in Dynamics07's `answer` at `s0` (`attainable_eq_answer`).
* `ever_not_function_of_start`: no function of the start present gives "did the realized history fire".
* `attained_lawful`, `attained_offStart`, `lawful_attained`: `Prod.fst` maps the attainable set at the identity
  key onto the lawful histories.  `attained_ever_iff_log`: the ignition model theorem on that set.

## 3. A start key that reads the two observed subjects

`inspKey x = (x.call, x.hot)` is a key on a START PRESENT.  It is not the inspection record, which is a record
of a HISTORY.  Three facts relate them.

* `not_opFitAt_inspKey`, `inspKey_segFit`: `ignite` does not replay at `inspKey` (`s1` and `s0` have one key;
  only `s1` can ignite); segments do fit.  `inspKey_succ_not_determined`, `inspKey_feasible_conflated`,
  `inspKey_not_determined_0_15`: so the key does not determine the successor keys of `ignite`, conflates its
  feasibility, and does not determine the attainable set at the commissioned bounds.  Fitting at the identity
  key or at `noBlower` gives nothing here.
* `inspRec_factors`: the inspection record of a history IS a function of its word retained at `inspKey`
  (`inspRecK`).  This is the explicit projection from attainable labelled words to the inspection record:
  retain at `inspKey`, then read the call on the whole interval and the air at minute 15.
* `retained_separates`: the retained word is much finer than the record.  It keeps the typed operations and
  every interior air reading, so it tells the pair apart although their inspection records are equal.  The
  projection forgets exactly that.

So the non-fitting of `inspKey` is a fact about starts.  It does not by itself say anything about `inspRec`;
what the record settles about a history is in `FurnaceRecord`.

Scope.  One declared model.

(Adopted from the separated review `REVIEW_DYN12_A`, probe `P07`: the `noBlower` instance and its boundary,
`inspKey_not_determined_0_15`, `inspRec_factors`.  From its delta check, probe `Q04`: `noBlower_sets_equal`,
`noBlower_sets_differ`, `noBlower_not_determined_allWords`, `both_answers_at_other_start`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings
  ASIMath.Dynamics.ActualHistory
open Cascade.Determination (Determines Conflates not_determines_of_conflates)

noncomputable section

/-! ## 1. The key that forgets the blower -/

/-- The retained values at the blower-forgetting key: call, controller, burner, air. -/
abbrev NB : Type := Bool × Ctrl × Bool × Bool

/-- **The key that forgets the blower.** -/
def noBlower (x : Pres) : NB := (x.call, x.ctrl, x.burner, x.hot)

/-- Words at the blower-forgetting key. -/
abbrev WordNB : Type := List (OpPiece ℝ NB Op)

theorem noBlower_eq {x x' : Pres} (h : noBlower x' = noBlower x) :
    x'.call = x.call ∧ x'.ctrl = x.ctrl ∧ x'.burner = x.burner ∧ x'.hot = x.hot :=
  ⟨congrArg (fun r : NB => r.1) h, congrArg (fun r : NB => r.2.1) h, congrArg (fun r : NB => r.2.2.1) h,
    congrArg (fun r : NB => r.2.2.2) h⟩

/-- `s0` with the blower off. -/
def s0' : Pres := ⟨true, Ctrl.idle, false, false, false⟩

theorem s0'_formed : Formed s0' := by decide

/-- **The key really is coarser**: two different formed starts with one key. -/
theorem noBlower_coarser : Formed s0 ∧ Formed s0' ∧ s0 ≠ s0' ∧ noBlower s0' = noBlower s0 :=
  ⟨s0_formed, s0'_formed, by decide, rfl⟩

/-- The guard of a non-blower operation reads only what the key keeps. -/
theorem pre_noBlower {o : Op} {x x' : Pres} (h1 : o ≠ Op.blowerOn) (h2 : o ≠ Op.blowerOff)
    (hπ : noBlower x' = noBlower x) (hp : Pre o x) : Pre o x' := by
  obtain ⟨ec, et, eb, eh⟩ := noBlower_eq hπ
  cases o
  case blowerOn => exact absurd rfl h1
  case blowerOff => exact absurd rfl h2
  case callOn => exact ec.trans hp
  case callOff => exact ec.trans hp
  case attempt => exact ⟨ec.trans hp.1, et.trans hp.2⟩
  case ignite => exact et.trans hp
  case failAttempt => exact et.trans hp
  case shutdown => exact et.trans hp
  case reach => exact ⟨eb.trans hp.1, eh.trans hp.2⟩
  case fall => exact ⟨eb.trans hp.1, eh.trans hp.2⟩

/-- The effect of a non-blower operation, read at the key, depends only on the key. -/
theorem post_noBlower {o : Op} {x x' : Pres} (h1 : o ≠ Op.blowerOn) (h2 : o ≠ Op.blowerOff)
    (hπ : noBlower x' = noBlower x) : noBlower (post o x') = noBlower (post o x) := by
  obtain ⟨ec, et, eb, eh⟩ := noBlower_eq hπ
  cases o
  case blowerOn => exact absurd rfl h1
  case blowerOff => exact absurd rfl h2
  all_goals (show noBlower _ = noBlower _; unfold noBlower post; simp only [ec, et, eb, eh])

/-- **Every operation other than the two blower operations replays at the blower-forgetting key.** -/
theorem opFit_noBlower {o : Op} (h1 : o ≠ Op.blowerOn) (h2 : o ≠ Op.blowerOff) :
    OpFitAt fur Ev noBlower o := by
  intro x y x' hE hx' hπ
  obtain ⟨-, hp, e⟩ := hE
  rw [e]
  exact ⟨post o x', ⟨hx', pre_noBlower h1 h2 hπ hp, rfl⟩, post_noBlower h1 h2 hπ⟩

/-- **The boundary is exact**: `blowerOn` does not replay there. -/
theorem not_opFit_noBlower_blowerOn : ¬ OpFitAt fur Ev noBlower Op.blowerOn := by
  intro h
  have hE : Ev Op.blowerOn s0' s0 := ⟨s0'_formed, rfl, rfl⟩
  obtain ⟨y', ⟨-, hp, -⟩, -⟩ := h s0' s0 s0 hE s0_formed rfl
  exact absurd (show s0.blower = false from hp) (by decide)

/-- Words with no blower operation. -/
def BlowerFree : WordNB → Prop :=
  fun ms => ∀ (a : ℝ) (o : Op), (a, o) ∈ opsOf ms → o ≠ Op.blowerOn ∧ o ≠ Op.blowerOff

theorem classFit_blowerFree : ClassFit fur Ev noBlower BlowerFree :=
  fun _ hms => wordFit_of_opsOf (fun a o hm => opFit_noBlower (hms a o hm).1 (hms a o hm).2)

/-- **A Dynamics07 verdict with content.**  On the full family of formed starts, the present without its
blower reading determines the attainable blower-free words over `[0, 15]`. -/
theorem noBlower_determines :
    Determines (formedStarts fur) noBlower (attain fur Ev noBlower 0 15 BlowerFree) :=
  attain_determines_formed hEv (fur_segFit noBlower) classFit_blowerFree 0 15

/-- The same with Dynamics07's explicit answer key. -/
theorem noBlower_hasAnswerKey :
    Cascade.AnswerKey.HasAnswerKey (formedStarts fur) noBlower (attain fur Ev noBlower 0 15 BlowerFree) :=
  attain_hasAnswerKey_formed hEv (fur_segFit noBlower) classFit_blowerFree 0 15

/-- The retained commissioned words have no blower operation. -/
theorem fail_blowerFree : BlowerFree (retain noBlower wFail) := by
  intro a o hm
  rw [opsOf_retain, fail_ops] at hm
  rcases List.mem_cons.1 hm with e | hm
  · have ho : o = Op.attempt := congrArg Prod.snd e
    rw [ho]
    exact ⟨by decide, by decide⟩
  rcases List.mem_cons.1 hm with e | hm
  · have ho : o = Op.failAttempt := congrArg Prod.snd e
    rw [ho]
    exact ⟨by decide, by decide⟩
  · cases hm

theorem fire_blowerFree : BlowerFree (retain noBlower wFire) := by
  intro a o hm
  rw [opsOf_retain, fire_ops] at hm
  rcases List.mem_cons.1 hm with e | hm
  · have ho : o = Op.attempt := congrArg Prod.snd e
    rw [ho]
    exact ⟨by decide, by decide⟩
  rcases List.mem_cons.1 hm with e | hm
  · have ho : o = Op.ignite := congrArg Prod.snd e
    rw [ho]
    exact ⟨by decide, by decide⟩
  rcases List.mem_cons.1 hm with e | hm
  · have ho : o = Op.shutdown := congrArg Prod.snd e
    rw [ho]
    exact ⟨by decide, by decide⟩
  · cases hm

/-- **The failed-attempt history, retained at the key, is attainable from `s0`.** -/
theorem fail_attained_noBlower :
    (retain noBlower wFail, noBlower sL) ∈ attain fur Ev noBlower 0 15 BlowerFree s0 :=
  mem_attain.2 ⟨fail_blowerFree, (retain_chain noBlower wFail 0 15).2 fail_chain, sL,
    realizes_retain noBlower wFail s0 sL fail_real, rfl⟩

/-- **The fired-then-shut-down history, retained at the key, is attainable from the same `s0`.** -/
theorem fire_attained_noBlower :
    (retain noBlower wFire, noBlower sL) ∈ attain fur Ev noBlower 0 15 BlowerFree s0 :=
  mem_attain.2 ⟨fire_blowerFree, (retain_chain noBlower wFire 0 15).2 fire_chain, sL,
    realizes_retain noBlower wFire s0 sL fire_real, rfl⟩

/-- **Transfer within the key class** (Dynamics07 `attain_transfer`, from the fitting premises).  Both retained
histories are realized, as timed runs over `[0, 15]`, from the other start with the same key (blower off).  The
realizing presents are those of `s0'`. -/
theorem both_transfer :
    (∃ y : Pres, OpRealizes fur Ev noBlower (retain noBlower wFail) s0' y ∧ noBlower y = noBlower sL ∧
        Run fur 0 15 s0' y) ∧
      (∃ y : Pres, OpRealizes fur Ev noBlower (retain noBlower wFire) s0' y ∧ noBlower y = noBlower sL ∧
        Run fur 0 15 s0' y) :=
  ⟨attain_transfer hEv (fur_segFit noBlower) classFit_blowerFree s0'_formed noBlower_coarser.2.2.2
      fail_attained_noBlower,
    attain_transfer hEv (fur_segFit noBlower) classFit_blowerFree s0'_formed noBlower_coarser.2.2.2
      fire_attained_noBlower⟩

/-- "Some reading has the burner firing", read on a word at the blower-forgetting key. -/
def FiredK (v : WordNB) : Prop := Sometime (fun k : NB => k.2.2.1 = true) v

/-- The firing read on the retained word is the history's own answer. -/
theorem firedK_retain (w : Word) : FiredK (retain noBlower w) ↔ EverFired w := by
  constructor
  · intro h
    obtain ⟨t, k', hr, hk⟩ := h
    obtain ⟨k, hk0, e⟩ := (reads_retain noBlower w t k').1 hr
    rw [← e] at hk
    exact ⟨t, k, hk0, hk⟩
  · intro h
    obtain ⟨t, k, hr, hk⟩ := h
    exact ⟨t, noBlower k, (reads_retain noBlower w t (noBlower k)).2 ⟨k, hr, rfl⟩, hk⟩

/-- The inspection record read on a word at the blower-forgetting key. -/
def inspRecNB (v : WordNB) : Prop × Prop :=
  (OnWhole 0 15 (fun k : NB => k.1 = true) v, AllAt (fun k : NB => k.2.2.2 = false) v 15)

theorem inspRecNB_retain (w : Word) : inspRecNB (retain noBlower w) = inspRec w := by
  have e1 : OnWhole 0 15 (fun k : NB => k.1 = true) (retain noBlower w) = CallWhole w :=
    propext ⟨fun h t h1 h2 k hk => h t h1 h2 (noBlower k) ((reads_retain noBlower w t _).2 ⟨k, hk, rfl⟩),
      fun h t h1 h2 k' hr => by
        obtain ⟨k, hk, e⟩ := (reads_retain noBlower w t k').1 hr
        rw [← e]
        exact h t h1 h2 k hk⟩
  have e2 : AllAt (fun k : NB => k.2.2.2 = false) (retain noBlower w) 15 = CoolEnd w :=
    propext ⟨fun h k hk => h (noBlower k) ((reads_retain noBlower w 15 _).2 ⟨k, hk, rfl⟩),
      fun h k' hr => by
        obtain ⟨k, hk, e⟩ := (reads_retain noBlower w 15 k').1 hr
        rw [← e]
        exact h k hk⟩
  show (OnWhole 0 15 (fun k : NB => k.1 = true) (retain noBlower w),
    AllAt (fun k : NB => k.2.2.2 = false) (retain noBlower w) 15) = (CallWhole w, CoolEnd w)
  rw [e1, e2]

/-- **A determined set of attainable words that contains both answers.**  The blower-forgetting key determines
the set (first conjunct; Dynamics07 with content).  At `s0` the set has a member that fired and a member that
did not, with the same inspection record and the same retained end. -/
theorem determined_set_has_both_answers :
    Determines (formedStarts fur) noBlower (attain fur Ev noBlower 0 15 BlowerFree) ∧
      ∃ m₁ ∈ attain fur Ev noBlower 0 15 BlowerFree s0, ∃ m₂ ∈ attain fur Ev noBlower 0 15 BlowerFree s0,
        FiredK m₁.1 ∧ ¬ FiredK m₂.1 ∧ inspRecNB m₁.1 = inspRecNB m₂.1 ∧ m₁.2 = m₂.2 :=
  ⟨noBlower_determines,
    (retain noBlower wFire, noBlower sL), fire_attained_noBlower,
    (retain noBlower wFail, noBlower sL), fail_attained_noBlower,
    (firedK_retain wFire).2 fire_ever, fun h => fail_never ((firedK_retain wFail).1 h),
    (inspRecNB_retain wFire).trans (insp_fire.trans (insp_fail.symm.trans (inspRecNB_retain wFail).symm)),
    rfl⟩

/-- The determined sets at the two starts with one key are equal.  The identity key cannot say this. -/
theorem noBlower_sets_equal :
    attain fur Ev noBlower 0 15 BlowerFree s0 = attain fur Ev noBlower 0 15 BlowerFree s0' :=
  @noBlower_determines ⟨s0, s0_formed⟩ ⟨s0', s0'_formed⟩ noBlower_coarser.2.2.2.symm

/-- The question is not constant on the family: the set at `sL` lacks the failed-attempt word. -/
theorem noBlower_sets_differ :
    attain fur Ev noBlower 0 15 BlowerFree s0 ≠ attain fur Ev noBlower 0 15 BlowerFree sL := by
  intro h
  have hm : (retain noBlower wFail, noBlower sL) ∈ attain fur Ev noBlower 0 15 BlowerFree sL := by
    rw [← h]
    exact fail_attained_noBlower
  obtain ⟨-, -, y, ⟨p, h01, -, hpa, hag, -⟩, -⟩ := hm
  have e : noBlower (p 0) = noBlower s0 := hag 0 (le_refl 0) h01
  rw [hpa] at e
  exact absurd e (by decide)

/-- **The both-answers statement at the other start.**  From `s0'`, a start from which neither commissioned
history was realized, the determined set has a member that fired and one that did not. -/
theorem both_answers_at_other_start :
    ∃ m₁ ∈ attain fur Ev noBlower 0 15 BlowerFree s0', ∃ m₂ ∈ attain fur Ev noBlower 0 15 BlowerFree s0',
      FiredK m₁.1 ∧ ¬ FiredK m₂.1 ∧ inspRecNB m₁.1 = inspRecNB m₂.1 := by
  obtain ⟨-, m₁, h₁, m₂, h₂, hf, hn, hr, -⟩ := determined_set_has_both_answers
  rw [noBlower_sets_equal] at h₁ h₂
  exact ⟨m₁, h₁, m₂, h₂, hf, hn, hr⟩

/-- A word at the key over `[0, 15]`: `blowerOn` at 0, then rest. -/
def blowWord : WordNB :=
  [OpPiece.evt 0 Op.blowerOn (noBlower s0) (noBlower s0), OpPiece.seg 0 15 (fun _ => noBlower s0)]

/-- **For the class of all words the blower-forgetting key does not determine the attainable set over
`[0, 15]`.**  The restriction to blower-free words in `noBlower_determines` is needed. -/
theorem noBlower_not_determined_allWords :
    ¬ Determines (formedStarts fur) noBlower (attain fur Ev noBlower 0 15 (fun _ => True)) := by
  intro h
  have e : attain fur Ev noBlower 0 15 (fun _ => True) s0' = attain fur Ev noBlower 0 15 (fun _ => True) s0 :=
    @h ⟨s0', s0'_formed⟩ ⟨s0, s0_formed⟩ noBlower_coarser.2.2.2
  have hin : (blowWord, noBlower s0) ∈ attain fur Ev noBlower 0 15 (fun _ => True) s0' :=
    mem_attain.2 ⟨trivial, ⟨rfl, rfl, rfl⟩, s0,
      ⟨s0, ⟨s0'_formed, rfl, rfl⟩, rfl, rfl, fun _ => s0, by norm_num, persist s0_formed 0 15, rfl,
        fun _ _ _ => rfl, rfl, s0_formed⟩, rfl⟩
  rw [e] at hin
  obtain ⟨-, -, y, ⟨z, ⟨-, hp, -⟩, -⟩, -⟩ := hin
  exact absurd (show s0.blower = false from hp) (by decide)

/-! ## 2. The identity key: the map between the two questions -/

/-- The class of all words. -/
def allWords : Word → Prop := fun _ => True

/-- The explicit key at the identity: the attainable set at a formed start is Dynamics07's `answer` there. -/
theorem attainable_eq_answer (a c : ℝ) (W : Word → Prop) {x : Pres} (hx : Formed x) :
    attain fur Ev (id : Pres → Pres) a c W x = answer fur Ev (id : Pres → Pres) a c W x :=
  attain_eq_answer hEv (segFit_id fur) (classFit_id fur Ev W) a c hx

theorem fail_attained : (wFail, sL) ∈ attain fur Ev (id : Pres → Pres) 0 15 allWords s0 :=
  mem_attain.2 ⟨trivial, fail_chain, sL, fail_real, rfl⟩

theorem fire_attained : (wFire, sL) ∈ attain fur Ev (id : Pres → Pres) 0 15 allWords s0 :=
  mem_attain.2 ⟨trivial, fire_chain, sL, fire_real, rfl⟩

/-- Both are in the answer key at `s0` as well. -/
theorem both_in_answer :
    (wFail, sL) ∈ answer fur Ev (id : Pres → Pres) 0 15 allWords s0 ∧
      (wFire, sL) ∈ answer fur Ev (id : Pres → Pres) 0 15 allWords s0 := by
  rw [← attainable_eq_answer 0 15 allWords s0_formed]
  exact ⟨fail_attained, fire_attained⟩

/-- **"Did the realized history fire" is not a function of the start present.** -/
theorem ever_not_function_of_start :
    ¬ ∃ g : Pres → Prop, ∀ (x : Pres) (m : Word × Pres),
      m ∈ attain fur Ev (id : Pres → Pres) 0 15 allWords x → (EverFired m.1 ↔ g x) := by
  intro h
  obtain ⟨g, hg⟩ := h
  have h1 : g s0 := (hg s0 (wFire, sL) fire_attained).1 fire_ever
  exact fail_never ((hg s0 (wFail, sL) fail_attained).2 h1)

/-- A member of the attainable set at the identity key is a lawful fifteen-minute history. -/
theorem attained_lawful {W : Word → Prop} {x : Pres} {m : Word × Pres}
    (h : m ∈ attain fur Ev (id : Pres → Pres) 0 15 W x) : Lawful15 m.1 :=
  lawful_of_attain h

/-- From a burner-off start it is a burner-off-start history. -/
theorem attained_offStart {W : Word → Prop} {x : Pres} {m : Word × Pres} (hx : x.burner = false)
    (h : m ∈ attain fur Ev (id : Pres → Pres) 0 15 W x) : OffStart m.1 := by
  obtain ⟨-, hc, y, hR, -⟩ := h
  exact ⟨hc, x, y, hx, hR⟩

/-- Every lawful fifteen-minute history is attainable from its own start. -/
theorem lawful_attained {w : Word} (h : Lawful15 w) :
    ∃ x y : Pres, (w, y) ∈ attain fur Ev (id : Pres → Pres) 0 15 allWords x :=
  lawful_iff_attained.1 h

/-- The ignition model theorem read on the attainable set of a burner-off start. -/
theorem attained_ever_iff_log {x : Pres} {m : Word × Pres} (hx : x.burner = false)
    (h : m ∈ attain fur Ev (id : Pres → Pres) 0 15 allWords x) : EverFired m.1 ↔ igLog m.1 ≠ [] :=
  ever_iff_log (attained_offStart hx h)

/-! ## 3. A start key that reads the two observed subjects -/

/-- The two observed subjects, read on a present. -/
def inspKey (x : Pres) : Bool × Bool := (x.call, x.hot)

theorem inspKey_s0_s1 : inspKey s0 = inspKey s1 := rfl

/-- `ignite` has no step from `s0`. -/
theorem no_ignite_s0 : ¬ ∃ y, Ev Op.ignite s0 y := by
  intro h
  obtain ⟨y, -, hp, -⟩ := h
  have hc : s0.ctrl = Ctrl.trial := hp
  exact absurd hc (by decide)

/-- **`ignite` does not replay at this start key.** -/
theorem not_opFitAt_inspKey : ¬ OpFitAt fur Ev inspKey Op.ignite := by
  intro h
  obtain ⟨y', hE, -⟩ := h s1 sR s0 ev_ignite s0_formed inspKey_s0_s1
  exact no_ignite_s0 ⟨y', hE⟩

/-- Segments do fit there (constant segments fit at every key).  The failing premise is the operation's. -/
theorem inspKey_segFit : SegFit fur inspKey := fur_segFit inspKey

/-- So the key does not determine the successor keys of `ignite` (exact Dynamics07 boundary). -/
theorem inspKey_succ_not_determined :
    ¬ Determines (formedStarts fur) inspKey (succKeys Ev inspKey Op.ignite) :=
  fun h => not_opFitAt_inspKey
    ((opFitAt_iff_succKeys_determines_of_events (D := fur) (fun x y hE => hEv Op.ignite x y hE)).2 h)

/-- Feasibility of `ignite` is conflated at this key. -/
theorem inspKey_feasible_conflated :
    Conflates (formedStarts fur) inspKey (opFeasible Ev Op.ignite) :=
  ⟨⟨s1, s1_formed⟩, ⟨s0, s0_formed⟩, fun h => no_ignite_s0 (Eq.mp h ⟨sR, ev_ignite⟩), rfl⟩

/-- A word at the key over `[0, 15]`: `ignite` at 0, then rest. -/
def igWord : List (OpPiece ℝ (Bool × Bool) Op) :=
  [OpPiece.evt 0 Op.ignite (true, false) (true, false), OpPiece.seg 0 15 (fun _ => (true, false))]

theorem igWord_from_s1 :
    (igWord, ((true, false) : Bool × Bool)) ∈ attain fur Ev inspKey 0 15 (fun _ => True) s1 :=
  mem_attain.2 ⟨trivial, ⟨rfl, rfl, rfl⟩, sR,
    ⟨sR, ev_ignite, rfl, rfl, fun _ => sR, by norm_num, persist sR_formed 0 15, rfl, fun _ _ _ => rfl,
      rfl, sR_formed⟩, rfl⟩

theorem igWord_not_from_s0 :
    (igWord, ((true, false) : Bool × Bool)) ∉ attain fur Ev inspKey 0 15 (fun _ => True) s0 := by
  intro h
  obtain ⟨-, -, y, ⟨z, hE, -⟩, -⟩ := h
  exact no_ignite_s0 ⟨z, hE⟩

/-- **The attainable set over `[0, 15]` is not determined by this start key.** -/
theorem inspKey_not_determined_0_15 :
    ¬ Determines (formedStarts fur) inspKey (attain fur Ev inspKey 0 15 (fun _ => True)) := by
  intro h
  have e : attain fur Ev inspKey 0 15 (fun _ => True) s1 = attain fur Ev inspKey 0 15 (fun _ => True) s0 :=
    @h ⟨s1, s1_formed⟩ ⟨s0, s0_formed⟩ inspKey_s0_s1.symm
  apply igWord_not_from_s0
  rw [← e]
  exact igWord_from_s1

/-- The inspection record read on a word at `inspKey`. -/
def inspRecK (v : List (OpPiece ℝ (Bool × Bool) Op)) : Prop × Prop :=
  (OnWhole 0 15 (fun k : Bool × Bool => k.1 = true) v, AllAt (fun k : Bool × Bool => k.2 = false) v 15)

/-- **The explicit projection.**  The inspection record of a history is a function of its word retained at
`inspKey`. -/
theorem inspRec_factors (w : Word) : inspRec w = inspRecK (retain inspKey w) := by
  have e1 : CallWhole w = OnWhole 0 15 (fun k : Bool × Bool => k.1 = true) (retain inspKey w) :=
    propext ⟨fun h t h1 h2 k' hr => by
        obtain ⟨k, hk, e⟩ := (reads_retain inspKey w t k').1 hr
        rw [← e]
        exact h t h1 h2 k hk,
      fun h t h1 h2 k hk => h t h1 h2 (inspKey k) ((reads_retain inspKey w t _).2 ⟨k, hk, rfl⟩)⟩
  have e2 : CoolEnd w = AllAt (fun k : Bool × Bool => k.2 = false) (retain inspKey w) 15 :=
    propext ⟨fun h k' hr => by
        obtain ⟨k, hk, e⟩ := (reads_retain inspKey w 15 k').1 hr
        rw [← e]
        exact h k hk,
      fun h k hk => h (inspKey k) ((reads_retain inspKey w 15 _).2 ⟨k, hk, rfl⟩)⟩
  show (CallWhole w, CoolEnd w) = (OnWhole 0 15 (fun k : Bool × Bool => k.1 = true) (retain inspKey w),
    AllAt (fun k : Bool × Bool => k.2 = false) (retain inspKey w) 15)
  rw [e1, e2]

/-- **The retained word is finer than the record.**  Retained at `inspKey`, both commissioned histories are
attainable from `s0`; their retained words keep different typed operations; their inspection records are
equal. -/
theorem retained_separates :
    ((retain inspKey wFire, inspKey sL) ∈ attain fur Ev inspKey 0 15 (fun _ => True) s0 ∧
        (retain inspKey wFail, inspKey sL) ∈ attain fur Ev inspKey 0 15 (fun _ => True) s0) ∧
      opsOf (retain inspKey wFire) ≠ opsOf (retain inspKey wFail) ∧
      inspRecK (retain inspKey wFire) = inspRecK (retain inspKey wFail) := by
  refine ⟨⟨attain_retain inspKey fire_attained, attain_retain inspKey fail_attained⟩, ?_, ?_⟩
  · rw [opsOf_retain, opsOf_retain, fire_ops, fail_ops]
    intro h
    exact absurd (congrArg List.length h) (by decide)
  · rw [← inspRec_factors, ← inspRec_factors, insp_fire, insp_fail]

end

end ASIInterp.Dynamics.Furnace
