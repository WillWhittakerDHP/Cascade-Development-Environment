import ASIDyn.Dynamics12.Interp.FurnaceWitness

/-!
# ASIDyn.Dynamics12.Interp.FurnaceRecord — what the fifteen-minute record settles about firing

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 interpretation.  Model and witnesses of `FurnaceModel` and `FurnaceWitness`, unchanged.

The cases here are presentations of ACTUAL HISTORIES (lawful words at the identity key), not starts.  The
Dynamics07 question over the set of words attainable from a start is in `FurnaceAttainable`.  Samples are in
`FurnaceSamples`.

## Time questions about the burner, and their conventions

| Question | Definition | Convention |
|---|---|---|
| `EverFired w` | `Sometime On w` | SOME reading at some time has the burner firing |
| `FiredSpan w` | an interval `[s, t]`, `s < t`, every time read, EVERY reading firing | every side, positive span |
| `FiringAtEnd w` | `AllAt On w 15` | EVERY reading at minute 15 has the burner firing |
| `FiredThroughout w` | `OnWhole 0 15 On w` | EVERY reading at every time of `[0, 15]` |

The conventions are choices.  `EverFired` is the some-side reading: the after-readout of an `ignite` counts
even when a `shutdown` follows at the same instant (`flash_ever`, with `flash_not_span`).  `FiredSpan` is the
reading under which the burner fired for a strictly positive time.  `FiredSpan → EverFired` and
`FiredThroughout → FiringAtEnd` on every word (`span_ever`, `throughout_end`); `FiringAtEnd → EverFired` on a
lawful word (`end_ever`).  `everFired_in_interval`: on a lawful word `EverFired` is "fired at a time of `[0, 15]`".

The questions and records are defined on every word.  The every-side ones hold vacuously where a word has no
reading; every statement below that needs a reading is made on a lawful family, where there is one.

Verdicts on the witnesses:

| Word | call throughout | cool at 15 | ever fired | fired a positive span | firing at 15 | fired throughout |
|---|---|---|---|---|---|---|
| `wFail` | yes | yes | no | no | no | no |
| `wFire` | yes | yes | yes | yes, inside `[2, 4]` | no | no |
| `wFlash` | yes | yes | yes, at the instant 2 only | no | no | no |
| `wLate` | yes | yes | yes | yes | yes | no |
| `wThrough` | yes | yes | yes | yes | yes | yes |
| `wIdle` | yes | yes | no | no | no | no |

Declarations behind the table: `fail_never`, `fail_not_span`, `fail_end_off`, `fail_not_throughout`;
`fire_ever`, `fire_on_iff`, `fire_span`, `fire_positive_span`, `fire_end_off`, `fire_not_throughout`, and
`fire_junctions` (at minutes 2 and 4 one reading fires and one does not); `flash_ever`, `flash_on_iff`,
`flash_not_span`, `flash_not_all`, `flash_end_off`, `flash_not_throughout`, `insp_flash`; `late_ever`,
`late_firedSpan`, `late_end_on`, `late_not_throughout`; `through_ever`, `through_firedSpan`, `through_end_on`,
`through_throughout`; `idle_common` (with the chain of implications for its four "no").

Continuous call is not continuous firing (`call_whole_not_firing_whole`) and not even one firing
(`call_whole_not_even_once`).  `cool_end_permitted`: both commissioned histories are lawful and read cool at
minute 15.

## Families, record, verdicts

* `Lawful15`: all lawful words over `[0, 15]`.  `OffStart`: actual start with the burner off.  `OffCool`:
  actual start with the burner off and the air cool.  `OffCool ⊆ OffStart ⊆ Lawful15` (`offCool_offStart`,
  `offStart_lawful`).
* `inspRec w = (CallWhole w, CoolEnd w)`: the inspection record.  `commonRec = (True, True)` is "call active
  throughout, air cool at minute 15".
* `insp_conflates`, `insp_not_determines`, `insp_mixed_fiber`: on `OffStart` the record conflates `wFire` and
  `wFail` for `EverFired`; so it does not determine it; the fiber over `commonRec` has mixed answers
  (`insp_not_determines_of_fiber` is the same negative verdict through Cascade's mixed-fiber comparison).
  `insp_span_conflates`: the same for `FiredSpan`.
* On that fiber `FiringAtEnd` is mixed too (`insp_end_mixed`, by `wLate`) and `FiredThroughout` is excluded by
  the family's start premise, not by the record (`insp_throughout_excluded`).  On `Lawful15` all three are mixed
  (`lawful_fiber_mixed`, by `wThrough`).  `fiber_supports`: what the fiber does support.

## Stronger common records

* `inspB_conflates`: adding the blower reading at minute 15 changes nothing.
* `trace3_conflates`: nor does the COMPLETE trace of the call, the blower and the air indication at every time
  of the interval.  "It never got hot", read over the whole interval (`CoolWhole`), is in this record, and
  both histories satisfy it (`fail_cool_whole`, `fire_cool_whole`).
* `ends_conflates`: nor does every subject at minute 0 and at minute 15 with the call throughout.  This one
  depends on `shutdown` and `failAttempt` having the same result (`shutdown_fail_same_end`); the complete end
  reading does separate `wLate` (`ends_separates_late`).  The others do not depend on it.

## The other value of the air reading

On ONE family, `OffCool`:

* `offCool_cool_mixed`: cool at minute 15 leaves "ever fired" mixed.
* `offCool_hot_entails`: a hot reading at minute 15 entails it.  `hotEnd_iff_not_coolEnd`: that is the other
  value of the record component.  Proof: `fired_of_hot` (the air goes hot only by `reach`, which needs the
  burner firing).

The cool start is needed: on `OffStart` alone the hot branch is mixed (`hot_mixed_on_offStart`, by `wHotIdle`).
And "cool at minute 15" is not "it never got hot": `cool_end_not_never_hot` (`wHotFell` got hot and cooled).
The whole-interval reading `CoolWhole` excludes that history and still does not separate the pair.

## The observation that settles "ever fired"

* `igLog w`: the times of the `ignite` operations of the word.  This is the TRUE list, read from the word's own
  typed-operation skeleton (`mem_igLog`); it is not an observation.
* **Model theorem** `ever_iff_log`: on `OffStart`, `EverFired w ↔ igLog w ≠ []`.  Proof: the burner goes on
  only by `ignite` and segments are constant (`never_on_of_log_nil`), and the after-readout of an `ignite` has
  the burner firing (`fired_of_log`; this direction is exactly the some-side convention).
* **Observation contract.**  A supplied log `L` is `LogSound L w` when every entry is a true ignition time and
  `LogComplete L w` when every true ignition time is an entry.  `log_contract`: on `OffStart`, a sound and
  complete log is nonempty exactly when the burner ever fired.  The two halves: `sound_gives_presence` (any
  lawful history; no start premise) and `complete_gives_absence` (needs the burner-off start).
* `obs_determines`, `obs_hasAnswerKey`: on observed cases (history, sound and complete log) with a burner-off
  start, the log determines `EverFired`.  `obs_cases`: such cases exist on both sides of the question.
  `log_determines` is the special case where the supplied log is the true list.
* Each half is needed: `sound_only_conflates`, `complete_only_conflates`.
* The start premise is needed: `log_conflates_lawful` (`wThrough` fired throughout with no ignition in the
  interval).  `startLog_determines`: on `Lawful15` the burner reading at minute 0 with the true log does.
* **The log does not settle duration.**  `log_conflates_span`: `wFire` and `wFlash` have the same ignition
  times and differ on `FiredSpan`.  `obs_conflates_span`: the same for a supplied log under the full contract.
  A record that settled it would need the times the burner stopped as well; none is built here.

So the extra observation that settles the some-side "ever fired" is a sound and complete log of the operation
that starts the burner over the interval, together with the burner reading at the start of the interval (or the
premise that it was off).

## Provenance

A log records operations.  `EverFired` is derived from it by the contract and the model theorem.  A record that
stored the answer would determine it with no contract (`answer_record_determines`); that is a recorded answer,
not a measurement, and is not offered as one.

Scope.  One declared model.  The contract results depend on the declared laws: that the burner starts only by
`ignite` and that segments are constant.  Whether an actual controller log is sound and complete is not
claimed.

(Adopted from the separated review `REVIEW_DYN12_A`: the flash control and `FiredSpan` verdicts (probe `P03`);
`everFired_in_interval` (`P04`); `trace3`, `hot_mixed_on_offStart`, `hotEnd_iff_not_coolEnd`,
`ends_separates_late` (`P05`); `cool_end_not_never_hot` (`P11`); from its delta check, `flash_end_off`,
`flash_not_throughout` (`Q05`).  The split of the log into a true list and a
supplied log with a contract answers its finding S4.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings
  ASIMath.Dynamics.ActualHistory
open Cascade.Determination (Determines Conflates not_determines_of_conflates)
open Cascade.QuestionStatus (MixedAnswers Excluded Entailed)

noncomputable section

/-! ## The time questions -/

/-- The burner is firing in some reading at some time. -/
def EverFired (w : Word) : Prop := Sometime On w

/-- Every reading at minute 15 has the burner firing. -/
def FiringAtEnd (w : Word) : Prop := AllAt On w 15

/-- Every reading at every time of `[0, 15]` has the burner firing. -/
def FiredThroughout (w : Word) : Prop := OnWhole 0 15 On w

/-- **Fired over a strictly positive span**: an interval `[s, t]` with `s < t` such that every time of it has a
reading and every reading there has the burner firing. -/
def FiredSpan (w : Word) : Prop :=
  ∃ s t : ℝ, s < t ∧ ∀ u, s ≤ u → u ≤ t → AllAt On w u ∧ SomeAt On w u

/-- A positive span of firing is a firing. -/
theorem span_ever {w : Word} (h : FiredSpan w) : EverFired w := by
  obtain ⟨s, t, hst, hu⟩ := h
  exact ⟨s, (hu s (le_refl s) (le_of_lt hst)).2⟩

/-! ## Families of actual history cases -/

/-- All lawful fifteen-minute histories. -/
def Lawful15 (w : Word) : Prop := Lawful fur Ev 0 15 w

/-- Lawful fifteen-minute histories whose actual start has the burner off. -/
def OffStart (w : Word) : Prop :=
  KChain (0 : ℝ) (w.map OpPiece.forget) 15 ∧
    ∃ x y : Pres, x.burner = false ∧ OpRealizes fur Ev (id : Pres → Pres) w x y

/-- Lawful fifteen-minute histories whose actual start has the burner off and the air cool. -/
def OffCool (w : Word) : Prop :=
  KChain (0 : ℝ) (w.map OpPiece.forget) 15 ∧
    ∃ x y : Pres, x.burner = false ∧ x.hot = false ∧ OpRealizes fur Ev (id : Pres → Pres) w x y

theorem offStart_lawful {w : Word} (h : OffStart w) : Lawful15 w := by
  obtain ⟨hc, x, y, -, hR⟩ := h
  exact ⟨hc, x, y, hR⟩

theorem offCool_offStart {w : Word} (h : OffCool w) : OffStart w := by
  obtain ⟨hc, x, y, hb, -, hR⟩ := h
  exact ⟨hc, x, y, hb, hR⟩

theorem fail_offCool : OffCool wFail := ⟨fail_chain, s0, sL, rfl, rfl, fail_real⟩
theorem fire_offCool : OffCool wFire := ⟨fire_chain, s0, sL, rfl, rfl, fire_real⟩
theorem hot_offCool : OffCool wHot := ⟨hot_chain, s0, sH, rfl, rfl, hot_real⟩

theorem fail_off : OffStart wFail := offCool_offStart fail_offCool
theorem fire_off : OffStart wFire := offCool_offStart fire_offCool
theorem late_off : OffStart wLate := ⟨late_chain, s0, sR, rfl, late_real⟩
theorem flash_off : OffStart wFlash := ⟨flash_chain, s0, sL, rfl, flash_real⟩
theorem hot_off : OffStart wHot := offCool_offStart hot_offCool
theorem hotIdle_off : OffStart wHotIdle := ⟨hotIdle_chain, sHotIdle, sHotIdle, rfl, hotIdle_real⟩
theorem hotFell_off : OffStart wHotFell := ⟨hotFell_chain, s0, sL, rfl, hotFell_real⟩

/-! ## Readings of the witnesses, by subject -/

theorem fail_fields {t : ℝ} {k : Pres} (h : Reads wFail t k) :
    k.call = true ∧ k.burner = false ∧ k.hot = false ∧ k.blower = true := by
  rcases fail_states h with rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem fire_fields {t : ℝ} {k : Pres} (h : Reads wFire t k) :
    k.call = true ∧ k.hot = false ∧ k.blower = true := by
  rcases fire_states h with (rfl | rfl | rfl) | ⟨rfl, -, -⟩
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem late_fields {t : ℝ} {k : Pres} (h : Reads wLate t k) : k.call = true ∧ k.hot = false := by
  rcases late_states h with rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

theorem flash_fields {t : ℝ} {k : Pres} (h : Reads wFlash t k) : k.call = true ∧ k.hot = false := by
  rcases flash_states h with (rfl | rfl | rfl) | ⟨rfl, -⟩
  all_goals exact ⟨rfl, rfl⟩

theorem through_fields {t : ℝ} {k : Pres} (h : Reads wThrough t k) :
    k.call = true ∧ k.hot = false ∧ k.burner = true := by
  have e := through_states h
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Verdicts on the witnesses -/

/-- **`wFail` never fires.** -/
theorem fail_never : ¬ EverFired wFail := by
  intro h
  obtain ⟨t, k, hr, hk⟩ := h
  exact bool_clash (fail_fields hr).2.1 hk

theorem fail_end_off : ¬ FiringAtEnd wFail :=
  fun h => bool_clash (rfl : sL.burner = false) (h sL (fail_end.2 rfl))

theorem fail_not_throughout : ¬ FiredThroughout wFail :=
  fun h => fail_end_off (h 15 (by norm_num) (le_refl 15))

/-- **In `wFire` some reading at `t` has the burner firing exactly when `2 ≤ t ≤ 4`.** -/
theorem fire_on_iff {t : ℝ} : SomeAt On wFire t ↔ 2 ≤ t ∧ t ≤ 4 := by
  constructor
  · intro h
    obtain ⟨k, hr, hk⟩ := h
    rcases fire_states hr with (rfl | rfl | rfl) | ⟨-, h1, h2⟩
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact ⟨h1, h2⟩
  · intro h
    exact ⟨sR, fire_reads_sR h.1 h.2, rfl⟩

/-- **`wFire` fired.** -/
theorem fire_ever : EverFired wFire := ⟨3, fire_on_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- **A strictly positive span.**  At every time of the open interval `(2, 4)` the word has a reading, and
every reading has the burner firing. -/
theorem fire_span {t : ℝ} (hlo : 2 < t) (hhi : t < 4) : AllAt On wFire t ∧ SomeAt On wFire t := by
  refine ⟨fun k hr => ?_, fire_on_iff.2 ⟨le_of_lt hlo, le_of_lt hhi⟩⟩
  have e := fire_interior hlo hhi hr
  rw [e]
  exact (rfl : sR.burner = true)

/-- The positive span as one statement: an interval `[s, t]` with `s < t` on which every time has a reading and
every reading has the burner firing. -/
theorem fire_positive_span :
    ∃ s t : ℝ, s < t ∧ ∀ u, s ≤ u → u ≤ t → AllAt On wFire u ∧ SomeAt On wFire u :=
  ⟨5 / 2, 7 / 2, by norm_num, fun u h1 h2 => fire_span (by linarith) (by linarith)⟩

/-- **The two junction instants.**  At minute 2 (ignition) and minute 4 (shutdown) one reading has the burner
firing and one does not. -/
theorem fire_junctions :
    (SomeAt On wFire 2 ∧ ¬ AllAt On wFire 2) ∧ (SomeAt On wFire 4 ∧ ¬ AllAt On wFire 4) :=
  ⟨⟨fire_on_iff.2 ⟨le_refl 2, by norm_num⟩,
      fun h => bool_clash (rfl : s1.burner = false) (h s1 fire_junction_ignite.1)⟩,
    ⟨fire_on_iff.2 ⟨by norm_num, le_refl 4⟩,
      fun h => bool_clash (rfl : sL.burner = false) (h sL fire_junction_shutdown.2)⟩⟩

theorem fire_end_off : ¬ FiringAtEnd wFire :=
  fun h => bool_clash (rfl : sL.burner = false) (h sL (fire_end.2 rfl))

theorem fire_not_throughout : ¬ FiredThroughout wFire :=
  fun h => fire_end_off (h 15 (by norm_num) (le_refl 15))

/-- **`wFire` fired over a strictly positive span.** -/
theorem fire_firedSpan : FiredSpan wFire := fire_positive_span

/-- In `wFlash` some reading at `t` has the burner firing exactly at the instant `t = 2`. -/
theorem flash_on_iff {t : ℝ} : SomeAt On wFlash t ↔ t = 2 := by
  constructor
  · intro h
    obtain ⟨k, hr, hk⟩ := h
    rcases flash_states hr with (rfl | rfl | rfl) | ⟨-, ht⟩
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact ht
  · intro h
    rw [h]
    exact ⟨sR, flash_reads_sR, rfl⟩

/-- **The zero-duration firing counts as "ever fired"** under the some-side convention. -/
theorem flash_ever : EverFired wFlash := ⟨2, flash_on_iff.2 rfl⟩

/-- **It is not a firing over a positive span.** -/
theorem flash_not_span : ¬ FiredSpan wFlash := by
  intro h
  obtain ⟨s, t, hst, hu⟩ := h
  have h1 := flash_on_iff.1 (hu s (le_refl s) (le_of_lt hst)).2
  have h2 := flash_on_iff.1 (hu t (le_of_lt hst) (le_refl t)).2
  linarith

/-- At its one firing instant `wFlash` also has a reading with the burner off. -/
theorem flash_not_all : ¬ AllAt On wFlash 2 :=
  fun h => bool_clash (rfl : s1.burner = false) (h s1 flash_reads_s1)

theorem flash_end_off : ¬ FiringAtEnd wFlash :=
  fun h => bool_clash (rfl : sL.burner = false) (h sL flash_end_read)

theorem flash_not_throughout : ¬ FiredThroughout wFlash :=
  fun h => flash_end_off (h 15 (by norm_num) (le_refl 15))

theorem fail_not_span : ¬ FiredSpan wFail := fun h => fail_never (span_ever h)

theorem late_ever : EverFired wLate := ⟨15, sR, late_end.2 rfl, rfl⟩

theorem late_firedSpan : FiredSpan wLate := by
  refine ⟨3, 15, by norm_num, fun u h1 h2 => ⟨fun k hr => ?_, sR, late_reads_sR (by linarith) h2, rfl⟩⟩
  rw [late_interior (by linarith) hr]
  exact (rfl : sR.burner = true)

theorem late_end_on : FiringAtEnd wLate := by
  intro k hr
  have e := late_end.1 hr
  rw [e]
  exact (rfl : sR.burner = true)

theorem late_not_throughout : ¬ FiredThroughout wLate :=
  fun h => bool_clash (rfl : s0.burner = false) (h 0 (le_refl 0) (by norm_num) s0 late_start_read)

theorem through_throughout : FiredThroughout wThrough := fun _ _ _ _ hr => (through_fields hr).2.2

theorem through_end_on : FiringAtEnd wThrough := through_throughout 15 (by norm_num) (le_refl 15)

theorem through_ever : EverFired wThrough :=
  ⟨0, sR, through_reads (le_refl 0) (by norm_num), rfl⟩

theorem through_firedSpan : FiredSpan wThrough :=
  ⟨0, 15, by norm_num, fun u h1 h2 => ⟨through_throughout u h1 h2, sR, through_reads h1 h2, rfl⟩⟩

/-- On any word, firing throughout includes firing at minute 15. -/
theorem throughout_end {w : Word} (h : FiredThroughout w) : FiringAtEnd w :=
  h 15 (by norm_num) (le_refl 15)

/-- On a lawful word, firing at minute 15 gives a firing: the word is read there. -/
theorem end_ever {w : Word} (hw : Lawful15 w) (h : FiringAtEnd w) : EverFired w := by
  obtain ⟨k, hk⟩ :=
    lawful_covered (by norm_num : (0 : ℝ) ≠ 15) hw (by norm_num : (0 : ℝ) ≤ 15) (le_refl 15)
  exact ⟨15, k, hk, h k hk⟩

/-- **On a lawful history "ever fired" is "fired at a time of the observed interval".** -/
theorem everFired_in_interval {w : Word} (hw : Lawful15 w) :
    EverFired w ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 15 ∧ SomeAt On w t := by
  obtain ⟨hc, x, y, hR⟩ := hw
  constructor
  · intro h
    obtain ⟨t, k, hr, hk⟩ := h
    obtain ⟨h1, h2⟩ := (reads_in_span w 0 15 x y hR hc).2 t k hr
    exact ⟨t, h1, h2, k, hr, hk⟩
  · intro h
    obtain ⟨t, -, -, h⟩ := h
    exact ⟨t, h⟩

/-! ## The inspection record -/

/-- Every reading at every time of `[0, 15]` has the call active. -/
def CallWhole (w : Word) : Prop := OnWhole 0 15 (fun k : Pres => k.call = true) w

/-- Every reading at minute 15 has the air cool. -/
def CoolEnd (w : Word) : Prop := AllAt (fun k : Pres => k.hot = false) w 15

/-- Every reading at minute 15 has the blower on. -/
def BlowerEnd (w : Word) : Prop := AllAt (fun k : Pres => k.blower = true) w 15

/-- **The inspection record**: was the call active throughout, and was the air cool at minute 15. -/
def inspRec (w : Word) : Prop × Prop := (CallWhole w, CoolEnd w)

/-- The record value "call active throughout, air cool at minute 15". -/
def commonRec : Prop × Prop := (True, True)

/-- The fiber of the inspection record over `commonRec`. -/
def inspFiber : Word → Prop := fun w => inspRec w = commonRec

theorem inspRec_iff {w : Word} : inspRec w = commonRec ↔ CallWhole w ∧ CoolEnd w := by
  constructor
  · intro h
    have h1 : CallWhole w = True := congrArg Prod.fst h
    have h2 : CoolEnd w = True := congrArg Prod.snd h
    exact ⟨of_eq_true h1, of_eq_true h2⟩
  · intro h
    show (CallWhole w, CoolEnd w) = (True, True)
    rw [eq_true h.1, eq_true h.2]

theorem fail_call : CallWhole wFail := fun _ _ _ _ hr => (fail_fields hr).1
theorem fire_call : CallWhole wFire := fun _ _ _ _ hr => (fire_fields hr).1
theorem late_call : CallWhole wLate := fun _ _ _ _ hr => (late_fields hr).1
theorem through_call : CallWhole wThrough := fun _ _ _ _ hr => (through_fields hr).1

theorem fail_cool_end : CoolEnd wFail := fun _ hr => (fail_fields hr).2.2.1
theorem fire_cool_end : CoolEnd wFire := fun _ hr => (fire_fields hr).2.1
theorem late_cool_end : CoolEnd wLate := fun _ hr => (late_fields hr).2
theorem through_cool_end : CoolEnd wThrough := fun _ hr => (through_fields hr).2.1

/-- **The supplied law permits the cool endpoint reading in both histories**: both are lawful and both read
cool at minute 15. -/
theorem cool_end_permitted : (Lawful15 wFail ∧ CoolEnd wFail) ∧ (Lawful15 wFire ∧ CoolEnd wFire) :=
  ⟨⟨fail_lawful, fail_cool_end⟩, ⟨fire_lawful, fire_cool_end⟩⟩

theorem insp_fail : inspRec wFail = commonRec := inspRec_iff.2 ⟨fail_call, fail_cool_end⟩
theorem insp_fire : inspRec wFire = commonRec := inspRec_iff.2 ⟨fire_call, fire_cool_end⟩
theorem insp_late : inspRec wLate = commonRec := inspRec_iff.2 ⟨late_call, late_cool_end⟩
theorem insp_through : inspRec wThrough = commonRec := inspRec_iff.2 ⟨through_call, through_cool_end⟩

theorem insp_flash : inspRec wFlash = commonRec :=
  inspRec_iff.2 ⟨fun _ _ _ _ hr => (flash_fields hr).1, fun _ hr => (flash_fields hr).2⟩

theorem idle_offCool : OffCool wIdle := ⟨idle_chain, s0, s0, rfl, rfl, idle_real⟩

/-- **"Call on, idle for fifteen minutes" is a lawful burner-off, air-cool start history with the common
inspection record, and it never fired.**  Nothing in the model compels an attempt. -/
theorem idle_common : OffCool wIdle ∧ inspRec wIdle = commonRec ∧ ¬ EverFired wIdle := by
  have hs : ∀ (t : ℝ) (k : Pres), Reads wIdle t k → k = s0 := by
    intro t k hr
    rcases reads_idle.1 hr with ⟨-, -, e⟩ | h
    · exact e.symm
    · exact h.elim
  refine ⟨idle_offCool, inspRec_iff.2 ⟨fun t _ _ k hr => ?_, fun k hr => ?_⟩, fun h => ?_⟩
  · rw [hs t k hr]
    exact (rfl : s0.call = true)
  · rw [hs 15 k hr]
    exact (rfl : s0.hot = false)
  · obtain ⟨t, k, hr, hk⟩ := h
    rw [hs t k hr] at hk
    exact bool_clash (rfl : s0.burner = false) hk

/-- **Continuous call is not continuous firing.** -/
theorem call_whole_not_firing_whole : ¬ ∀ w : Word, Lawful15 w → CallWhole w → FiredThroughout w :=
  fun h => fail_not_throughout (h wFail fail_lawful fail_call)

/-- Continuous call does not give even one firing. -/
theorem call_whole_not_even_once : ¬ ∀ w : Word, OffStart w → CallWhole w → EverFired w :=
  fun h => fail_never (h wFail fail_off fail_call)

/-! ## What the inspection record settles -/

/-- **The record conflates the two histories for "did the burner ever fire".** -/
theorem insp_conflates :
    Conflates (fun p : {w : Word // OffStart w} => p.1) inspRec EverFired :=
  ⟨⟨wFire, fire_off⟩, ⟨wFail, fail_off⟩, fun h => fail_never (Eq.mp h fire_ever),
    insp_fire.trans insp_fail.symm⟩

/-- **The record does not determine whether the burner ever fired.** -/
theorem insp_not_determines :
    ¬ Determines (fun p : {w : Word // OffStart w} => p.1) inspRec EverFired :=
  not_determines_of_conflates insp_conflates

/-- **The mixed fiber.**  Among burner-off-start histories with the call active throughout and the air cool at
minute 15, one fired and one did not. -/
theorem insp_mixed_fiber : MixedAnswers (OffStart ⊓ inspFiber) EverFired :=
  ⟨⟨wFire, ⟨fire_off, insp_fire⟩, fire_ever⟩, ⟨wFail, ⟨fail_off, insp_fail⟩, fail_never⟩⟩

/-- The same negative verdict through Cascade's mixed-fiber comparison. -/
theorem insp_not_determines_of_fiber :
    ¬ Determines (fun p : {w : Word // OffStart w} => p.1) inspRec EverFired :=
  fun h => (Cascade.QuestionStatus.determines_iff_no_mixed_fiber OffStart EverFired inspRec).1 h commonRec
    insp_mixed_fiber

/-- **The record conflates the pair for "fired over a positive span" as well.**  The adverse verdict does not
depend on the some-side convention. -/
theorem insp_span_conflates :
    Conflates (fun p : {w : Word // OffStart w} => p.1) inspRec FiredSpan :=
  ⟨⟨wFire, fire_off⟩, ⟨wFail, fail_off⟩, fun h => fail_not_span (Eq.mp h fire_firedSpan),
    insp_fire.trans insp_fail.symm⟩

/-- On the same fiber "firing at minute 15" is mixed as well: a cool reading does not exclude firing. -/
theorem insp_end_mixed : MixedAnswers (OffStart ⊓ inspFiber) FiringAtEnd :=
  ⟨⟨wLate, ⟨late_off, insp_late⟩, late_end_on⟩, ⟨wFail, ⟨fail_off, insp_fail⟩, fail_end_off⟩⟩

/-- A burner-off start excludes firing throughout.  The family premise does this, not the record. -/
theorem offStart_not_throughout {w : Word} (h : OffStart w) : ¬ FiredThroughout w := by
  obtain ⟨hc, x, y, hx, hR⟩ := h
  intro hth
  have hr : Reads w 0 x := lawful_start_read (by norm_num : (0 : ℝ) ≠ 15) hc hR
  exact bool_clash hx (hth 0 (le_refl 0) (by norm_num) x hr)

theorem insp_throughout_excluded : Excluded (OffStart ⊓ inspFiber) FiredThroughout :=
  ⟨⟨wFail, ⟨fail_off, insp_fail⟩⟩, fun _ hw => offStart_not_throughout hw.1⟩

/-- **Without the start premise all three time questions are mixed on the record fiber.** -/
theorem lawful_fiber_mixed :
    MixedAnswers (Lawful15 ⊓ inspFiber) EverFired ∧ MixedAnswers (Lawful15 ⊓ inspFiber) FiringAtEnd ∧
      MixedAnswers (Lawful15 ⊓ inspFiber) FiredThroughout :=
  ⟨⟨⟨wThrough, ⟨through_lawful, insp_through⟩, through_ever⟩, ⟨wFail, ⟨fail_lawful, insp_fail⟩, fail_never⟩⟩,
    ⟨⟨wThrough, ⟨through_lawful, insp_through⟩, through_end_on⟩,
      ⟨wFail, ⟨fail_lawful, insp_fail⟩, fail_end_off⟩⟩,
    ⟨⟨wThrough, ⟨through_lawful, insp_through⟩, through_throughout⟩,
      ⟨wFail, ⟨fail_lawful, insp_fail⟩, fail_not_throughout⟩⟩⟩

/-- **What the record fiber supports.**  For a lawful history with the common record: minute 15 has a reading;
every reading there is a formed present with the call active and the air cool; and every reading at every time
of `[0, 15]` is a formed present with the call active.  Nothing about the burner follows: see the mixed
statuses above. -/
theorem fiber_supports {w : Word} (hw : Lawful15 w) (hr : inspRec w = commonRec) :
    (∃ k, Reads w 15 k) ∧ (∀ k, Reads w 15 k → Formed k ∧ k.call = true ∧ k.hot = false) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 15 → ∀ k, Reads w t k → Formed k ∧ k.call = true) := by
  obtain ⟨hcall, hcool⟩ := inspRec_iff.1 hr
  have hcov :=
    lawful_covered (by norm_num : (0 : ℝ) ≠ 15) hw (by norm_num : (0 : ℝ) ≤ 15) (le_refl 15)
  obtain ⟨-, x, y, hR⟩ := hw
  exact ⟨hcov,
    fun k hk => ⟨reads_formed w x y hR 15 k hk, hcall 15 (by norm_num) (le_refl 15) k hk, hcool k hk⟩,
    fun t h1 h2 k hk => ⟨reads_formed w x y hR t k hk, hcall t h1 h2 k hk⟩⟩

/-! ## Stronger common records -/

/-- The inspection record with the blower reading at minute 15 added. -/
def inspRecB (w : Word) : Prop × Prop × Prop := (CallWhole w, CoolEnd w, BlowerEnd w)

theorem fail_blower_end : BlowerEnd wFail := fun _ hr => (fail_fields hr).2.2.2
theorem fire_blower_end : BlowerEnd wFire := fun _ hr => (fire_fields hr).2.2

/-- **The blower reading is common to both histories.** -/
theorem inspB_eq : inspRecB wFire = inspRecB wFail := by
  show (CallWhole wFire, CoolEnd wFire, BlowerEnd wFire) = (CallWhole wFail, CoolEnd wFail, BlowerEnd wFail)
  rw [eq_true fire_call, eq_true fire_cool_end, eq_true fire_blower_end, eq_true fail_call,
    eq_true fail_cool_end, eq_true fail_blower_end]

/-- **Adding the blower reading does not separate them.** -/
theorem inspB_conflates :
    Conflates (fun p : {w : Word // OffStart w} => p.1) inspRecB EverFired :=
  ⟨⟨wFire, fire_off⟩, ⟨wFail, fail_off⟩, fun h => fail_never (Eq.mp h fire_ever), inspB_eq⟩

/-- Every reading at every time of `[0, 15]` has the air cool: "it never got hot" over the whole interval. -/
def CoolWhole (w : Word) : Prop := OnWhole 0 15 (fun k : Pres => k.hot = false) w

theorem fail_cool_whole : CoolWhole wFail := fun _ _ _ _ hr => (fail_fields hr).2.2.1
theorem fire_cool_whole : CoolWhole wFire := fun _ _ _ _ hr => (fire_fields hr).2.1

/-- **The complete trace of the call, the blower and the air indication**: every (time, call, blower, air)
reading of the word. -/
def trace3 (w : Word) : Set (ℝ × Bool × Bool × Bool) :=
  {r | ∃ k, Reads w r.1 k ∧ r.2 = (k.call, k.blower, k.hot)}

/-- One half of the trace equality: a trace entry of one word whose readings all have the call on, the blower
on and the air cool is an entry of any lawful word with the same property. -/
theorem trace3_sub {w w' : Word} (hw : Lawful15 w) (hw' : Lawful15 w')
    (hf : ∀ t k, Reads w t k → k.call = true ∧ k.blower = true ∧ k.hot = false)
    (hf' : ∀ t k, Reads w' t k → k.call = true ∧ k.blower = true ∧ k.hot = false) :
    trace3 w ⊆ trace3 w' := by
  intro r hr
  obtain ⟨k, hk, e⟩ := hr
  obtain ⟨hc, x, y, hR⟩ := hw
  obtain ⟨h1, h2⟩ := (reads_in_span w 0 15 x y hR hc).2 r.1 k hk
  obtain ⟨k', hk'⟩ := lawful_covered (by norm_num : (0 : ℝ) ≠ 15) hw' h1 h2
  refine ⟨k', hk', ?_⟩
  obtain ⟨c, b, h⟩ := hf r.1 k hk
  obtain ⟨c', b', h'⟩ := hf' r.1 k' hk'
  rw [e, c, b, h, c', b', h']

theorem trace3_eq : trace3 wFire = trace3 wFail :=
  Set.Subset.antisymm
    (trace3_sub fire_lawful fail_lawful
      (fun _ _ hr => ⟨(fire_fields hr).1, (fire_fields hr).2.2, (fire_fields hr).2.1⟩)
      (fun _ _ hr => ⟨(fail_fields hr).1, (fail_fields hr).2.2.2, (fail_fields hr).2.2.1⟩))
    (trace3_sub fail_lawful fire_lawful
      (fun _ _ hr => ⟨(fail_fields hr).1, (fail_fields hr).2.2.2, (fail_fields hr).2.2.1⟩)
      (fun _ _ hr => ⟨(fire_fields hr).1, (fire_fields hr).2.2, (fire_fields hr).2.1⟩))

/-- **The complete trace of the call, the blower and the air at every time of the interval conflates the
pair.**  Not an endpoint sample: "it never got hot" over the whole interval is in this record. -/
theorem trace3_conflates :
    Conflates (fun p : {w : Word // OffStart w} => p.1) trace3 EverFired :=
  ⟨⟨wFire, fire_off⟩, ⟨wFail, fail_off⟩, fun h => fail_never (Eq.mp h fire_ever), trace3_eq⟩

/-- Every reading at minute 0, the call throughout, every reading at minute 15. -/
def endsRec (w : Word) : Set Pres × Prop × Set Pres :=
  ({k | Reads w 0 k}, CallWhole w, {k | Reads w 15 k})

theorem ends_eq : endsRec wFire = endsRec wFail := by
  have e0 : {k | Reads wFire 0 k} = {k | Reads wFail 0 k} :=
    Set.ext fun _ => fire_start.trans fail_start.symm
  have e15 : {k | Reads wFire 15 k} = {k | Reads wFail 15 k} :=
    Set.ext fun _ => fire_end.trans fail_end.symm
  have ec : CallWhole wFire = CallWhole wFail := (eq_true fire_call).trans (eq_true fail_call).symm
  show ({k | Reads wFire 0 k}, CallWhole wFire, {k | Reads wFire 15 k}) =
    ({k | Reads wFail 0 k}, CallWhole wFail, {k | Reads wFail 15 k})
  rw [e0, e15, ec]

/-- **Complete readings of every subject at both ends, with the call throughout, still conflate the pair.**
This rests on `shutdown_fail_same_end`. -/
theorem ends_conflates :
    Conflates (fun p : {w : Word // OffStart w} => p.1) endsRec EverFired :=
  ⟨⟨wFire, fire_off⟩, ⟨wFail, fail_off⟩, fun h => fail_never (Eq.mp h fire_ever), ends_eq⟩

/-- The declared effects on which `ends_conflates` rests: the operation that ends the firing and the operation
that ends the failed attempt have the same result. -/
theorem shutdown_fail_same_end : post Op.shutdown sR = post Op.failAttempt s1 := rfl

/-- The complete end reading does separate a history that fired and did not shut down. -/
theorem ends_separates_late : endsRec wLate ≠ endsRec wFail := by
  intro h
  have h15 : {k | Reads wLate 15 k} = {k | Reads wFail 15 k} :=
    congrArg (fun r : Set Pres × Prop × Set Pres => r.2.2) h
  have hm : sR ∈ {k | Reads wFail 15 k} := by
    rw [← h15]
    exact late_end.2 rfl
  exact absurd (fail_end.1 hm) (by decide)

/-! ## The other value of the air reading -/

/-- **From a cool start, a hot reading anywhere means the burner fired.**  The indication goes hot only by
`reach`, and `reach` needs the burner firing. -/
theorem fired_of_hot : ∀ (w : Word) (x y : Pres), OpRealizes fur Ev (id : Pres → Pres) w x y →
    x.hot = false → (∃ t k, Reads w t k ∧ k.hot = true) → Sometime On w
  | [], _, _, _, _, hh => by
    obtain ⟨_, _, hr, _⟩ := hh
    exact hr.elim
  | OpPiece.seg a b q :: ms, x, y, h, hx, hh => by
    obtain ⟨-, -, hq, h'⟩ := real_seg_inv h
    obtain ⟨t, k, hr, hk⟩ := hh
    rcases hr with ⟨h1, h2, e⟩ | hr
    · rw [← e, hq t h1 h2] at hk
      exact (bool_clash hx hk).elim
    · obtain ⟨t', k', hr', hk'⟩ := fired_of_hot ms x y h' hx ⟨t, k, hr, hk⟩
      exact ⟨t', k', Or.inr hr', hk'⟩
  | OpPiece.evt a o k₁ l₁ :: ms, x, y, h, hx, hh => by
    obtain ⟨hk₁, hE, h'⟩ := real_evt_inv h
    cases hl : l₁.hot
    · obtain ⟨t, k, hr, hk⟩ := hh
      rcases hr with ⟨-, e | e⟩ | hr
      · rw [e, hk₁] at hk
        exact (bool_clash hx hk).elim
      · rw [e] at hk
        exact (bool_clash hl hk).elim
      · obtain ⟨t', k', hr', hk'⟩ := fired_of_hot ms l₁ y h' hl ⟨t, k, hr, hk⟩
        exact ⟨t', k', Or.inr hr', hk'⟩
    · have hb : x.burner = true := (hot_only_by_reach hE hx hl).2
      exact ⟨a, x, Or.inl ⟨rfl, Or.inl hk₁.symm⟩, hb⟩

/-- Some reading at minute 15 has the air hot. -/
def HotEnd (w : Word) : Prop := ∃ k, Reads w 15 k ∧ k.hot = true

/-- **`HotEnd` is the other value of the record component `CoolEnd`.** -/
theorem hotEnd_iff_not_coolEnd {w : Word} : HotEnd w ↔ ¬ CoolEnd w := by
  constructor
  · intro h hc
    obtain ⟨k, hr, hk⟩ := h
    exact bool_clash (hc k hr) hk
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro k hr
    cases hk : k.hot
    · rfl
    · exact (hn ⟨k, hr, hk⟩).elim

theorem hot_ever : EverFired wHot := ⟨15, sH, hot_end_read, rfl⟩

/-- **On burner-off, air-cool starts: a hot reading at minute 15 entails that the burner fired.**  The status
is `Entailed`: such a history exists (`wHot`) and every one of them fired. -/
theorem offCool_hot_entails : Entailed (OffCool ⊓ HotEnd) EverFired := by
  refine ⟨⟨wHot, ⟨hot_offCool, ⟨sH, hot_end_read, rfl⟩⟩⟩, fun w hw => ?_⟩
  obtain ⟨⟨-, x, y, -, hx, hR⟩, k, hr, hk⟩ := hw
  exact fired_of_hot w x y hR hx ⟨15, k, hr, hk⟩

/-- **On the SAME family: a cool reading at minute 15 leaves it mixed.** -/
theorem offCool_cool_mixed : MixedAnswers (OffCool ⊓ CoolEnd) EverFired :=
  ⟨⟨wFire, ⟨fire_offCool, fire_cool_end⟩, fire_ever⟩, ⟨wFail, ⟨fail_offCool, fail_cool_end⟩, fail_never⟩⟩

theorem hotIdle_never : ¬ EverFired wHotIdle := by
  intro h
  obtain ⟨t, k, hr, hk⟩ := h
  rcases reads_hotIdle.1 hr with ⟨-, -, e⟩ | h
  · rw [← e] at hk
    exact bool_clash (rfl : sHotIdle.burner = false) hk
  · exact h.elim

/-- **The cool start is needed.**  On burner-off starts alone a hot reading at minute 15 leaves the question
mixed: the air may have been hot from the start. -/
theorem hot_mixed_on_offStart : MixedAnswers (OffStart ⊓ HotEnd) EverFired :=
  ⟨⟨wHot, ⟨hot_off, ⟨sH, hot_end_read, rfl⟩⟩, hot_ever⟩,
    ⟨wHotIdle, ⟨hotIdle_off, ⟨sHotIdle, reads_hotIdle.2 (Or.inl ⟨by norm_num, le_refl 15, rfl⟩), rfl⟩⟩,
      hotIdle_never⟩⟩

theorem insp_hotFell : inspRec wHotFell = commonRec :=
  inspRec_iff.2 ⟨fun _ _ _ _ hr => hotFell_call_on hr, fun k hr => by
    rw [hotFell_end hr]
    exact (rfl : sL.hot = false)⟩

/-- **"Cool at minute 15" is not "it never got hot".**  `wHotFell` has the common inspection record, fired, and
read hot at minute 3.  This is a second route to a cool endpoint after firing (`reach` then `fall`); it does not
use the absence of a warm-up bound. -/
theorem cool_end_not_never_hot :
    OffStart wHotFell ∧ inspRec wHotFell = commonRec ∧ EverFired wHotFell ∧ ¬ CoolWhole wHotFell :=
  ⟨hotFell_off, insp_hotFell, ⟨2, sR, hotFell_reads.2, rfl⟩,
    fun h => bool_clash (h 3 (by norm_num) (by norm_num) sH hotFell_reads.1) rfl⟩

/-! ## The true ignition times of a word -/

/-- **The ignition times of the word**: the times of its `ignite` operations, in order.  This is the true list,
read from the word itself.  It is not an observation. -/
def igLog : Word → List ℝ
  | [] => []
  | OpPiece.seg _ _ _ :: ms => igLog ms
  | OpPiece.evt a o _ _ :: ms => if o = Op.ignite then a :: igLog ms else igLog ms

theorem igLog_evt {a : ℝ} {o : Op} {k l : Pres} {ms : Word} :
    igLog (OpPiece.evt a o k l :: ms) = if o = Op.ignite then a :: igLog ms else igLog ms := rfl

theorem igLog_ignite {a : ℝ} {k l : Pres} {ms : Word} :
    igLog (OpPiece.evt a Op.ignite k l :: ms) = a :: igLog ms := by
  rw [igLog_evt, ite_eq_left rfl]

theorem igLog_other {a : ℝ} {o : Op} {k l : Pres} {ms : Word} (ho : o ≠ Op.ignite) :
    igLog (OpPiece.evt a o k l :: ms) = igLog ms := by
  rw [igLog_evt, ite_eq_right ho]

/-- **The ignition times are exactly the `ignite` entries of the inherited typed-operation skeleton.** -/
theorem mem_igLog : ∀ (w : Word) (t : ℝ), t ∈ igLog w ↔ (t, Op.ignite) ∈ opsOf w
  | [], _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | OpPiece.seg _ _ _ :: ms, t => mem_igLog ms t
  | OpPiece.evt a o k l :: ms, t => by
    have ih := mem_igLog ms t
    by_cases ho : o = Op.ignite
    · rw [ho, igLog_ignite]
      constructor
      · intro h
        rcases List.mem_cons.1 h with e | h
        · rw [e]
          exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih.1 h))
      · intro h
        rcases List.mem_cons.1 h with e | h
        · have e' : t = a := congrArg Prod.fst e
          rw [e']
          exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih.2 h))
    · rw [igLog_other ho]
      constructor
      · intro h
        exact List.mem_cons.2 (Or.inr (ih.1 h))
      · intro h
        rcases List.mem_cons.1 h with e | h
        · have e' : Op.ignite = o := congrArg Prod.snd e
          exact absurd e'.symm ho
        · exact ih.2 h

theorem igLog_fail : igLog wFail = [] := rfl
theorem igLog_fire : igLog wFire = [2] := rfl
theorem igLog_flash : igLog wFlash = [2] := rfl
theorem igLog_through : igLog wThrough = [] := rfl

/-! ## The model theorem: ignitions and firing -/

/-- **No ignition and the burner off at the start: no reading has the burner firing.** -/
theorem never_on_of_log_nil : ∀ (w : Word) (x y : Pres), OpRealizes fur Ev (id : Pres → Pres) w x y →
    x.burner = false → igLog w = [] → ∀ (t : ℝ) (k : Pres), Reads w t k → k.burner = false
  | [], _, _, _, _, _ => fun _ _ h => h.elim
  | OpPiece.seg a b q :: ms, x, y, h, hx, hl => by
    intro t k hr
    obtain ⟨-, -, hq, h'⟩ := real_seg_inv h
    rcases hr with ⟨h1, h2, e⟩ | hr
    · rw [← e, hq t h1 h2]
      exact hx
    · exact never_on_of_log_nil ms x y h' hx hl t k hr
  | OpPiece.evt a o k₁ l₁ :: ms, x, y, h, hx, hl => by
    intro t k hr
    obtain ⟨hk, hE, h'⟩ := real_evt_inv h
    have ho : o ≠ Op.ignite := by
      intro ho
      rw [ho, igLog_ignite] at hl
      exact absurd hl (List.cons_ne_nil _ _)
    have hl' : igLog ms = [] := by
      rw [igLog_other ho] at hl
      exact hl
    have hl₁ : l₁.burner = false := by
      rw [hE.2.2]
      exact post_burner_off ho hx
    rcases hr with ⟨-, e | e⟩ | hr
    · rw [e, hk]
      exact hx
    · rw [e]
      exact hl₁
    · exact never_on_of_log_nil ms l₁ y h' hl₁ hl' t k hr

/-- **An ignition: the burner fired**, in the some-side sense.  The reading is the after-readout of the
`ignite` operation. -/
theorem fired_of_log : ∀ (w : Word) (x y : Pres), OpRealizes fur Ev (id : Pres → Pres) w x y →
    igLog w ≠ [] → Sometime On w
  | [], _, _, _, hl => absurd rfl hl
  | OpPiece.seg a b q :: ms, x, y, h, hl => by
    obtain ⟨-, -, -, h'⟩ := real_seg_inv h
    obtain ⟨t, k, hr, hk⟩ := fired_of_log ms x y h' hl
    exact ⟨t, k, Or.inr hr, hk⟩
  | OpPiece.evt a o k₁ l₁ :: ms, x, y, h, hl => by
    obtain ⟨-, hE, h'⟩ := real_evt_inv h
    by_cases ho : o = Op.ignite
    · rw [ho] at hE
      exact ⟨a, l₁, Or.inl ⟨rfl, Or.inr rfl⟩, (ignite_starts hE).2⟩
    · have hl' : igLog ms ≠ [] := by
        rw [igLog_other ho] at hl
        exact hl
      obtain ⟨t, k, hr, hk⟩ := fired_of_log ms l₁ y h' hl'
      exact ⟨t, k, Or.inr hr, hk⟩

/-- A firing comes from the start or from an ignition. -/
theorem start_or_log {w : Word} {x y : Pres} (h : OpRealizes fur Ev (id : Pres → Pres) w x y)
    (he : Sometime On w) : x.burner = true ∨ igLog w ≠ [] := by
  by_cases hb : x.burner = true
  · exact Or.inl hb
  · refine Or.inr (fun hl => ?_)
    have hb' : x.burner = false := by
      cases hx : x.burner
      · rfl
      · exact absurd hx hb
    obtain ⟨t, k, hr, hk⟩ := he
    exact bool_clash (never_on_of_log_nil w x y h hb' hl t k hr) hk

/-- **The model theorem.**  On histories that start with the burner off, the burner fired at some time (some
side) exactly when the word has an ignition. -/
theorem ever_iff_log {w : Word} (hw : OffStart w) : EverFired w ↔ igLog w ≠ [] := by
  obtain ⟨-, x, y, hx, hR⟩ := hw
  constructor
  · intro he
    rcases start_or_log hR he with hb | hl
    · exact (bool_clash hx hb).elim
    · exact hl
  · exact fired_of_log w x y hR

/-! ## A supplied log and its observation contract -/

/-- **Sound**: every entry of the supplied log is a true ignition time of the history. -/
def LogSound (L : List ℝ) (w : Word) : Prop := ∀ t, t ∈ L → t ∈ igLog w

/-- **Complete**: every true ignition time of the history is an entry of the supplied log. -/
def LogComplete (L : List ℝ) (w : Word) : Prop := ∀ t, t ∈ igLog w → t ∈ L

/-- **A sound log with an entry establishes a firing**, on any lawful history.  Neither completeness nor a
start premise is used.  (Hypothesis weakened from a burner-off start after the delta check of the separated
review, `REVIEW_DYN12_A_DELTA`, finding V4.) -/
theorem sound_gives_presence {w : Word} {L : List ℝ} (hw : Lawful15 w) (hs : LogSound L w) (hL : L ≠ []) :
    EverFired w := by
  obtain ⟨-, x, y, hR⟩ := hw
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
  exact fired_of_log w x y hR (List.ne_nil_of_mem (hs t ht))

/-- **A complete log with no entry establishes that the burner never fired**, on a burner-off-start history.
Soundness is not used.  The start premise is needed (`log_conflates_lawful`). -/
theorem complete_gives_absence {w : Word} {L : List ℝ} (hw : OffStart w) (hc : LogComplete L w)
    (hL : L = []) : ¬ EverFired w := by
  intro he
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ ((ever_iff_log hw).1 he)
  have hm : t ∈ L := hc t ht
  rw [hL] at hm
  cases hm

/-- **The detection contract.**  On a burner-off-start history, a sound and complete supplied log is nonempty
exactly when the burner ever fired. -/
theorem log_contract {w : Word} {L : List ℝ} (hw : OffStart w) (hs : LogSound L w) (hc : LogComplete L w) :
    EverFired w ↔ L ≠ [] :=
  ⟨fun he hL => complete_gives_absence hw hc hL he, sound_gives_presence (offStart_lawful hw) hs⟩

/-- An observed case: a history together with a supplied log. -/
abbrev Obs : Type := Word × List ℝ

/-- Observed cases under the full contract: burner-off start, sound and complete log. -/
def ObsContract (p : Obs) : Prop := OffStart p.1 ∧ LogSound p.2 p.1 ∧ LogComplete p.2 p.1

/-- **Answer key under the contract**: "ever fired" is "the supplied log is not empty". -/
theorem obs_hasAnswerKey :
    Cascade.AnswerKey.HasAnswerKey (fun p : {p : Obs // ObsContract p} => p.1) (fun p : Obs => p.2)
      (fun p : Obs => EverFired p.1) :=
  ⟨fun L => L ≠ [], fun p => propext (log_contract p.2.1 p.2.2.1 p.2.2.2)⟩

/-- **Under the contract the supplied log determines whether the burner ever fired.** -/
theorem obs_determines :
    Determines (fun p : {p : Obs // ObsContract p} => p.1) (fun p : Obs => p.2)
      (fun p : Obs => EverFired p.1) :=
  Cascade.AnswerKey.determines_of_hasAnswerKey _ _ _ obs_hasAnswerKey

/-- The contract is satisfiable on both sides of the question: each commissioned history with its true log. -/
theorem obs_cases : ObsContract (wFire, [2]) ∧ ObsContract (wFail, []) :=
  ⟨⟨fire_off, fun _ h => h, fun _ h => h⟩, ⟨fail_off, fun _ h => h, fun _ h => h⟩⟩

/-- **Soundness alone does not determine.**  The empty log is sound for both histories. -/
theorem sound_only_conflates :
    Conflates (fun p : {p : Obs // OffStart p.1 ∧ LogSound p.2 p.1} => p.1) (fun p : Obs => p.2)
      (fun p : Obs => EverFired p.1) :=
  ⟨⟨(wFire, []), fire_off, fun _ h => by cases h⟩, ⟨(wFail, []), fail_off, fun _ h => by cases h⟩,
    fun h => fail_never (Eq.mp h fire_ever), rfl⟩

/-- **Completeness alone does not determine.**  The log `[2]` is complete for both histories. -/
theorem complete_only_conflates :
    Conflates (fun p : {p : Obs // OffStart p.1 ∧ LogComplete p.2 p.1} => p.1) (fun p : Obs => p.2)
      (fun p : Obs => EverFired p.1) :=
  ⟨⟨(wFire, [2]), fire_off, fun _ h => h⟩, ⟨(wFail, [2]), fail_off, fun _ h => by cases h⟩,
    fun h => fail_never (Eq.mp h fire_ever), rfl⟩

/-- The true ignition times determine "ever fired" on burner-off starts.  (The case `L = igLog w` of the
contract, where soundness and completeness hold by definition.) -/
theorem log_determines :
    Determines (fun p : {w : Word // OffStart w} => p.1) igLog EverFired :=
  Cascade.AnswerKey.determines_of_hasAnswerKey _ _ _
    ⟨fun l => l ≠ [], fun p => propext (ever_iff_log p.2)⟩

/-- **Without the start premise the ignition times alone do not determine it.**  `wThrough` fired throughout
and has no ignition in the interval. -/
theorem log_conflates_lawful :
    Conflates (fun p : {w : Word // Lawful15 w} => p.1) igLog EverFired :=
  ⟨⟨wThrough, through_lawful⟩, ⟨wFail, fail_lawful⟩, fun h => fail_never (Eq.mp h through_ever),
    igLog_through.trans igLog_fail.symm⟩

/-- The burner reading at minute 0 together with the ignition times. -/
def startLog (w : Word) : Prop × List ℝ := (SomeAt On w 0, igLog w)

/-- Without a start premise: fired iff firing is read at minute 0 or the word has an ignition. -/
theorem ever_iff_startLog {w : Word} (hw : Lawful15 w) : EverFired w ↔ SomeAt On w 0 ∨ igLog w ≠ [] := by
  obtain ⟨hc, x, y, hR⟩ := hw
  constructor
  · intro he
    rcases start_or_log hR he with hb | hl
    · exact Or.inl ⟨x, lawful_start_read (by norm_num : (0 : ℝ) ≠ 15) hc hR, hb⟩
    · exact Or.inr hl
  · intro h
    rcases h with h | h
    · exact ⟨0, h⟩
    · exact fired_of_log w x y hR h

/-- **On all lawful histories, the start reading with the ignition times determines "ever fired".** -/
theorem startLog_determines :
    Determines (fun p : {w : Word // Lawful15 w} => p.1) startLog EverFired :=
  Cascade.AnswerKey.determines_of_hasAnswerKey _ _ _
    ⟨fun r => r.1 ∨ r.2 ≠ [], fun p => propext (ever_iff_startLog p.2)⟩

/-- **The ignition times do not settle duration.**  `wFire` and `wFlash` have the same ignition times; one
fired over a positive span and the other did not. -/
theorem log_conflates_span :
    Conflates (fun p : {w : Word // OffStart w} => p.1) igLog FiredSpan :=
  ⟨⟨wFire, fire_off⟩, ⟨wFlash, flash_off⟩, fun h => flash_not_span (Eq.mp h fire_firedSpan),
    igLog_fire.trans igLog_flash.symm⟩

/-- A supplied log under the full contract does not settle duration either. -/
theorem obs_conflates_span :
    Conflates (fun p : {p : Obs // ObsContract p} => p.1) (fun p : Obs => p.2)
      (fun p : Obs => FiredSpan p.1) :=
  ⟨⟨(wFire, [2]), obs_cases.1⟩, ⟨(wFlash, [2]), flash_off, fun _ h => h, fun _ h => h⟩,
    fun h => flash_not_span (Eq.mp h fire_firedSpan), rfl⟩

/-- A record that stores the answer determines it on every family, with no contract.  This is a recorded
answer, not a measurement. -/
theorem answer_record_determines {I : Type} (ι : I → Word) : Determines ι EverFired EverFired :=
  fun _ _ h => h

end

end ASIInterp.Dynamics.Furnace
