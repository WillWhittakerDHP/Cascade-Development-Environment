import ASIDyn.Dynamics14.Math.Observe
import ASIDyn.Dynamics13.Interp.Basin

/-!
# ASIDyn.Dynamics14.Interp.Basin — the declared basin read through selectors: event sides, and a floor

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 interpretation.  The model, its laws and its witnesses are those of the provisional
`ASIDyn.Dynamics13.Interp.Basin`, unchanged: presents `{cap, mode, level}`, operations `openOutlet`, `closeOutlet`,
`dump`, the SUPPLIED rate bound on the level, level-keeping switches.  Nothing here is a claim about a physical
basin; every statement is about the declared family.

## Channels and key

`chan`: subject `level` reads a real number, subject `outlet` reads a `Mode`.  The retained key is `lvl`, the
level alone.  The level channel factors through it; the outlet channel does not.

## 1. A dump at time zero (`dumpAtZero`, `basin 2 true`)

| selector | readings | declaration |
|---|---|---|
| level, `before 0` (just before the first operation) | `10` | `dumpAtZero_before` |
| level, `after 0` | `0` | `dumpAtZero_after` |
| level, `at 0` (any present visited at time `0`) | `10` and `0`, no other | `dumpAtZero_at_zero` |
| level, `first` | `10`, no other | `dumpAtZero_first` |

The retained level record shows exactly the same through each of these windows (`dumpAtZero_sees_at_zero`,
`dumpAtZero_sees_before`, `dumpAtZero_sees_after`, `dumpAtZero_sees_first`; all by the generic
`sees_level_iff`).  So the side-specific readings ARE recovered from the retained word at the level key; what
distinguishes them is the window, which the observer must name.

**A report of `0` at time `0` cannot by itself serve as the first-present reading**
(`zero_at_zero_first_mixed`): on the record "some present visited at time `0` has level `0`" the question "the
first present has level `0`" is mixed.  `dumpAtZero` starts at `10`; the held case at `0` starts at `0`.
`first_determined_by_paired_side`: a side-specific report does serve, once it is paired: on the record "the level
before occurrence `0` is `10`" and "the exact log is `dump` at time `0`" the first present has level `10`,
determined true.  `at_zero_is_a_side`: on every case with that log, a level reading at time `0` is the reading of
one of the two sides of the dump.

## 2. A switch that keeps the level, and the varying segment (`witness d`)

At the opening instant `1` the level channel has ONE reading, `10` (`witness_level_at_one`), and the outlet
channel has TWO, `closed` and `opened` (`witness_outlet_at_one`).  Side-specific: `closed` before, `opened` after,
level `10` on both sides (`witness_open_sides`).  Inside the opened segment the level varies: `8` at time `2`
(`witness_level_at_two`).  `one_reading_off_stamps`: on every case for which the log of the witness is complete,
at every time other than `1` and `3` each channel has at most one reading; a complete log shows where a side may
have to be named.

**A subject outside the key is not recovered here** (`outlet_hidden_at_level_key`,
`outlet_mixed_on_level_record`): two cases of the model with the same retained level RECORD, one closed and one
opened.

## 3. The floor of `2` over four time units from level `10`, rate bound `2`

Record `firstTen`: the first present has level `10`.  Question `floorTwo`: every level read during `[0, 4]` is at
least `2`.  The window `span 0 4` is occupied on every case (`span_occupied`), so no finding below is vacuous.

| model | record | finding for `floorTwo` | declaration |
|---|---|---|---|
| `basin 2 false` | `firstTen` | determined true | `floorTwo_determined` |
| `basin 2 true` | `firstTen` | mixed | `floor_mixed_with_dump` |
| `basin 2 true` | `firstTen`, and every operation that occurred is `openOutlet` at `1` or `closeOutlet` at `3` (`logComplete`: completeness only; a case with no operation at all satisfies it) | determined true | `floor_restored_by_complete_log` |
| `basin 2 true` | `firstTen`, and the exact log is those two entries | determined true | `floor_restored_by_log` |
| `basin 2 true` | `firstTen`, and those two entries occurred (`logged`: soundness only) | mixed | `floor_not_restored_by_sound_log` |

The first row is the Dynamics13 finding `floor_determined` with its record and question written as selectors
(`firstTen_iff`, `floorTwo_iff`); it could be obtained from that declaration in three lines (separated review,
probe `P07`).  Here it is derived again through the generic `determinedTrue_throughout_of_maintains` (Dynamics13
`Hist.maintains` inside) with the Dynamics13 bracket `Within` as invariant, to show the rule in use; the two
restored rows go through `determinedTrue_throughout_of_maintains_except` with `dump` as the named exception
(`floor_of_no_dump`).  The rate law and the event law stay explicit: the segment premise is `within_seg` (from the
supplied rate bound), the event premise is `levelPreserved_false`, respectively `level_eq_of_not_dump`.

On the retained level word (`floor_on_retained_word`): for every case of `basin 2 false` whose first level is
`10`, the word is occupied at every time of `[0, 4]` and every reading there is `≥ 2`.  Occupancy is stated; the
all-read alone would also hold of a word that reads nothing.  `stopLevel_iff_last`: the Dynamics13 stop probe is
the `last` window of the level channel.

## 4. Whole words at a key that is not surjective

`gauge x := some x.level` is the level with a reading type that also has a "no reading" value which no present
produces.  `gaugeWord` reads `some 10` on `[0, 4]` and `none` after.  It is realized and time-chained
(`gaugeWord_realized`), it has the readings of the held case's retained word (`gaugeWord_tracked`), it is the
retained word of no history (`gaugeWord_not_a_word`), and it is attainable without being a retained future of an
actual history (`gauge_attain_strict`).  `gauge_class_not_closed`: for the class containing only that word the
attainable set has a member and the set of retained futures is empty, so the two sets are not equal "up to
tracking" on an arbitrary class.  At the level key itself, which is surjective, the two sets are equal for every
class (`level_attain_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics14.Basin

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Dynamics.RecordBridge ASIMath.Inquiry
open ASIInterp.Dynamics13.Basin

noncomputable section

/-! ## Channels and key -/

/-- What is read. -/
inductive Subject : Type
  | level
  | outlet
  deriving DecidableEq

/-- The value type of each subject. -/
abbrev Val : Subject → Type
  | Subject.level => ℝ
  | Subject.outlet => Mode

/-- The readout of each subject. -/
abbrev read : (sub : Subject) → Pres → Val sub
  | Subject.level, x => x.level
  | Subject.outlet, x => x.mode

/-- **The channels of the basin.** -/
abbrev chan : Channels Subject Pres := ⟨Val, read⟩

/-- The level through a window. -/
abbrev levelAt (w : Window ℝ) : Selector Subject ℝ := ⟨Subject.level, w⟩

/-- The outlet mode through a window. -/
abbrev outletAt (w : Window ℝ) : Selector Subject ℝ := ⟨Subject.outlet, w⟩

/-- **The retained key**: the level alone. -/
def lvl (x : Pres) : ℝ := x.level

/-- The level channel factors through the key. -/
theorem level_factors (w : Window ℝ) (v : Pres) : chan.read (levelAt w).subject v = id (lvl v) := rfl

/-- **The retained level record shows exactly the level readings**, through every window, on every case. -/
theorem sees_level_iff {ρ : ℝ} {d : Bool} (h : Case ρ d) (w : Window ℝ) (k : ℝ) :
    (h.hist.retained lvl).Sees w k ↔ h.Reading chan (levelAt w) k :=
  Hist.sees_retained_iff lvl h.hist w k

/-- The level key is surjective. -/
theorem lvl_surjective : ∀ k : ℝ, ∃ v : Pres, lvl v = k := fun k => ⟨⟨0, Mode.closed, k⟩, rfl⟩

/-! ## 1. A dump at time zero -/

/-- The presents `dumpAtZero` visits: `c10` at `0` (before the dump), `c0` on `[0, 4]`. -/
theorem dumpAtZero_visits_iff (t : ℝ) (v : Pres) :
    dumpAtZero.hist.Visits t v ↔ (t = 0 ∧ v = c10) ∨ (0 ≤ t ∧ t ≤ 4 ∧ v = c0) ∨ (t = 4 ∧ v = c0) :=
  Iff.rfl

/-- The one occurrence of `dumpAtZero`: `dump` at `0`, from `c10` to `c0`. -/
theorem dumpAtZero_stepList : dumpAtZero.hist.stepList = [⟨0, BOp.dump, c10, c0⟩] := rfl

/-- **Before the dump** the level reads `10`. -/
theorem dumpAtZero_before (r : ℝ) : dumpAtZero.Reading chan (levelAt (Window.before 0)) r ↔ r = 10 := by
  constructor
  · rintro ⟨v, ⟨st, hst, hv⟩, e⟩
    rw [dumpAtZero_stepList] at hst
    have hst' : st = ⟨0, BOp.dump, c10, c0⟩ := (Option.some.inj hst).symm
    rw [hv, hst'] at e
    exact e.symm
  · intro e
    exact ⟨c10, ⟨⟨0, BOp.dump, c10, c0⟩, rfl, rfl⟩, e.symm⟩

/-- **After the dump** the level reads `0`. -/
theorem dumpAtZero_after (r : ℝ) : dumpAtZero.Reading chan (levelAt (Window.after 0)) r ↔ r = 0 := by
  constructor
  · rintro ⟨v, ⟨st, hst, hv⟩, e⟩
    rw [dumpAtZero_stepList] at hst
    have hst' : st = ⟨0, BOp.dump, c10, c0⟩ := (Option.some.inj hst).symm
    rw [hv, hst'] at e
    exact e.symm
  · intro e
    exact ⟨c0, ⟨⟨0, BOp.dump, c10, c0⟩, rfl, rfl⟩, e.symm⟩

/-- **A sample at time `0` can come from either side**: the level readings at time `0` are `10` and `0`, and no
other. -/
theorem dumpAtZero_at_zero (r : ℝ) : dumpAtZero.Reading chan (levelAt (Window.at 0)) r ↔ r = 10 ∨ r = 0 := by
  constructor
  · rintro ⟨v, hv, e⟩
    rcases (dumpAtZero_visits_iff 0 v).1 hv with ⟨-, hv⟩ | ⟨-, -, hv⟩ | ⟨-, hv⟩
    · rw [hv] at e
      exact Or.inl e.symm
    · rw [hv] at e
      exact Or.inr e.symm
    · rw [hv] at e
      exact Or.inr e.symm
  · rintro (e | e)
    · exact ⟨c10, (dumpAtZero_visits_iff 0 c10).2 (Or.inl ⟨rfl, rfl⟩), e.symm⟩
    · exact ⟨c0, (dumpAtZero_visits_iff 0 c0).2 (Or.inr (Or.inl ⟨le_refl 0, by norm_num, rfl⟩)), e.symm⟩

/-- **The first present** reads `10` and nothing else. -/
theorem dumpAtZero_first (r : ℝ) : dumpAtZero.Reading chan (levelAt Window.first) r ↔ r = 10 := by
  constructor
  · rintro ⟨v, hv, e⟩
    have hv' : v = c10 := hv
    rw [hv'] at e
    exact e.symm
  · intro e
    exact ⟨c10, rfl, e.symm⟩

/-- The same four statements for the retained level record. -/
theorem dumpAtZero_sees_at_zero (k : ℝ) : (dumpAtZero.hist.retained lvl).Sees (Window.at 0) k ↔ k = 10 ∨ k = 0 :=
  (sees_level_iff dumpAtZero (Window.at 0) k).trans (dumpAtZero_at_zero k)

theorem dumpAtZero_sees_before (k : ℝ) : (dumpAtZero.hist.retained lvl).Sees (Window.before 0) k ↔ k = 10 :=
  (sees_level_iff dumpAtZero (Window.before 0) k).trans (dumpAtZero_before k)

theorem dumpAtZero_sees_after (k : ℝ) : (dumpAtZero.hist.retained lvl).Sees (Window.after 0) k ↔ k = 0 :=
  (sees_level_iff dumpAtZero (Window.after 0) k).trans (dumpAtZero_after k)

theorem dumpAtZero_sees_first (k : ℝ) : (dumpAtZero.hist.retained lvl).Sees Window.first k ↔ k = 10 :=
  (sees_level_iff dumpAtZero Window.first k).trans (dumpAtZero_first k)

/-- The Dynamics12 form on the retained level word: at time `0` the word reads `10` and `0`. -/
theorem dumpAtZero_word_reads_zero (k : ℝ) : Reads (dumpAtZero.hist.word lvl) 0 k ↔ k = 10 ∨ k = 0 := by
  rw [Hist.reads_word_iff lvl dumpAtZero.hist (List.cons_ne_nil _ _) 0 k]
  exact dumpAtZero_at_zero k

/-- The case that holds the closed, empty present over `[0, 4]`. -/
def emptyHeld : Case 2 true := holdCase 2 true (by norm_num) c0 c0_formed

theorem emptyHeld_at_zero : HistCase.reports chan (levelAt (Window.at 0)) (0 : ℝ) emptyHeld :=
  ⟨c0, Hist.visits_start emptyHeld.hist, rfl⟩

theorem emptyHeld_first : HistCase.reports chan (levelAt Window.first) (0 : ℝ) emptyHeld := ⟨c0, rfl, rfl⟩

theorem dumpAtZero_reports_zero : HistCase.reports chan (levelAt (Window.at 0)) (0 : ℝ) dumpAtZero :=
  (dumpAtZero_at_zero 0).2 (Or.inr rfl)

theorem dumpAtZero_first_not_zero : ¬ HistCase.reports chan (levelAt Window.first) (0 : ℝ) dumpAtZero := fun h =>
  absurd ((dumpAtZero_first 0).1 h) (by norm_num)

/-- **A report of `0` at time `0` cannot by itself serve as the first-present reading.**  In `basin 2 true`, on the
record "some present visited at time `0` has level `0`", the question "the first present has level `0`" is
mixed. -/
theorem zero_at_zero_first_mixed :
    Mixed (histModel (basin 2 true) (BEv true) 0 4) (HistCase.reports chan (levelAt (Window.at 0)) (0 : ℝ))
      (HistCase.reports chan (levelAt Window.first) (0 : ℝ)) :=
  Mixed.intro emptyHeld dumpAtZero trivial emptyHeld_at_zero emptyHeld_first trivial dumpAtZero_reports_zero
    dumpAtZero_first_not_zero

/-- On a case whose exact log is `dump` at time `0`, the first occurrence is stamped at the start time. -/
theorem dumpLog_first_step (h : Case 2 true) (hl : HistCase.log [((0 : ℝ), BOp.dump)] h) :
    ∃ st, h.hist.stepList[0]? = some st ∧ st.time = 0 := by
  obtain ⟨st, hst, e⟩ := Hist.step_of_log h.hist hl (n := 0) (by decide)
  exact ⟨st, hst, congrArg Prod.fst e⟩

/-- **A side-specific report, paired by the exact log, does serve as the first-present reading.**  On the
record "the level before occurrence `0` is `10`" and "the exact log is `dump` at time `0`", the first present
has level `10`: determined true.  The pairing premise (the first occurrence is stamped at the start time) comes
from the log; the generic step is `HistCase.before_zero_iff_first`. -/
theorem first_determined_by_paired_side :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4)
      ((HistCase.reports chan (levelAt (Window.before 0)) (10 : ℝ)).and (HistCase.log [((0 : ℝ), BOp.dump)]))
      (HistCase.reports chan (levelAt Window.first) (10 : ℝ)) :=
  DeterminedTrue.intro dumpAtZero trivial ⟨(dumpAtZero_before 10).2 rfl, rfl⟩ fun h _ hh => by
    obtain ⟨st, hst, ht⟩ := dumpLog_first_step h hh.2
    exact (HistCase.before_zero_iff_first chan hst ht Subject.level (10 : ℝ)).1 hh.1

/-- **On every case with that exact log, a level reading at time `0` is the reading of one of the two sides
of the dump.**  Which side, the reading does not say (`dumpAtZero_at_zero`). -/
theorem at_zero_is_a_side (h : Case 2 true) (hl : HistCase.log [((0 : ℝ), BOp.dump)] h) (r : ℝ)
    (hr : h.Reading chan (levelAt (Window.at 0)) r) :
    h.Reading chan (levelAt (Window.before 0)) r ∨ h.Reading chan (levelAt (Window.after 0)) r := by
  obtain ⟨st, hst, ht⟩ := dumpLog_first_step h hl
  obtain ⟨n, st', hn, -, hside⟩ :=
    HistCase.reading_at_stamp_is_side chan (h := h) ⟨st, Hist.mem_of_getElem? h.hist hst, ht⟩ Subject.level hr
  have hlt : n < h.hist.stepList.length := (List.getElem?_eq_some_iff.1 hn).1
  rw [Hist.stepList_length, show h.hist.ops = [((0 : ℝ), BOp.dump)] from hl] at hlt
  have hn0 : n = 0 := Nat.lt_one_iff.1 hlt
  rw [hn0] at hside
  exact hside

/-- The Dynamics13 start probe is the `first` window of the level channel. -/
theorem startLevel_iff_first {ρ : ℝ} {d : Bool} (r : ℝ) (h : Case ρ d) :
    startLevel r h ↔ HistCase.reports chan (levelAt Window.first) r h :=
  HistCase.startProbe_reports_iff chan Subject.level r h

/-- A side exists because the exact log says so: on `dumpAtZero`, whose exact log is `[(0, dump)]`, both
sides of occurrence `0` exist, and occurrence `0` is `dump` at time `0`. -/
theorem dumpAtZero_side_exists :
    HistCase.occupies (Window.before 0) dumpAtZero ∧ HistCase.occupies (Window.after 0) dumpAtZero ∧
      ∃ st, dumpAtZero.hist.stepList[0]? = some st ∧ st.stamp = ((0 : ℝ), BOp.dump) :=
  HistCase.occupies_before_of_log (l := [((0 : ℝ), BOp.dump)]) (h := dumpAtZero) rfl (by decide)

/-- There is no second occurrence to read a side of. -/
theorem dumpAtZero_no_second_side : ¬ HistCase.occupies (Window.before 1) dumpAtZero := fun h =>
  absurd ((HistCase.occupies_before_iff dumpAtZero 1).1 h) (by decide)

/-! ## 2. A switch that keeps the level, and the varying segment -/

/-- The presents the Dynamics13 witness visits. -/
theorem witness_visits_iff (d : Bool) (t : ℝ) (v : Pres) :
    (witness d).hist.Visits t v ↔
      (0 ≤ t ∧ t ≤ 1 ∧ v = c10) ∨ (t = 1 ∧ v = c10) ∨ (1 ≤ t ∧ t ≤ 3 ∧ v = openRamp t) ∨
        (t = 3 ∧ v = openRamp 3) ∨ (3 ≤ t ∧ t ≤ 4 ∧ v = c6) ∨ (t = 4 ∧ v = c6) :=
  Iff.rfl

/-- **At the opening instant the level has one reading.** -/
theorem witness_level_at_one (d : Bool) (r : ℝ) :
    (witness d).Reading chan (levelAt (Window.at 1)) r ↔ r = 10 := by
  constructor
  · rintro ⟨v, hv, e⟩
    rcases (witness_visits_iff d 1 v).1 hv with ⟨-, -, hv⟩ | ⟨-, hv⟩ | ⟨-, -, hv⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩
    · rw [hv] at e
      exact e.symm
    · rw [hv] at e
      exact e.symm
    · rw [hv, openRamp_one] at e
      exact e.symm
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · intro e
    exact ⟨c10, (witness_visits_iff d 1 c10).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), e.symm⟩

/-- **At the opening instant the outlet has two readings.** -/
theorem witness_outlet_at_one (d : Bool) :
    (witness d).Reading chan (outletAt (Window.at 1)) Mode.closed ∧
      (witness d).Reading chan (outletAt (Window.at 1)) Mode.opened :=
  ⟨⟨c10, (witness_visits_iff d 1 c10).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩,
    ⟨openRamp 1, (witness_visits_iff d 1 (openRamp 1)).2 (Or.inr (Or.inr (Or.inl ⟨le_refl 1, by norm_num, rfl⟩))),
      rfl⟩⟩

/-- The two occurrences of the witness, with their actual junction presents. -/
theorem witness_stepList (d : Bool) :
    (witness d).hist.stepList = [⟨1, BOp.openOutlet, c10, o10⟩, ⟨3, BOp.closeOutlet, openRamp 3, c6⟩] := rfl

/-- **The sides of the opening**: closed before, opened after, level `10` on both sides. -/
theorem witness_open_sides (d : Bool) :
    (witness d).Reading chan (outletAt (Window.before 0)) Mode.closed ∧
      (witness d).Reading chan (outletAt (Window.after 0)) Mode.opened ∧
      (witness d).Reading chan (levelAt (Window.before 0)) (10 : ℝ) ∧
      (witness d).Reading chan (levelAt (Window.after 0)) (10 : ℝ) :=
  ⟨⟨c10, ⟨⟨1, BOp.openOutlet, c10, o10⟩, rfl, rfl⟩, rfl⟩, ⟨o10, ⟨⟨1, BOp.openOutlet, c10, o10⟩, rfl, rfl⟩, rfl⟩,
    ⟨c10, ⟨⟨1, BOp.openOutlet, c10, o10⟩, rfl, rfl⟩, rfl⟩, ⟨o10, ⟨⟨1, BOp.openOutlet, c10, o10⟩, rfl, rfl⟩, rfl⟩⟩

/-- **Inside the opened segment the level varies and has one reading at each instant**: `8` at time `2`. -/
theorem witness_level_at_two (d : Bool) (r : ℝ) :
    (witness d).Reading chan (levelAt (Window.at 2)) r ↔ r = 8 := by
  have h8 : (openRamp 2).level = 8 := by rw [openRamp_level]; norm_num
  constructor
  · rintro ⟨v, hv, e⟩
    rcases (witness_visits_iff d 2 v).1 hv with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, hv⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · rw [hv] at e
      exact e.symm.trans h8
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · intro e
    exact ⟨openRamp 2,
      (witness_visits_iff d 2 (openRamp 2)).2 (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩))),
      h8.trans e.symm⟩

/-- The log of the witness has entries at times `1` and `3` only. -/
theorem witnessLog_stamps {t : ℝ} (h1 : t ≠ 1) (h3 : t ≠ 3) : ∀ e : ℝ × BOp, e ∈ witnessLog → e.1 ≠ t := by
  intro e he
  simp only [witnessLog, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun e => h1 e.symm
  · exact fun e => h3 e.symm

/-- **Away from the two stamps each channel has at most one reading**, on every case for which the log of the
witness is complete (generic `HistCase.reading_unique_of_complete`). -/
theorem one_reading_off_stamps {d : Bool} (h : Case 2 d) (hc : HistCase.logComplete witnessLog h) {t : ℝ}
    (h1 : t ≠ 1) (h3 : t ≠ 3) (sub : Subject) {r r' : chan.Val sub} (hr : h.Reading chan ⟨sub, Window.at t⟩ r)
    (hr' : h.Reading chan ⟨sub, Window.at t⟩ r') : r = r' :=
  HistCase.reading_unique_of_complete chan hc (witnessLog_stamps h1 h3) sub hr hr'

/-- The held closed case and the held opened case, both at level `10`. -/
def heldClosed (d : Bool) : Case 2 d := holdCase 2 d (by norm_num) c10 c10_formed

def heldOpened (d : Bool) : Case 2 d := holdCase 2 d (by norm_num) o10 o10_formed

/-- **A subject outside the key is not recovered.**  The two held cases have the same retained level record; the
outlet reads `closed` in one and not in the other. -/
theorem outlet_hidden_at_level_key (d : Bool) :
    (heldClosed d).hist.retained lvl = (heldOpened d).hist.retained lvl ∧
      HistCase.reports chan (outletAt Window.first) Mode.closed (heldClosed d) ∧
      ¬ HistCase.reports chan (outletAt Window.first) Mode.closed (heldOpened d) := by
  refine ⟨rfl, ⟨c10, rfl, rfl⟩, ?_⟩
  rintro ⟨v, hv, e⟩
  have hv' : v = o10 := hv
  rw [hv'] at e
  exact absurd e (by decide)

/-- The same as a finding: on the fiber of that retained level record the outlet question is mixed. -/
theorem outlet_mixed_on_level_record (d : Bool) :
    Mixed (histModel (basin 2 d) (BEv d) 0 4)
      (Obs.reading (fun h : Case 2 d => h.hist.retained lvl) ((heldClosed d).hist.retained lvl))
      (HistCase.reports chan (outletAt Window.first) Mode.closed) :=
  Mixed.intro (heldClosed d) (heldOpened d) trivial rfl (outlet_hidden_at_level_key d).2.1 trivial
    (outlet_hidden_at_level_key d).1.symm (outlet_hidden_at_level_key d).2.2

/-! ## 3. The floor of 2 over four time units -/

/-- **The interior question**: every level read during `[0, 4]` is at least `2`. -/
def floorTwo {ρ : ℝ} {d : Bool} : Case ρ d → Prop :=
  HistCase.readsOnly chan (levelAt (Window.span 0 4)) (fun l : ℝ => 2 ≤ l)

/-- **The record**: the first present has level `10`. -/
def firstTen {ρ : ℝ} {d : Bool} : Obs (Case ρ d) := HistCase.reports chan (levelAt Window.first) (10 : ℝ)

theorem floorTwo_iff {ρ : ℝ} {d : Bool} (h : Case ρ d) :
    floorTwo h ↔ HistCase.throughout 0 4 (fun v : Pres => 2 ≤ v.level) h :=
  (HistCase.throughout_iff_readsOnly chan Subject.level 0 4 (fun l : ℝ => 2 ≤ l) h).symm

theorem firstTen_iff {ρ : ℝ} {d : Bool} (h : Case ρ d) : firstTen h ↔ h.start.level = 10 :=
  (startLevel_iff_first 10 h).symm

/-- The Dynamics13 stop probe is the `last` window of the level channel. -/
theorem stopLevel_iff_last {ρ : ℝ} {d : Bool} (r : ℝ) (h : Case ρ d) :
    stopLevel r h ↔ HistCase.reports chan (levelAt Window.last) r h :=
  HistCase.stopProbe_reports_iff chan Subject.level r h

/-- The window of the floor question is occupied on every case. -/
theorem span_occupied {ρ : ℝ} {d : Bool} (h : Case ρ d) : HistCase.occupies (Window.span 0 4) h :=
  HistCase.occupies_span_whole h

/-- A case whose first level is `10` starts inside the bracket of `10`. -/
theorem within_of_firstTen {ρ : ℝ} {d : Bool} (h : Case ρ d) (h0 : firstTen h) : Within 2 10 0 0 h.start := by
  have e : h.start.level = 10 := (firstTen_iff h).1 h0
  have hw := within_start 2 0 h.start
  rw [e] at hw
  exact hw

/-- Inside the bracket of `10` with rate `2`, the level during `[0, 4]` is at least `2`. -/
theorem two_le_of_within {t : ℝ} {v : Pres} (_h0 : 0 ≤ t) (h4 : t ≤ 4) (hw : Within 2 10 0 t v) : 2 ≤ v.level := by
  unfold Within at hw
  linarith [hw.1]

theorem witness_firstTen (d : Bool) : firstTen (witness d) := ⟨c10, rfl, rfl⟩

/-- **Finding.**  In `basin 2 false`, on the record "first level `10`", every level read during `[0, 4]` is at
least `2`: determined true.  This is the Dynamics13 finding `floor_determined` with record and question written as
selectors, derived again through the generic invariant rule; the rate law enters as `within_seg`, the event law as
`levelPreserved_false`. -/
theorem floorTwo_determined :
    DeterminedTrue (histModel (basin 2 false) (BEv false) 0 4) firstTen floorTwo := by
  have h := determinedTrue_throughout_of_maintains (D := basin 2 false) (Ev := BEv false)
    (M := histModel (basin 2 false) (BEv false) 0 4) (o := firstTen) (Inv := Within 2 10 0)
    (fun _ hp hI t hat htb => within_seg hp hI hat htb)
    (fun hE hI => within_of_level_eq (levelPreserved_false _ _ _ hE) hI)
    (fun h _ h0 => within_of_firstTen h h0) (s := 0) (e := 4) (P := fun v : Pres => 2 ≤ v.level)
    (fun _ _ h0 h4 hw => two_le_of_within h0 h4 hw) (witness false) trivial (witness_firstTen false)
  exact ⟨h.1, fun c hc => (floorTwo_iff c).2 (h.2 c hc)⟩

/-- **The floor on the retained level word, with occupancy.**  For every case of `basin 2 false` whose first level
is `10`: the retained level word is occupied at every time of `[0, 4]`, and every reading there is at least
`2`. -/
theorem floor_on_retained_word (h : Case 2 false) (h0 : firstTen h) :
    (∀ t, 0 ≤ t → t ≤ 4 → Occupied (h.hist.word lvl) t) ∧ OnWhole 0 4 (fun k : ℝ => 2 ≤ k) (h.hist.word lvl) := by
  have hne : h.hist.word lvl ≠ [] := Hist.word_ne_nil_of_ne lvl h.hist (by norm_num)
  refine ⟨fun t h1 h2 => (Hist.occupied_word_iff lvl h.hist hne t).2 ⟨h1, h2⟩, ?_⟩
  rw [HistCase.onWhole_iff_throughout lvl h hne 0 4 (fun k : ℝ => 2 ≤ k)]
  exact (floorTwo_iff h).1 (floorTwo_determined.2 h ⟨trivial, h0⟩)

/-- The witness keeps the floor whether or not `dump` is allowed: it contains no `dump`. -/
theorem witness_floorTwo (d : Bool) : floorTwo (witness d) := by
  rw [floorTwo_iff]
  intro τ v h0 h4 hv
  rcases hist_within_or_dump (witness d).hist with hw | hd
  · exact two_le_of_within h0 h4 (hw τ v hv)
  · exact absurd hd (log_excludes_dump (witness d) (witness_ops d))

/-- The dumped case of Dynamics13 visits the emptied present at time `1`. -/
theorem dumped_visits_empty : dumped.hist.Visits 1 c0 :=
  Hist.visits_seg_iff.2 (Or.inr (Hist.visits_evt_iff.2 (Or.inr (Hist.visits_seg_iff.2
    (Or.inl ⟨le_refl 1, by norm_num, rfl⟩)))))

theorem dumped_not_floorTwo : ¬ floorTwo dumped := fun h => by
  have h2 : (2 : ℝ) ≤ c0.level := (floorTwo_iff dumped).1 h 1 c0 (by norm_num) (by norm_num) dumped_visits_empty
  exact absurd h2 (by show ¬ ((2 : ℝ) ≤ 0); norm_num)

/-- **Finding.**  With `dump` allowed the same record leaves the floor mixed. -/
theorem floor_mixed_with_dump : Mixed (histModel (basin 2 true) (BEv true) 0 4) firstTen floorTwo :=
  Mixed.intro (witness true) dumped trivial (witness_firstTen true) (witness_floorTwo true) trivial
    ⟨c10, rfl, rfl⟩ dumped_not_floorTwo

/-- The rule behind the two restored rows: any record that implies "first level `10`" and excludes `dump`
determines the floor true, given one surviving case.  The step premise is assumed for operations other than
`dump` only. -/
theorem floor_of_no_dump {d : Bool} (o : Obs (Case 2 d)) (hfree : ∀ h, o h → ¬ dumpOccurs h) (h₀ : Case 2 d)
    (h10 : firstTen h₀) (ho : o h₀) :
    DeterminedTrue (histModel (basin 2 d) (BEv d) 0 4) (firstTen.and o) floorTwo := by
  have h := determinedTrue_throughout_of_maintains_except (D := basin 2 d) (Ev := BEv d)
    (M := histModel (basin 2 d) (BEv d) 0 4) (o := firstTen.and o) (Inv := Within 2 10 0)
    (Pex := fun op => op = BOp.dump)
    (fun _ hp hI t hat htb => within_seg hp hI hat htb)
    (fun hE hn hI => within_of_level_eq (level_eq_of_not_dump hE hn) hI)
    (fun h _ hh => within_of_firstTen h hh.1) (fun h _ hh => hfree h hh.2) (s := 0) (e := 4)
    (P := fun v : Pres => 2 ≤ v.level) (fun _ _ h0 h4 hw => two_le_of_within h0 h4 hw) h₀ trivial ⟨h10, ho⟩
  exact ⟨h.1, fun c hc => (floorTwo_iff c).2 (h.2 c hc)⟩

/-- **Finding (restored by a complete log).**  In `basin 2 true`, on the record "first level `10`" and "every
operation that occurred is one of `openOutlet` at `1`, `closeOutlet` at `3`", the floor is determined true.  Only
completeness of the log is used. -/
theorem floor_restored_by_complete_log :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4) (firstTen.and (HistCase.logComplete witnessLog))
      floorTwo :=
  floor_of_no_dump _ (fun _ hc => HistCase.not_occurs_of_complete hc witnessLog_no_dump) (witness true)
    (witness_firstTen true) (fun _ he => he)

/-- **Finding (restored by the exact log).**  The same with the exact typed log in place of completeness. -/
theorem floor_restored_by_log :
    DeterminedTrue (histModel (basin 2 true) (BEv true) 0 4) (firstTen.and (HistCase.log witnessLog)) floorTwo :=
  floor_of_no_dump _ (fun h hl => log_excludes_dump h hl) (witness true) (witness_firstTen true) (witness_ops true)

/-- The exact log is the typed log of the retained level word. -/
theorem log_from_level_word (h : Case 2 true) :
    HistCase.log witnessLog h ↔ opsOf (h.hist.word lvl) = witnessLog :=
  HistCase.log_iff_opsOf_word lvl witnessLog h

/-- After the closing step of the witness a `dump` empties the basin. -/
theorem late_dump_step : BEv true BOp.dump c6 c0 := bEv_dump.2 ⟨rfl, c6_formed, rfl⟩

/-- The witness with one more operation: a `dump` at time `3`, after the closing. -/
def lateDumpHist : Hist (basin 2 true) (BEv true) 0 4 c10 c0 :=
  Hist.seg (b := 1) (hold c10) (by norm_num) (hold_adm (by norm_num) true c10_formed 0 1) rfl
    (Hist.evt BOp.openOutlet (open_step true)
      (Hist.seg (b := 3) openRamp (by norm_num) (openRamp_adm true) openRamp_one
        (Hist.evt BOp.closeOutlet (close_step true)
          (Hist.evt BOp.dump late_dump_step
            (Hist.seg (hold c0) (by norm_num) (hold_adm (by norm_num) true c0_formed 3 4) rfl
              (Hist.done 4 c0 c0_formed))))))

def lateDump : Case 2 true := ⟨c10, c0, lateDumpHist⟩

theorem lateDump_ops : lateDump.ops = witnessLog ++ [(3, BOp.dump)] := rfl

/-- Both entries of the witness log occurred in `lateDump`: the log is sound for it. -/
theorem lateDump_logged : HistCase.logged witnessLog lateDump := fun e he => by
  show e ∈ lateDump.ops
  rw [lateDump_ops]
  exact List.mem_append_left _ he

theorem lateDump_visits_empty : lateDump.hist.Visits 4 c0 := Hist.visits_stop lateDump.hist

theorem lateDump_not_floorTwo : ¬ floorTwo lateDump := fun h => by
  have h2 : (2 : ℝ) ≤ c0.level :=
    (floorTwo_iff lateDump).1 h 4 c0 (by norm_num) (by norm_num) lateDump_visits_empty
  exact absurd h2 (by show ¬ ((2 : ℝ) ≤ 0); norm_num)

/-- **Finding (a sound log does not restore the premise).**  On the record "first level `10`" and "`openOutlet`
at `1` and `closeOutlet` at `3` occurred" the floor is still mixed: a log that is only sound is silent about a
`dump`. -/
theorem floor_not_restored_by_sound_log :
    Mixed (histModel (basin 2 true) (BEv true) 0 4) (firstTen.and (HistCase.logged witnessLog)) floorTwo :=
  Mixed.intro (witness true) lateDump trivial
    ⟨witness_firstTen true, HistCase.logged_of_log (witness_ops true)⟩ (witness_floorTwo true) trivial
    ⟨⟨c10, rfl, rfl⟩, lateDump_logged⟩ lateDump_not_floorTwo

/-! ## 4. Whole words at a key that is not surjective -/

/-- A level gauge whose reading type has a "no reading" value that no present produces. -/
def gauge (x : Pres) : Option ℝ := some x.level

/-- A supplied profile: `some 10` up to time `4`, "no reading" after. -/
def gaugeProfile (t : ℝ) : Option ℝ := if t ≤ 4 then some 10 else none

/-- The supplied word: that profile on `[0, 4]`. -/
def gaugeWord : List (OpPiece ℝ (Option ℝ) BOp) := [OpPiece.seg 0 4 gaugeProfile]

theorem gaugeProfile_agree : Agree (0 : ℝ) 4 (fun t => gauge (hold c10 t)) gaugeProfile :=
  fun _ _ h4 => (ite_eq_left h4).symm

/-- The held closed case, as a history. -/
def heldHist (d : Bool) : Hist (basin 2 d) (BEv d) 0 4 c10 c10 :=
  Hist.seg (hold c10) (by norm_num) (hold_adm (by norm_num) d c10_formed 0 4) rfl (Hist.done 4 c10 c10_formed)

/-- The generic off-interval lemma at the held case and the supplied profile. -/
theorem gaugeWord_facts (d : Bool) :
    OpRealizes (basin 2 d) (BEv d) gauge gaugeWord c10 c10 ∧ KChain (0 : ℝ) (gaugeWord.map OpPiece.forget) 4 ∧
      Tracks gauge gaugeWord (heldHist d) :=
  offInterval_realizes (D := basin 2 d) (Ev := BEv d) (π := gauge) (hold c10) (by norm_num)
    (hold_adm (by norm_num) d c10_formed 0 4) rfl (Hist.done 4 c10 c10_formed) gaugeProfile gaugeProfile_agree

/-- **The supplied word is realized and time-chained.** -/
theorem gaugeWord_realized (d : Bool) :
    OpRealizes (basin 2 d) (BEv d) gauge gaugeWord c10 c10 ∧ KChain (0 : ℝ) (gaugeWord.map OpPiece.forget) 4 :=
  ⟨(gaugeWord_facts d).1, (gaugeWord_facts d).2.1⟩

/-- **The held history tracks it**: same operations (none), same readings at every time. -/
theorem gaugeWord_tracked (d : Bool) : Tracks gauge gaugeWord (heldHist d) := (gaugeWord_facts d).2.2

/-- After time `4` the supplied profile is "no reading", which is not a value of the gauge. -/
theorem gaugeProfile_off (v : Pres) : gauge v ≠ gaugeProfile 5 := by
  have h5 : gaugeProfile 5 = none := ite_eq_right (by norm_num)
  rw [h5]
  exact Option.some_ne_none v.level

/-- **It is the retained word of no actual history**, of any start, stop or span. -/
theorem gaugeWord_not_a_word (d : Bool) {a c : ℝ} {x y : Pres} (h : Hist (basin 2 d) (BEv d) a c x y) :
    h.word gauge ≠ gaugeWord :=
  not_word_of_offRange (π := gauge) (ms := gaugeWord) (q := gaugeProfile) List.mem_cons_self (t₀ := 5)
    gaugeProfile_off h

/-- **At the gauge key the attainable set is strictly larger than the retained futures of actual histories**, as
sets of whole words: the pair `(gaugeWord, some 10)` is attainable from `c10` and is not such a future. -/
theorem gauge_attain_strict (d : Bool) :
    (gaugeWord, (some 10 : Option ℝ)) ∈ attain (basin 2 d) (BEv d) gauge 0 4 (fun _ => True) c10 ∧
      (gaugeWord, (some 10 : Option ℝ)) ∉ histFutures (basin 2 d) (BEv d) gauge 0 4 (fun _ => True) c10 :=
  ⟨RecordBridge.mem_attain.2 ⟨trivial, (gaugeWord_realized d).2, c10, (gaugeWord_realized d).1, rfl⟩,
    not_mem_histFutures_of_offRange (π := gauge) (q := gaugeProfile) List.mem_cons_self (t₀ := 5)
      gaugeProfile_off⟩

/-- **Not an equality up to tracking on an arbitrary class.**  For the class containing only `gaugeWord` the
attainable set from `c10` has a member and the set of retained futures of actual histories is empty.  (Adopted from
the separated review, `REVIEW_DYN14_A`, probe `P06`.) -/
theorem gauge_class_not_closed (d : Bool) :
    (gaugeWord, (some 10 : Option ℝ)) ∈ attain (basin 2 d) (BEv d) gauge 0 4 (fun w => w = gaugeWord) c10 ∧
      ∀ m, m ∉ histFutures (basin 2 d) (BEv d) gauge 0 4 (fun w => w = gaugeWord) c10 := by
  refine ⟨RecordBridge.mem_attain.2 ⟨rfl, (gaugeWord_realized d).2, c10, (gaugeWord_realized d).1, rfl⟩, ?_⟩
  rintro m ⟨y, h, hW, -⟩
  exact gaugeWord_not_a_word d h hW

/-- **At the level key the two sets are equal for every class**: the key is surjective. -/
theorem level_attain_eq (ρ : ℝ) (d : Bool) (W : List (OpPiece ℝ ℝ BOp) → Prop) (x : Pres) :
    histFutures (basin ρ d) (BEv d) lvl 0 4 W x = attain (basin ρ d) (BEv d) lvl 0 4 W x :=
  histFutures_eq_attain_of_surjective lvl_surjective W x

end

end ASIInterp.Dynamics14.Basin
