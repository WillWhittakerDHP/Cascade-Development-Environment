import ASIDyn.Dynamics14.Math.Supplied
import ASIDyn.Dynamics14.Math.Instants

/-!
# ASIDyn.Dynamics14.Math.Observe — a selector decides what is read: subject, and which presents are eligible

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 construction.  Generic over the time order, the presents, the retained key, the operations and the type
of subjects.  No case-specific branch.

## What was missing

A Dynamics13 `Probe` carries `subject` and `stamp` as labels; its `quantity` is any function of the case, and no
rule reads the labels.  When several presents share one timestamp the label "at `t`" does not say which of them is
read.  Here the selector IS the argument of the reading.

## The interface

* `Window T`: which presents of a history are eligible.

  | window | eligible presents |
  |---|---|
  | `first` | the start present |
  | `last` | the stop present |
  | `at t` | every present visited at `t`: both sides of every operation at `t` included |
  | `span s e` | every present visited at some time of `[s, e]` |
  | `before n` | the present just before the `n`-th operation occurrence (positions from `0`) |
  | `after n` | the present just after the `n`-th operation occurrence |

  `first`, `last`, `before n`, `after n` name one present when they name any.  `at t` and `span s e` name a set.
* `Channels S V`: for each subject `s : S` a value type `Val s` and a readout `read s : V → Val s`.  The subject
  selects the channel, and the type of the reported value depends on it.
* `Selector S T`: a subject and a window.
* `HistCase.Reading C h q r`: on the case `h`, some present eligible for `q.window` reads `r` on the channel
  `q.subject`.  This is the relation-valued reading: one selector, a set of values.
* Observations: `HistCase.reports C q r` (some eligible present reads `r`: a sample), `HistCase.readsOnly C q P`
  (every eligible present reads a value in `P`: an all-read), `HistCase.occupies win` (some present is eligible).
  `readsOnly` is vacuous without `occupies`; `HistCase.held_of_readsOnly` is the evidence rule.

## What the retained word recovers

`Retained T K O` is a retained word with its start stamp and retained start value (any anchors can be put in the
structure; `Hist.retained` puts the history's).  `Retained.Sees ρ win k` reads the record through a window, with no
access to the history.

* `Hist.sees_retained_iff` (**all six windows, every history, every key**):
  `(h.retained π).Sees win k ↔ ∃ v, h.Eligible win v ∧ π v = k`.
* `Tracks.sees_iff`, `sees_supplied_iff`, `hist_of_realizes_sees` (**supplied word, all six windows**): a realized,
  time-chained SUPPLIED word, anchored at its start, shows through every window what an actual history has
  eligible.  The `first` and `last` windows use the realization (`firstVal_of_realizes`, `lastVal_of_realizes`);
  the others use `Tracks`.
* `HistCase.reading_iff_sees`, `HistCase.readsOnly_iff_sees`, `HistCase.occupies_iff_sees`: a reading on a channel
  that factors through the key (`read s = g ∘ π`) is recovered from the retained record alone, for every window,
  the side-specific ones included.  For a channel that does not factor through the key no such statement is made;
  whether it can be recovered depends on the model (below).
* `HistCase.eligible_congr`, `HistCase.reading_congr`: two cases with the same start, stop and visits have the same
  readings through every window that names no occurrence (`Window.Unsided`), on every channel.
  `HistCase.eligible_congr_of_steps`: with the same occurrences too, through all six windows.
* **Where a side has to be named** (from `Instants`).  `HistCase.reading_unique_at`,
  `HistCase.reading_unique_of_complete`, `HistCase.reading_unique_of_log`: at a time with no operation stamp, in
  particular at a time absent from a complete log, every channel has at most one reading.
  `HistCase.reading_at_stamp_is_side`: at an operation stamp an any-visit reading is a side-specific reading of
  some occurrence with that stamp.  `HistCase.before_zero_iff_first`: the reading before the first
  occurrence is the first-present reading when that occurrence is stamped at the start time.
* **Side-specific against any-visit.**  `Hist.eligible_side_at`: a present eligible for `before n` or `after n` is
  eligible for `at t` at the stamp `t` of that occurrence.  No converse.  `Hist.eligible_before_unique`,
  `Hist.eligible_after_unique`: a side names one present when it names any.  `HistCase.occupies_before_iff`: the
  `n`-th side exists exactly when `n` is a position of the log; `HistCase.occupies_before_of_log` reads this off
  the exact log.  `HistCase.occupies_at_iff`: `at t` is occupied exactly on the span; `HistCase.occupies_span_whole`:
  the window over the whole span is occupied on every case.
* `HistCase.eligible_visited`, `HistCase.reading_of_const`, `HistCase.occupies_congr`: every eligible present is
  visited; a channel that is constant on the visited presents reads that constant exactly where the window is
  occupied; occupancy depends only on the span and the number of occurrences.  (Adopted from the separated review,
  probe `P07`, made generic.)

## Three things a case retains, and what each preserves

For a case `h` and a key `π`, from coarse to fine:

1. **The retained readings** `HistCase.seen π h`: the relation "window, retained value" (`Retained.Sees` of its
   retained record).
2. **The retained record** `h.hist.retained π`: the word itself, with its ordered pieces, and the two anchors.
3. **The case.**

* *Equal retained readings preserve every reading on a channel through the key.*  `HistCase.reading_congr_of_seen`,
  `HistCase.readsOnly_congr_of_seen`, `HistCase.occupies_congr_of_seen`: two cases with the same `seen π` have the
  same `Reading`, the same all-read observations and the same occupancy, for every window and every channel that
  factors through `π`.  So a record made of such observations cuts the same fiber on both, and a question made of
  such readings has the same answer on both.
* *Findings can be computed on the image.*  `Model.image M f` is the family of images under any map `f`.
  `finding_image_iff`: for a record and a question that are functions of `f c`, each of the four findings on `M`
  is the same finding on the image family, with the same tag.  This holds for every map and uses nothing about
  retention; its content is in what is a function of what.  Instances: `finding_seen_iff` (`f := seen π`: records
  and questions built from readings through the key; used once, `Furnace.final_call_mixed_on_readings`) and
  `finding_retained_iff` (`f := retained π`: anything read off the word).  `retained_hasAnswerKey`,
  `retained_no_mixed`: a question that is a function of the retained record has an inherited
  `Cascade.AnswerKey.HasAnswerKey` for that record, hence no mixed fiber; the same proof works for any map.
* *The record is strictly finer than the readings.*  One segment and the same segment cut in two have the same
  retained readings through all six windows and different retained records
  (`Interp/Furnace.lean`, `record_finer_than_readings`).
* *What needs more than the any-visit readings* (the `at` and `span` windows alone).  A side: on the record "some
  present visited at time `0` has level `0`" the first-present reading is mixed (`Basin.zero_at_zero_first_mixed`).
  The number of occurrences: two admissible cases with the same readings through every window that names no
  occurrence, one with a third occurrence (`Furnace.unsided_readings_do_not_settle_occurrences`).  Both are settled
  by the retained readings over all six windows: a side is one of the windows, and equal retained readings give
  the same number of occurrences (`HistCase.ops_length_of_seen`).
* *What needs more than the retained readings over all six windows.*  The order of two operations at one instant
  (`Furnace.order_pair`) and a subject outside the key (`Furnace.hidden_burner_in_M`): each is a pair of admissible
  cases with equal retained readings.  Order is a function of the retained WORD.  A subject outside the key need
  not be: in the basin the outlet is not a function of the retained level record
  (`Basin.outlet_hidden_at_level_key`, `Basin.outlet_mixed_on_level_record`); in the furnace model, whose segments
  are constant, whose operations are functions and whose start is declared, the retained word at any key
  determines every visited present (`Furnace.M_word_determines_visits`), so there the burner is hidden from the
  retained demand READINGS and not from the retained demand RECORD.

## Log premises, and the invariant rule

Three strengths of a log `l` are kept apart: **sound** (`HistCase.logged l`, Dynamics13: every entry of `l`
occurred), **complete** (`HistCase.logComplete l`: every occurrence is an entry of `l`), **exact**
(`HistCase.log l`, Dynamics13: the list of timed operations is `l`, with order and repetitions).

* `logged_and_complete_of_log`: exact gives sound and complete.  The converse fails
  (`Interp/Furnace.lean`, `sound_complete_not_exact`): sound and complete do not fix how many times an entry
  occurred.  A non-occurrence conclusion uses completeness only (`not_occurs_of_complete`); an occurrence
  conclusion uses soundness only (Dynamics13 `occurs_of_logged`); the existence of the `n`-th side uses the exact
  log (`occupies_before_of_log`); "at most one reading at a time with no entry" uses completeness only
  (`reading_unique_of_complete`).  `HistCase.log_iff_opsOf_word`: the exact log is read off the retained word at
  every key (inherited `opsOf`, `Hist.opsOf_word`).
* `determinedTrue_throughout_of_maintains`, `determinedTrue_throughout_of_maintains_except`: from an invariant to
  a determined-true finding for an interior question, through Dynamics13's `Hist.maintains` and
  `Hist.visits_inv_or_occurs` and the finding constructor `DeterminedTrue.intro`.  The question is Dynamics13's
  `throughout s e P`; when `¬ s ≤ e` it is about no present and the finding says nothing.

## The Dynamics13 observations as instances

`HistCase.sample_iff_reports`, `HistCase.throughout_iff_readsOnly`, `HistCase.startProbe_reports_iff`,
`HistCase.stopProbe_reports_iff`.  `HistCase.selProbe` is the Dynamics13 `Probe` of a selector; its `subject` and
`stamp` fields are computed from the selector that determines its `quantity`.  The labels do not determine the
selector: `first` and `at a` get the same stamp, and every `before n` and `after n` get `untimed`.

Resolution.  `reports` is at exact resolution.  A coarser instrument is a coarser channel: compose the readout
with the resolution map.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings

universe u v w z s x r

/-! ## Windows -/

/-- **Which presents of a history are eligible to be read.** -/
inductive Window (T : Type u) : Type u
  | first : Window T
  | last : Window T
  | at (t : T) : Window T
  | span (s e : T) : Window T
  | before (n : Nat) : Window T
  | after (n : Nat) : Window T

/-- The Dynamics13 stamp of a window on a history over `[a, c]`.  A side of an occurrence has no time in the
selector (the time is the occurrence's, held in the case), so its stamp is `untimed`. -/
def Window.stamp {T : Type u} (a c : T) : Window T → Stamp T
  | Window.first => Stamp.at a
  | Window.last => Stamp.at c
  | Window.at t => Stamp.at t
  | Window.span s e => Stamp.over s e
  | Window.before _ => Stamp.untimed
  | Window.after _ => Stamp.untimed

/-- The windows that name no operation occurrence. -/
def Window.Unsided {T : Type u} : Window T → Prop
  | Window.first => True
  | Window.last => True
  | Window.at _ => True
  | Window.span _ _ => True
  | Window.before _ => False
  | Window.after _ => False

/-- **A retained record**: a retained word with its start stamp and retained start value.  The two anchors are
what the empty word lacks. -/
structure Retained (T : Type u) (K : Type w) (O : Type z) : Type (max u w z) where
  t₀ : T
  k₀ : K
  word : List (OpPiece T K O)

/-- **What a retained record shows through a window.**  No history is consulted. -/
def Retained.Sees {T : Type u} {K : Type w} {O : Type z} [LE T] (ρ : Retained T K O) : Window T → K → Prop
  | Window.first, k => k = firstVal ρ.k₀ ρ.word
  | Window.last, k => k = lastVal ρ.k₀ ρ.word
  | Window.at t, k => ReadsFrom ρ.t₀ ρ.k₀ ρ.word t k
  | Window.span s e, k => ∃ τ, s ≤ τ ∧ τ ≤ e ∧ ReadsFrom ρ.t₀ ρ.k₀ ρ.word τ k
  | Window.before n, k => ∃ st, (evts ρ.word)[n]? = some st ∧ k = st.pre
  | Window.after n, k => ∃ st, (evts ρ.word)[n]? = some st ∧ k = st.post

section Histories
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

/-- **The presents of a history eligible for a window.** -/
def Eligible {a c : T} {x y : V} (h : Hist D Ev a c x y) : Window T → V → Prop
  | Window.first, v => v = x
  | Window.last, v => v = y
  | Window.at t, v => h.Visits t v
  | Window.span s e, v => ∃ τ, s ≤ τ ∧ τ ≤ e ∧ h.Visits τ v
  | Window.before n, v => ∃ st, h.stepList[n]? = some st ∧ v = st.pre
  | Window.after n, v => ∃ st, h.stepList[n]? = some st ∧ v = st.post

/-- The retained record of a history at the key `π`. -/
def retained (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) : Retained T K O := ⟨a, π x, h.word π⟩

/-- The `n`-th event piece of the retained word is the `n`-th occurrence read through the key. -/
theorem evts_some_iff (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) (st : Step T O K) :
    (evts (h.word π))[n]? = some st ↔ ∃ s, h.stepList[n]? = some s ∧ s.map π = st := by
  rw [evts_word_getElem? π h n]
  generalize h.stepList[n]? = o
  cases o with
  | none => simp
  | some s => simp

/-- The `first` window. -/
theorem sees_first (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (k : K) :
    (h.retained π).Sees Window.first k ↔ ∃ v, h.Eligible Window.first v ∧ π v = k := by
  show k = firstVal (π x) (h.word π) ↔ ∃ v, v = x ∧ π v = k
  rw [firstVal_word π h]
  exact ⟨fun e => ⟨x, rfl, e.symm⟩, fun ⟨v, hv, e⟩ => by rw [← e, hv]⟩

/-- The `last` window. -/
theorem sees_last (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (k : K) :
    (h.retained π).Sees Window.last k ↔ ∃ v, h.Eligible Window.last v ∧ π v = k := by
  show k = lastVal (π x) (h.word π) ↔ ∃ v, v = y ∧ π v = k
  rw [lastVal_word π h]
  exact ⟨fun e => ⟨y, rfl, e.symm⟩, fun ⟨v, hv, e⟩ => by rw [← e, hv]⟩

/-- The `span` window. -/
theorem sees_span (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (s e : T) (k : K) :
    (h.retained π).Sees (Window.span s e) k ↔ ∃ v, h.Eligible (Window.span s e) v ∧ π v = k := by
  constructor
  · rintro ⟨τ, h1, h2, hr⟩
    obtain ⟨v, hv, ek⟩ := (readsFrom_word_iff π h τ k).1 hr
    exact ⟨v, ⟨τ, h1, h2, hv⟩, ek⟩
  · rintro ⟨v, ⟨τ, h1, h2, hv⟩, ek⟩
    exact ⟨τ, h1, h2, (readsFrom_word_iff π h τ k).2 ⟨v, hv, ek⟩⟩

/-- The `before` window. -/
theorem sees_before (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) (k : K) :
    (h.retained π).Sees (Window.before n) k ↔ ∃ v, h.Eligible (Window.before n) v ∧ π v = k := by
  constructor
  · rintro ⟨st, hst, e⟩
    obtain ⟨s, hs, hm⟩ := (evts_some_iff π h n st).1 hst
    exact ⟨s.pre, ⟨s, hs, rfl⟩, (congrArg Step.pre hm).trans e.symm⟩
  · rintro ⟨v, ⟨s, hs, ev⟩, e⟩
    exact ⟨s.map π, (evts_some_iff π h n _).2 ⟨s, hs, rfl⟩, e.symm.trans (congrArg π ev)⟩

/-- The `after` window. -/
theorem sees_after (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) (k : K) :
    (h.retained π).Sees (Window.after n) k ↔ ∃ v, h.Eligible (Window.after n) v ∧ π v = k := by
  constructor
  · rintro ⟨st, hst, e⟩
    obtain ⟨s, hs, hm⟩ := (evts_some_iff π h n st).1 hst
    exact ⟨s.post, ⟨s, hs, rfl⟩, (congrArg Step.post hm).trans e.symm⟩
  · rintro ⟨v, ⟨s, hs, ev⟩, e⟩
    exact ⟨s.map π, (evts_some_iff π h n _).2 ⟨s, hs, rfl⟩, e.symm.trans (congrArg π ev)⟩

/-- **The reading bridge on all six windows.**  For every history and every key, the retained record shows `k`
through a window exactly when a present eligible for that window has retained value `k`. -/
theorem sees_retained_iff (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (win : Window T) (k : K) :
    (h.retained π).Sees win k ↔ ∃ v, h.Eligible win v ∧ π v = k := by
  cases win with
  | first => exact sees_first π h k
  | last => exact sees_last π h k
  | «at» t => exact readsFrom_word_iff π h t k
  | span s e => exact sees_span π h s e k
  | before n => exact sees_before π h n k
  | after n => exact sees_after π h n k

/-- **A side-specific present is one of the presents visited at the stamp of its occurrence.** -/
theorem eligible_side_at {a c : T} {x y : V} (h : Hist D Ev a c x y) {n : Nat} {v : V}
    (hv : h.Eligible (Window.before n) v ∨ h.Eligible (Window.after n) v) :
    ∃ st, h.stepList[n]? = some st ∧ h.Eligible (Window.at st.time) v := by
  rcases hv with ⟨st, hst, e⟩ | ⟨st, hst, e⟩
  · exact ⟨st, hst, e ▸ (stepList_visits h (mem_of_getElem? h hst)).1⟩
  · exact ⟨st, hst, e ▸ (stepList_visits h (mem_of_getElem? h hst)).2⟩

/-- **A side names one present when it names any** (before).  (Adopted from the separated review, probe `P03`.) -/
theorem eligible_before_unique {a c : T} {x y : V} (h : Hist D Ev a c x y) {n : Nat} {v v' : V}
    (hv : h.Eligible (Window.before n) v) (hv' : h.Eligible (Window.before n) v') : v = v' := by
  obtain ⟨st, hst, e⟩ := hv
  obtain ⟨st', hst', e'⟩ := hv'
  rw [hst] at hst'
  rw [e, e', Option.some.inj hst']

/-- **A side names one present when it names any** (after). -/
theorem eligible_after_unique {a c : T} {x y : V} (h : Hist D Ev a c x y) {n : Nat} {v v' : V}
    (hv : h.Eligible (Window.after n) v) (hv' : h.Eligible (Window.after n) v') : v = v' := by
  obtain ⟨st, hst, e⟩ := hv
  obtain ⟨st', hst', e'⟩ := hv'
  rw [hst] at hst'
  rw [e, e', Option.some.inj hst']

/-- The start present is one of the presents visited at the start time. -/
theorem eligible_first_at {a c : T} {x y : V} (h : Hist D Ev a c x y) {v : V} (hv : h.Eligible Window.first v) :
    h.Eligible (Window.at a) v := by
  have e : v = x := hv
  rw [e]
  exact visits_start h

/-- The stop present is one of the presents visited at the stop time. -/
theorem eligible_last_at {a c : T} {x y : V} (h : Hist D Ev a c x y) {v : V} (hv : h.Eligible Window.last v) :
    h.Eligible (Window.at c) v := by
  have e : v = y := hv
  rw [e]
  exact visits_stop h

/-- A present visited at a time of `[s, e]` is eligible for the span. -/
theorem eligible_span_of_at {a c : T} {x y : V} (h : Hist D Ev a c x y) {s e t : T} (h1 : s ≤ t) (h2 : t ≤ e)
    {v : V} (hv : h.Eligible (Window.at t) v) : h.Eligible (Window.span s e) v :=
  ⟨t, h1, h2, hv⟩

end Hist

/-! ## Channels, selectors, readings -/

/-- **Typed channels of a present.**  Each subject has its own value type and its own readout. -/
structure Channels (S : Type s) (V : Type v) : Type (max s v (x + 1)) where
  Val : S → Type x
  read : (sub : S) → V → Val sub

/-- **A selector**: what is read (the subject) and which presents are eligible (the window). -/
structure Selector (S : Type s) (T : Type u) : Type (max s u) where
  subject : S
  window : Window T

namespace HistCase
variable {S : Type s} {a c : T}

/-- **The reading of a case at a selector**: some present eligible for the window reads `r` on the subject's
channel.  For `at`/`span` windows several values can be read. -/
def Reading (C : Channels.{v, s, x} S V) (h : HistCase D Ev a c) (q : Selector S T) (val : C.Val q.subject) : Prop :=
  ∃ v, h.hist.Eligible q.window v ∧ C.read q.subject v = val

/-- **Observation (sample)**: some eligible present reads `val`. -/
def reports (C : Channels.{v, s, x} S V) (q : Selector S T) (val : C.Val q.subject) : Obs (HistCase D Ev a c) :=
  fun h => h.Reading C q val

/-- **Observation (all-read)**: every eligible present reads a value satisfying `P`.  Vacuous when no present is
eligible. -/
def readsOnly (C : Channels.{v, s, x} S V) (q : Selector S T) (P : C.Val q.subject → Prop) :
    Obs (HistCase D Ev a c) :=
  fun h => ∀ val, h.Reading C q val → P val

/-- **Occupancy**: some present is eligible for the window. -/
def occupies (win : Window T) : Obs (HistCase D Ev a c) := fun h => ∃ v, h.hist.Eligible win v

/-- **Completeness of a log**: every timed operation of the history is in `l`.  (Soundness, every entry of `l`
occurred, is Dynamics13's `HistCase.logged`.) -/
def logComplete (l : List (T × O)) : Obs (HistCase D Ev a c) := fun h => ∀ e, e ∈ h.ops → e ∈ l

variable (C : Channels.{v, s, x} S V)

/-- An all-read observation in terms of presents. -/
theorem readsOnly_iff (q : Selector S T) (P : C.Val q.subject → Prop) (h : HistCase D Ev a c) :
    readsOnly C q P h ↔ ∀ v, h.hist.Eligible q.window v → P (C.read q.subject v) :=
  ⟨fun hall v hv => hall _ ⟨v, hv, rfl⟩, fun hall _ ⟨v, hv, e⟩ => e ▸ hall v hv⟩

/-- **Evidence rule.**  An all-read observation together with occupancy gives an eligible present whose reading
satisfies the condition. -/
theorem held_of_readsOnly {q : Selector S T} {P : C.Val q.subject → Prop} {h : HistCase D Ev a c}
    (hall : readsOnly C q P h) (hocc : occupies q.window h) : ∃ val, reports C q val h ∧ P val := by
  obtain ⟨v, hv⟩ := hocc
  exact ⟨C.read q.subject v, ⟨v, hv, rfl⟩, hall _ ⟨v, hv, rfl⟩⟩

/-! ### Occupancy of each window -/

theorem occupies_first (h : HistCase D Ev a c) : occupies Window.first h := ⟨h.start, rfl⟩

theorem occupies_last (h : HistCase D Ev a c) : occupies Window.last h := ⟨h.stop, rfl⟩

/-- `at t` is occupied exactly on the span of the case. -/
theorem occupies_at_iff (h : HistCase D Ev a c) (t : T) : occupies (Window.at t) h ↔ a ≤ t ∧ t ≤ c :=
  ⟨fun ⟨_, hv⟩ => Hist.visits_time h.hist hv, fun ⟨h1, h2⟩ => Hist.visits_exists h.hist h1 h2⟩

/-- `span s e` is occupied exactly when `[s, e]` meets the span of the case. -/
theorem occupies_span_iff (h : HistCase D Ev a c) (s e : T) :
    occupies (Window.span s e) h ↔ ∃ τ, s ≤ τ ∧ τ ≤ e ∧ a ≤ τ ∧ τ ≤ c := by
  constructor
  · rintro ⟨v, τ, h1, h2, hv⟩
    exact ⟨τ, h1, h2, Hist.visits_time h.hist hv⟩
  · rintro ⟨τ, h1, h2, h3, h4⟩
    obtain ⟨v, hv⟩ := Hist.visits_exists h.hist h3 h4
    exact ⟨v, τ, h1, h2, hv⟩

/-- The window over the whole span is occupied on every case. -/
theorem occupies_span_whole (h : HistCase D Ev a c) : occupies (Window.span a c) h :=
  (occupies_span_iff h a c).2 ⟨a, tle_refl a, Hist.le h.hist, tle_refl a, Hist.le h.hist⟩

/-- **The `n`-th side exists exactly when `n` is a position of the log.** -/
theorem occupies_before_iff (h : HistCase D Ev a c) (n : Nat) : occupies (Window.before n) h ↔ n < h.ops.length := by
  constructor
  · rintro ⟨v, st, hst, -⟩
    have hlt : n < h.hist.stepList.length := (List.getElem?_eq_some_iff.1 hst).1
    rw [Hist.stepList_length] at hlt
    exact hlt
  · intro hn
    obtain ⟨st, hst, -⟩ := Hist.step_of_log h.hist (l := h.ops) rfl hn
    exact ⟨st.pre, st, hst, rfl⟩

theorem occupies_after_iff (h : HistCase D Ev a c) (n : Nat) : occupies (Window.after n) h ↔ n < h.ops.length := by
  constructor
  · rintro ⟨v, st, hst, -⟩
    have hlt : n < h.hist.stepList.length := (List.getElem?_eq_some_iff.1 hst).1
    rw [Hist.stepList_length] at hlt
    exact hlt
  · intro hn
    obtain ⟨st, hst, -⟩ := Hist.step_of_log h.hist (l := h.ops) rfl hn
    exact ⟨st.post, st, hst, rfl⟩

/-- **How a requested side is known to exist**: on a case with the exact log `l`, both sides of the `n`-th
occurrence exist for every position `n` of `l`, and the occurrence has the stamp and operation of the `n`-th
entry. -/
theorem occupies_before_of_log {l : List (T × O)} {h : HistCase D Ev a c} (hl : log l h) {n : Nat}
    (hn : n < l.length) :
    occupies (Window.before n) h ∧ occupies (Window.after n) h ∧
      ∃ st, h.hist.stepList[n]? = some st ∧ st.stamp = l[n] := by
  obtain ⟨st, hst, e⟩ := Hist.step_of_log h.hist hl hn
  exact ⟨⟨st.pre, st, hst, rfl⟩, ⟨st.post, st, hst, rfl⟩, st, hst, e⟩

/-! ### Eligible presents are visited -/

/-- **Every eligible present is visited at some time.**  (Adopted from the separated review, `REVIEW_DYN14_A`,
probe `P07`, made generic.) -/
theorem eligible_visited (h : HistCase D Ev a c) (win : Window T) {v : V} (hv : h.hist.Eligible win v) :
    ∃ t, h.hist.Visits t v := by
  cases win with
  | first => exact ⟨_, Hist.eligible_first_at h.hist hv⟩
  | last => exact ⟨_, Hist.eligible_last_at h.hist hv⟩
  | «at» t => exact ⟨t, hv⟩
  | span s e =>
    obtain ⟨τ, -, -, hτ⟩ := hv
    exact ⟨τ, hτ⟩
  | before n =>
    obtain ⟨st, -, hst⟩ := Hist.eligible_side_at h.hist (Or.inl hv)
    exact ⟨_, hst⟩
  | after n =>
    obtain ⟨st, -, hst⟩ := Hist.eligible_side_at h.hist (Or.inr hv)
    exact ⟨_, hst⟩

/-- **A channel that is constant on the visited presents reads that constant exactly where the window is
occupied.**  (Adopted from the same probe, made generic.) -/
theorem reading_of_const (h : HistCase D Ev a c) (sub : S) (cst : C.Val sub)
    (hall : ∀ t v, h.hist.Visits t v → C.read sub v = cst) (win : Window T) (val : C.Val sub) :
    h.Reading C ⟨sub, win⟩ val ↔ occupies win h ∧ val = cst := by
  constructor
  · rintro ⟨v, hv, e⟩
    obtain ⟨t, ht⟩ := eligible_visited h win hv
    exact ⟨⟨v, hv⟩, e.symm.trans (hall t v ht)⟩
  · rintro ⟨⟨v, hv⟩, e⟩
    obtain ⟨t, ht⟩ := eligible_visited h win hv
    exact ⟨v, hv, (hall t v ht).trans e.symm⟩

/-- **Occupancy of a window depends only on the span and the number of occurrences.**  (Adopted from the same
probe, made generic.) -/
theorem occupies_congr (h h' : HistCase D Ev a c) (hlen : h.ops.length = h'.ops.length) (win : Window T) :
    occupies win h ↔ occupies win h' := by
  cases win with
  | first => exact ⟨fun _ => occupies_first h', fun _ => occupies_first h⟩
  | last => exact ⟨fun _ => occupies_last h', fun _ => occupies_last h⟩
  | «at» t => rw [occupies_at_iff, occupies_at_iff]
  | span s e => rw [occupies_span_iff, occupies_span_iff]
  | before n => rw [occupies_before_iff, occupies_before_iff, hlen]
  | after n => rw [occupies_after_iff, occupies_after_iff, hlen]

/-! ### Cases with the same visits -/

/-- Two cases with the same start, the same stop and the same visited presents at every time have the same
eligible presents for every window that names no occurrence.  Nothing is said about `before n` and `after n`: the
visits do not fix the occurrences (instance: `Interp/Furnace.lean`, `unsided_readings_do_not_settle_occurrences`). -/
theorem eligible_congr {h h' : HistCase D Ev a c} (hs : h.start = h'.start) (he : h.stop = h'.stop)
    (hv : ∀ t v, h.hist.Visits t v ↔ h'.hist.Visits t v) {win : Window T} (hw : win.Unsided) (v : V) :
    h.hist.Eligible win v ↔ h'.hist.Eligible win v := by
  cases win with
  | first =>
    show v = h.start ↔ v = h'.start
    rw [hs]
  | last =>
    show v = h.stop ↔ v = h'.stop
    rw [he]
  | «at» t => exact hv t v
  | span s e =>
    exact ⟨fun ⟨τ, h1, h2, hx⟩ => ⟨τ, h1, h2, (hv τ v).1 hx⟩, fun ⟨τ, h1, h2, hx⟩ => ⟨τ, h1, h2, (hv τ v).2 hx⟩⟩
  | before n => exact hw.elim
  | after n => exact hw.elim

/-- So every reading through such a window agrees, on every channel. -/
theorem reading_congr {h h' : HistCase D Ev a c} (hs : h.start = h'.start) (he : h.stop = h'.stop)
    (hv : ∀ t v, h.hist.Visits t v ↔ h'.hist.Visits t v) (q : Selector S T) (hw : q.window.Unsided)
    (val : C.Val q.subject) : h.Reading C q val ↔ h'.Reading C q val :=
  ⟨fun ⟨v, hx, e⟩ => ⟨v, (eligible_congr hs he hv hw v).1 hx, e⟩,
    fun ⟨v, hx, e⟩ => ⟨v, (eligible_congr hs he hv hw v).2 hx, e⟩⟩

/-- With the same occurrences as well, the eligible presents agree through all six windows. -/
theorem eligible_congr_of_steps {h h' : HistCase D Ev a c} (hs : h.start = h'.start) (he : h.stop = h'.stop)
    (hv : ∀ t v, h.hist.Visits t v ↔ h'.hist.Visits t v) (hst : h.hist.stepList = h'.hist.stepList)
    (win : Window T) (v : V) : h.hist.Eligible win v ↔ h'.hist.Eligible win v := by
  cases win with
  | first => exact eligible_congr hs he hv (win := Window.first) trivial v
  | last => exact eligible_congr hs he hv (win := Window.last) trivial v
  | «at» t => exact hv t v
  | span s e => exact eligible_congr hs he hv (win := Window.span s e) trivial v
  | before n =>
    show (∃ st, h.hist.stepList[n]? = some st ∧ v = st.pre) ↔ ∃ st, h'.hist.stepList[n]? = some st ∧ v = st.pre
    rw [hst]
  | after n =>
    show (∃ st, h.hist.stepList[n]? = some st ∧ v = st.post) ↔ ∃ st, h'.hist.stepList[n]? = some st ∧ v = st.post
    rw [hst]

/-! ### Where a side has to be named -/

/-- **Away from operation stamps every channel has at most one reading at a time.** -/
theorem reading_unique_at {h : HistCase D Ev a c} {t : T} (hn : ¬ h.hist.StepAt t) (sub : S)
    {val val' : C.Val sub} (hr : h.Reading C ⟨sub, Window.at t⟩ val) (hr' : h.Reading C ⟨sub, Window.at t⟩ val') :
    val = val' := by
  obtain ⟨v, hv, e⟩ := hr
  obtain ⟨v', hv', e'⟩ := hr'
  rw [← e, ← e', Hist.visits_unique_of_no_step h.hist hn hv hv']

/-- **From a complete log with no entry at `t`: at most one reading at `t`.**  The log tells the observer that no
side has to be named at `t`.  Completeness is all that is used.  (Weakened from the exact log after the delta check
of the separated review, probe `Q20`.) -/
theorem reading_unique_of_complete {l : List (T × O)} {h : HistCase D Ev a c} (hc : logComplete l h) {t : T}
    (hno : ∀ e, e ∈ l → e.1 ≠ t) (sub : S) {val val' : C.Val sub} (hr : h.Reading C ⟨sub, Window.at t⟩ val)
    (hr' : h.Reading C ⟨sub, Window.at t⟩ val') : val = val' :=
  reading_unique_at C (Hist.no_stepAt_of_complete h.hist hc hno) sub hr hr'

/-- The same from the exact log. -/
theorem reading_unique_of_log {l : List (T × O)} {h : HistCase D Ev a c} (hl : log l h) {t : T}
    (hno : ∀ e, e ∈ l → e.1 ≠ t) (sub : S) {val val' : C.Val sub} (hr : h.Reading C ⟨sub, Window.at t⟩ val)
    (hr' : h.Reading C ⟨sub, Window.at t⟩ val') : val = val' :=
  reading_unique_at C (Hist.no_stepAt_of_log h.hist hl hno) sub hr hr'

/-- **At an operation stamp an any-visit reading is a side-specific reading of some occurrence with that stamp.**
Which occurrence and which side is not determined by the reading. -/
theorem reading_at_stamp_is_side {h : HistCase D Ev a c} {t : T} (hst : h.hist.StepAt t) (sub : S)
    {val : C.Val sub} (hr : h.Reading C ⟨sub, Window.at t⟩ val) :
    ∃ n st, h.hist.stepList[n]? = some st ∧ st.time = t ∧
      (h.Reading C ⟨sub, Window.before n⟩ val ∨ h.Reading C ⟨sub, Window.after n⟩ val) := by
  obtain ⟨v, hv, e⟩ := hr
  obtain ⟨s, hs, ht, hside⟩ := Hist.visits_side_of_step h.hist hst hv
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hs
  refine ⟨n, s, hn, ht, ?_⟩
  rcases hside with e' | e'
  · exact Or.inl ⟨v, ⟨s, hn, e'⟩, e⟩
  · exact Or.inr ⟨v, ⟨s, hn, e'⟩, e⟩

/-- **Pairing a side with the first present.**  If the first occurrence is stamped at the start time, a reading
before it is a reading of the first present, and conversely.  The premise is about the case; an exact log whose
first entry is at the start time supplies it (`Hist.step_of_log`). -/
theorem before_zero_iff_first {h : HistCase D Ev a c} {st : Step T O V} (hst : h.hist.stepList[0]? = some st)
    (ht : st.time = a) (sub : S) (val : C.Val sub) :
    h.Reading C ⟨sub, Window.before 0⟩ val ↔ h.Reading C ⟨sub, Window.first⟩ val := by
  have hpre : st.pre = h.start := Hist.pre_of_first_step_at_start h.hist hst ht
  constructor
  · rintro ⟨v, ⟨st', hst', ev⟩, e⟩
    have est : st' = st := Option.some.inj (hst'.symm.trans hst)
    have hv : v = h.start := by rw [ev, est, hpre]
    exact ⟨v, hv, e⟩
  · rintro ⟨v, hv, e⟩
    have hv' : v = h.start := hv
    exact ⟨v, ⟨st, hst, hv'.trans hpre.symm⟩, e⟩

/-! ### Recovery from the retained record -/

/-- **A reading on a channel that factors through the key is recovered from the retained record.**  Every
window. -/
theorem reading_iff_sees (π : V → K) (q : Selector S T) (g : K → C.Val q.subject)
    (hg : ∀ v, C.read q.subject v = g (π v)) (h : HistCase D Ev a c) (val : C.Val q.subject) :
    h.Reading C q val ↔ ∃ k, (h.hist.retained π).Sees q.window k ∧ g k = val := by
  constructor
  · rintro ⟨v, hv, e⟩
    exact ⟨π v, (Hist.sees_retained_iff π h.hist q.window (π v)).2 ⟨v, hv, rfl⟩, (hg v).symm.trans e⟩
  · rintro ⟨k, hk, e⟩
    obtain ⟨v, hv, ek⟩ := (Hist.sees_retained_iff π h.hist q.window k).1 hk
    exact ⟨v, hv, (hg v).trans ((congrArg g ek).trans e)⟩

/-- The all-read observation, recovered from the retained record. -/
theorem readsOnly_iff_sees (π : V → K) (q : Selector S T) (g : K → C.Val q.subject)
    (hg : ∀ v, C.read q.subject v = g (π v)) (P : C.Val q.subject → Prop) (h : HistCase D Ev a c) :
    readsOnly C q P h ↔ ∀ k, (h.hist.retained π).Sees q.window k → P (g k) := by
  constructor
  · intro hall k hk
    exact hall (g k) ((reading_iff_sees C π q g hg h (g k)).2 ⟨k, hk, rfl⟩)
  · intro hall val hr
    obtain ⟨k, hk, e⟩ := (reading_iff_sees C π q g hg h val).1 hr
    exact e ▸ hall k hk

/-- Occupancy is read off the retained record, at every key. -/
theorem occupies_iff_sees (π : V → K) (win : Window T) (h : HistCase D Ev a c) :
    occupies win h ↔ ∃ k, (h.hist.retained π).Sees win k :=
  ⟨fun ⟨v, hv⟩ => ⟨π v, (Hist.sees_retained_iff π h.hist win (π v)).2 ⟨v, hv, rfl⟩⟩,
    fun ⟨k, hk⟩ => by
      obtain ⟨v, hv, -⟩ := (Hist.sees_retained_iff π h.hist win k).1 hk
      exact ⟨v, hv⟩⟩

/-! ### The retained readings of a case -/

/-- **The retained readings of a case at the key `π`**: what its retained record shows through each window. -/
def seen (π : V → K) (h : HistCase D Ev a c) : Window T → K → Prop := (h.hist.retained π).Sees

/-- The retained readings are the retained values of the eligible presents. -/
theorem seen_iff (π : V → K) (h : HistCase D Ev a c) (win : Window T) (k : K) :
    h.seen π win k ↔ ∃ v, h.hist.Eligible win v ∧ π v = k :=
  Hist.sees_retained_iff π h.hist win k

/-- **Equal retained readings give equal readings on every channel through the key.** -/
theorem reading_congr_of_seen (π : V → K) {h h' : HistCase D Ev a c} (e : h.seen π = h'.seen π) (q : Selector S T)
    (g : K → C.Val q.subject) (hg : ∀ v, C.read q.subject v = g (π v)) (val : C.Val q.subject) :
    h.Reading C q val ↔ h'.Reading C q val := by
  rw [reading_iff_sees C π q g hg h val, reading_iff_sees C π q g hg h' val]
  show (∃ k, h.seen π q.window k ∧ g k = val) ↔ ∃ k, h'.seen π q.window k ∧ g k = val
  rw [e]

/-- Equal retained readings give equal all-read observations on every channel through the key. -/
theorem readsOnly_congr_of_seen (π : V → K) {h h' : HistCase D Ev a c} (e : h.seen π = h'.seen π)
    (q : Selector S T) (g : K → C.Val q.subject) (hg : ∀ v, C.read q.subject v = g (π v))
    (P : C.Val q.subject → Prop) : readsOnly C q P h ↔ readsOnly C q P h' :=
  ⟨fun hall val hr => hall val ((reading_congr_of_seen C π e q g hg val).2 hr),
    fun hall val hr => hall val ((reading_congr_of_seen C π e q g hg val).1 hr)⟩

/-- Equal retained readings give equal occupancy of every window. -/
theorem occupies_congr_of_seen (π : V → K) {h h' : HistCase D Ev a c} (e : h.seen π = h'.seen π) (win : Window T) :
    occupies win h ↔ occupies win h' := by
  rw [occupies_iff_sees π win h, occupies_iff_sees π win h']
  show (∃ k, h.seen π win k) ↔ ∃ k, h'.seen π win k
  rw [e]

/-- **Equal retained readings give the same number of occurrences**: the sided windows are among the six.
(Adopted from the delta check of the separated review, probe `Q21`.) -/
theorem ops_length_of_seen (π : V → K) {h h' : HistCase D Ev a c} (e : h.seen π = h'.seen π) :
    h.ops.length = h'.ops.length := by
  have key : ∀ n, n < h.ops.length ↔ n < h'.ops.length := fun n => by
    rw [← occupies_before_iff h n, ← occupies_before_iff h' n]
    exact occupies_congr_of_seen π e (Window.before n)
  rcases Nat.lt_trichotomy h.ops.length h'.ops.length with hlt | heq | hgt
  · exact absurd ((key _).2 hlt) (Nat.lt_irrefl _)
  · exact heq
  · exact absurd ((key _).1 hgt) (Nat.lt_irrefl _)

/-- Cases with the same start, stop, visits and occurrences have the same retained readings at every key. -/
theorem seen_congr (π : V → K) {h h' : HistCase D Ev a c} (hs : h.start = h'.start) (he : h.stop = h'.stop)
    (hv : ∀ t v, h.hist.Visits t v ↔ h'.hist.Visits t v) (hst : h.hist.stepList = h'.hist.stepList) :
    h.seen π = h'.seen π := by
  funext win k
  apply propext
  rw [seen_iff, seen_iff]
  exact ⟨fun ⟨v, hx, e⟩ => ⟨v, (eligible_congr_of_steps hs he hv hst win v).1 hx, e⟩,
    fun ⟨v, hx, e⟩ => ⟨v, (eligible_congr_of_steps hs he hv hst win v).2 hx, e⟩⟩

/-! ### The Dynamics13 observations as instances -/

/-- A Dynamics13 sample at an instant, at exact resolution, is a report at the `at` window. -/
theorem sample_iff_reports (sub : S) (τ : T) (val : C.Val sub) (h : HistCase D Ev a c) :
    HistCase.sample τ (C.read sub) id val h ↔ reports C ⟨sub, Window.at τ⟩ val h :=
  Iff.rfl

/-- Dynamics13 `throughout` for a condition on one channel is an all-read at the `span` window. -/
theorem throughout_iff_readsOnly (sub : S) (s e : T) (P : C.Val sub → Prop) (h : HistCase D Ev a c) :
    HistCase.throughout s e (fun v => P (C.read sub v)) h ↔ readsOnly C ⟨sub, Window.span s e⟩ P h := by
  rw [readsOnly_iff]
  exact ⟨fun ht v ⟨τ, h1, h2, hv⟩ => ht τ v h1 h2 hv, fun hr τ v h1 h2 hv => hr v ⟨τ, h1, h2, hv⟩⟩

/-- A report of the Dynamics13 start probe, at exact resolution, is a report at the `first` window. -/
theorem startProbe_reports_iff (sub : S) (val : C.Val sub) (h : HistCase D Ev a c) :
    (HistCase.startProbe (D := D) (Ev := Ev) (a := a) (c := c) sub (C.read sub) id).reports val h ↔
      reports C ⟨sub, Window.first⟩ val h :=
  ⟨fun e => ⟨h.start, rfl, e⟩, fun ⟨_, hv, e⟩ => by
    have hv' : _ = h.start := hv
    rw [hv'] at e
    exact e⟩

/-- A report of the Dynamics13 stop probe, at exact resolution, is a report at the `last` window. -/
theorem stopProbe_reports_iff (sub : S) (val : C.Val sub) (h : HistCase D Ev a c) :
    (HistCase.stopProbe (D := D) (Ev := Ev) (a := a) (c := c) sub (C.read sub) id).reports val h ↔
      reports C ⟨sub, Window.last⟩ val h :=
  ⟨fun e => ⟨h.stop, rfl, e⟩, fun ⟨_, hv, e⟩ => by
    have hv' : _ = h.stop := hv
    rw [hv'] at e
    exact e⟩

/-- **The Dynamics13 probe of a selector.**  Its quantity is the reading relation at the selector; its `subject`
and `stamp` are computed from the same selector.  The labels do not determine the selector: `first` and `at a`
get the same stamp and can read different relations, and all sides are `untimed` (separated review, probe
`P06`). -/
def selProbe (q : Selector S T) :
    Probe (HistCase D Ev a c) S T (C.Val q.subject → Prop) (C.Val q.subject → Prop) :=
  ⟨q.subject, q.window.stamp a c, fun h => h.Reading C q, id⟩

theorem selProbe_subject (q : Selector S T) :
    (selProbe (D := D) (Ev := Ev) (a := a) (c := c) C q).subject = q.subject := rfl

theorem selProbe_stamp (q : Selector S T) :
    (selProbe (D := D) (Ev := Ev) (a := a) (c := c) C q).stamp = q.window.stamp a c := rfl

/-- The reported value of a selector's probe is the whole reading relation. -/
theorem selProbe_reports_iff (q : Selector S T) (R : C.Val q.subject → Prop) (h : HistCase D Ev a c) :
    (selProbe C q).reports R h ↔ h.Reading C q = R :=
  Iff.rfl

/-! ### Log premises -/

/-- The exact log (`HistCase.log`) is sound and complete. -/
theorem logged_and_complete_of_log {l : List (T × O)} {h : HistCase D Ev a c} (hl : log l h) :
    logged l h ∧ logComplete l h :=
  ⟨logged_of_log hl, fun _ he => (show h.ops = l from hl) ▸ he⟩

/-- **Non-occurrence uses completeness only.** -/
theorem not_occurs_of_complete {P : T → O → Prop} {l : List (T × O)} {h : HistCase D Ev a c}
    (hc : logComplete l h) (hP : ¬ ∃ e, e ∈ l ∧ P e.1 e.2) : ¬ h.occurs P :=
  fun ⟨e, he, hPe⟩ => hP ⟨e, hc e he, hPe⟩

/-- **The exact typed log is read off the retained word**, at every key (inherited `opsOf`). -/
theorem log_iff_opsOf_word (π : V → K) (l : List (T × O)) (h : HistCase D Ev a c) :
    log l h ↔ opsOf (h.hist.word π) = l := by
  show h.hist.ops = l ↔ opsOf (h.hist.word π) = l
  rw [Hist.opsOf_word π h.hist]

end HistCase

/-! ## From an invariant to a finding -/

section Maintain
variable {a c : T} {M : Model (HistCase D Ev a c)} {o : Obs (HistCase D Ev a c)}

/-- **Invariant to finding.**  Premises: every admissible segment carries `Inv` from its start to each of its
instants; every typed step preserves it; on every surviving case the start present satisfies it at the start time;
on `[s, e]` it implies `P`; one surviving case is in hand.  Conclusion: `P` at every present visited during
`[s, e]` is determined true.  The step from the invariant to the visited presents is Dynamics13's
`Hist.maintains`. -/
theorem determinedTrue_throughout_of_maintains {Inv : T → V → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → Inv a (p a) → ∀ t, a ≤ t → t ≤ b → Inv t (p t))
    (hev : ∀ {t : T} {op : O} {x z : V}, Ev op x z → Inv t x → Inv t z)
    (h0 : ∀ h, M.Adm h → o h → Inv a h.start) {s e : T} {P : V → Prop}
    (hP : ∀ t v, s ≤ t → t ≤ e → Inv t v → P v) (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀) (ho : o h₀) :
    DeterminedTrue M o (HistCase.throughout s e P) :=
  DeterminedTrue.intro h₀ hadm ho fun h hm hoh τ v h1 h2 hv =>
    hP τ v h1 h2
      (Hist.maintains (Inv := Inv) (fun hab hp hI => hseg hab hp hI) (fun hE hI => hev hE hI) h.hist
        (h0 h hm hoh) τ v hv)

/-- **Invariant to finding, with named exceptions.**  The step premise is assumed only for operations outside
`Pex`; in exchange every surviving case must have no occurrence of an operation in `Pex` (for instance by a
complete log: `HistCase.not_occurs_of_complete`).  Through Dynamics13's `Hist.visits_inv_or_occurs`. -/
theorem determinedTrue_throughout_of_maintains_except {Inv : T → V → Prop} {Pex : O → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → Inv a (p a) → ∀ t, a ≤ t → t ≤ b → Inv t (p t))
    (hev : ∀ {t : T} {op : O} {x z : V}, Ev op x z → ¬ Pex op → Inv t x → Inv t z)
    (h0 : ∀ h, M.Adm h → o h → Inv a h.start)
    (hfree : ∀ h, M.Adm h → o h → ¬ h.occurs fun _ op => Pex op) {s e : T} {P : V → Prop}
    (hP : ∀ t v, s ≤ t → t ≤ e → Inv t v → P v) (h₀ : HistCase D Ev a c) (hadm : M.Adm h₀) (ho : o h₀) :
    DeterminedTrue M o (HistCase.throughout s e P) :=
  DeterminedTrue.intro h₀ hadm ho fun h hm hoh τ v h1 h2 hv => by
    rcases Hist.visits_inv_or_occurs (Inv := Inv) (P := Pex) (fun hab hp hI => hseg hab hp hI)
        (fun hE hn hI => hev hE hn hI) h.hist (h0 h hm hoh) with hall | hocc
    · exact hP τ v h1 h2 (hall τ v hv)
    · exact absurd hocc (hfree h hm hoh)

end Maintain

end Histories

/-! ## Findings on the image of a family -/

section Image
variable {C : Type u} {C' : Type v}

/-- **The image family**: the images under `f` of the admissible cases. -/
def Model.image (M : Model C) (f : C → C') : Model C' := ⟨fun c' => ∃ c, M.Adm c ∧ f c = c'⟩

variable (M : Model C) (f : C → C')

theorem Model.image_exists (P : C' → Prop) : (∃ c', (M.image f).Adm c' ∧ P c') ↔ ∃ c, M.Adm c ∧ P (f c) :=
  ⟨fun ⟨_, ⟨c, hc, e⟩, hP⟩ => ⟨c, hc, e ▸ hP⟩, fun ⟨c, hc, hP⟩ => ⟨f c, ⟨c, hc, rfl⟩, hP⟩⟩

theorem Model.image_forall (P : C' → Prop) : (∀ c', (M.image f).Adm c' → P c') ↔ ∀ c, M.Adm c → P (f c) :=
  ⟨fun h c hc => h (f c) ⟨c, hc, rfl⟩, fun h _ ⟨c, hc, e⟩ => e ▸ h c hc⟩

variable (o' : Obs C') (φ' : C' → Prop)

theorem impossible_image_iff : Impossible (M.image f) o' ↔ Impossible M (fun c => o' (f c)) := by
  rw [impossible_iff, impossible_iff]
  exact (Model.image_forall M f fun c' => o' c' → False)

theorem determinedTrue_image_iff :
    DeterminedTrue (M.image f) o' φ' ↔ DeterminedTrue M (fun c => o' (f c)) (fun c => φ' (f c)) := by
  rw [determinedTrue_iff, determinedTrue_iff]
  exact and_congr (Model.image_exists M f o') (Model.image_forall M f fun c' => o' c' → φ' c')

theorem determinedFalse_image_iff :
    DeterminedFalse (M.image f) o' φ' ↔ DeterminedFalse M (fun c => o' (f c)) (fun c => φ' (f c)) := by
  rw [determinedFalse_iff, determinedFalse_iff]
  exact and_congr (Model.image_exists M f o') (Model.image_forall M f fun c' => o' c' → ¬ φ' c')

theorem mixed_image_iff : Mixed (M.image f) o' φ' ↔ Mixed M (fun c => o' (f c)) (fun c => φ' (f c)) := by
  rw [mixed_iff, mixed_iff]
  exact and_congr (Model.image_exists M f fun c' => o' c' ∧ φ' c') (Model.image_exists M f fun c' => o' c' ∧ ¬ φ' c')

/-- **A record and a question that are functions of the image have, on the family, the finding of the image
family**, with the same tag.  True for every map `f`. -/
theorem finding_image_iff (v : Verdict) :
    Finding (M.image f) o' φ' v ↔ Finding M (fun c => o' (f c)) (fun c => φ' (f c)) v := by
  cases v with
  | impossible => rw [finding_impossible_iff, finding_impossible_iff]; exact impossible_image_iff M f o'
  | yes => rw [finding_yes_iff, finding_yes_iff]; exact determinedTrue_image_iff M f o' φ'
  | no => rw [finding_no_iff, finding_no_iff]; exact determinedFalse_image_iff M f o' φ'
  | mixed => rw [finding_mixed_iff, finding_mixed_iff]; exact mixed_image_iff M f o' φ'

end Image

section RetainedFindings
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {a c : T}

/-- **Findings on retained readings.**  For a record and a question that are functions of the retained readings
at the key `π`, the finding on the actual histories is the finding on the family of their retained readings. -/
theorem finding_seen_iff (M : Model (HistCase D Ev a c)) (π : V → K) (o' : Obs (Window T → K → Prop))
    (φ' : (Window T → K → Prop) → Prop) (v : Verdict) :
    Finding (M.image (HistCase.seen π)) o' φ' v ↔
      Finding M (fun h => o' (h.seen π)) (fun h => φ' (h.seen π)) v :=
  finding_image_iff M (HistCase.seen π) o' φ' v

/-- **Findings on retained records.**  For a record and a question that are functions of the retained record at
the key `π`, the finding on the actual histories is the finding on the family of their retained records. -/
theorem finding_retained_iff (M : Model (HistCase D Ev a c)) (π : V → K) (o' : Obs (Retained T K O))
    (φ' : Retained T K O → Prop) (v : Verdict) :
    Finding (M.image fun h => h.hist.retained π) o' φ' v ↔
      Finding M (fun h => o' (h.hist.retained π)) (fun h => φ' (h.hist.retained π)) v :=
  finding_image_iff M (fun h => h.hist.retained π) o' φ' v

/-- **A question that is a function of the retained record has an answer key for it** (inherited
`Cascade.AnswerKey.HasAnswerKey`), on every model of history cases.  The same holds for any map in place of the
retained record. -/
theorem retained_hasAnswerKey (M : Model (HistCase D Ev a c)) (π : V → K) (φ' : Retained T K O → Prop) :
    Cascade.AnswerKey.HasAnswerKey M.family (fun h : HistCase D Ev a c => h.hist.retained π)
      (fun h => φ' (h.hist.retained π)) :=
  ⟨φ', fun _ => rfl⟩

/-- Hence it is determined by the retained record: no fiber of the retained record is mixed. -/
theorem retained_no_mixed (M : Model (HistCase D Ev a c)) (π : V → K) (φ' : Retained T K O → Prop)
    (ρ : Retained T K O) :
    ¬ Mixed M (Obs.reading (fun h : HistCase D Ev a c => h.hist.retained π) ρ) (fun h => φ' (h.hist.retained π)) := by
  rintro ⟨⟨c₁, h₁, p₁⟩, ⟨c₂, h₂, p₂⟩⟩
  have e₁ : c₁.hist.retained π = ρ := h₁.2
  have e₂ : c₂.hist.retained π = ρ := h₂.2
  apply p₂
  show φ' (c₂.hist.retained π)
  rw [e₂, ← e₁]
  exact p₁

/-! ## A supplied word through the six windows -/

/-- **A realized supplied word, anchored at its start, shows through every window what the tracking history's
retained record shows.**  `first` and `last` use the realization; the other windows use `Tracks`. -/
theorem Tracks.sees_iff {π : V → K} {ms : List (OpPiece T K O)} {x y : V} {h : Hist D Ev a c x y}
    (ht : Tracks π ms h) (hr : OpRealizes D Ev π ms x y) (win : Window T) (k : K) :
    (Retained.mk a (π x) ms).Sees win k ↔ (h.retained π).Sees win k := by
  have hat : ∀ τ, ReadsFrom a (π x) ms τ k ↔ ReadsFrom a (π x) (h.word π) τ k := fun τ =>
    (ht.readsFrom τ k).trans (Hist.readsFrom_word_iff π h τ k).symm
  cases win with
  | first =>
    show k = firstVal (π x) ms ↔ k = firstVal (π x) (h.word π)
    rw [firstVal_of_realizes ms x y hr, Hist.firstVal_word π h]
  | last =>
    show k = lastVal (π x) ms ↔ k = lastVal (π x) (h.word π)
    rw [lastVal_of_realizes ms x y hr, Hist.lastVal_word π h]
  | «at» t => exact hat t
  | span s e =>
    exact ⟨fun ⟨τ, h1, h2, hx⟩ => ⟨τ, h1, h2, (hat τ).1 hx⟩, fun ⟨τ, h1, h2, hx⟩ => ⟨τ, h1, h2, (hat τ).2 hx⟩⟩
  | before n =>
    show (∃ st, (Readings.evts ms)[n]? = some st ∧ k = st.pre) ↔ ∃ st, (Readings.evts (h.word π))[n]? = some st ∧ k = st.pre
    rw [ht.evts]
  | after n =>
    show (∃ st, (Readings.evts ms)[n]? = some st ∧ k = st.post) ↔ ∃ st, (Readings.evts (h.word π))[n]? = some st ∧ k = st.post
    rw [ht.evts]

/-- The same in terms of eligible presents. -/
theorem sees_supplied_iff {π : V → K} {ms : List (OpPiece T K O)} {x y : V} {h : Hist D Ev a c x y}
    (ht : Tracks π ms h) (hr : OpRealizes D Ev π ms x y) (win : Window T) (k : K) :
    (Retained.mk a (π x) ms).Sees win k ↔ ∃ v, h.Eligible win v ∧ π v = k :=
  (ht.sees_iff hr win k).trans (Hist.sees_retained_iff π h win k)

/-- **Supplied word to actual history, all six windows.**  A time-chained realized word has an actual history with
the same timed operations such that the word, anchored at its start, shows through every window exactly the
retained values of the history's eligible presents. -/
theorem hist_of_realizes_sees {π : V → K} (ms : List (OpPiece T K O)) (x y : V)
    (hc : KChain a (ms.map OpPiece.forget) c) (hr : OpRealizes D Ev π ms x y) :
    ∃ h : Hist D Ev a c x y, h.ops = opsOf ms ∧
      ∀ win k, (Retained.mk a (π x) ms).Sees win k ↔ ∃ v, h.Eligible win v ∧ π v = k := by
  obtain ⟨h, ht⟩ := hist_of_realizes_tracks ms a c x y hc hr
  exact ⟨h, ht.ops, sees_supplied_iff ht hr⟩

end RetainedFindings

end ASIMath.Inquiry
