import ASIDyn.Dynamics14.Math.Bridge

/-!
# ASIDyn.Dynamics14.Math.Sides — the two sides of an operation occurrence, and the first and last present

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 construction.  Generic.

## Why this file exists

`Readings.Reads w t k` admits ANY reading at the timestamp `t`.  At the instant of an operation the present before
it and the present after it are both read there, and so are the presents of any other operation with the same
stamp.  `Reads` does not say which is which.  A reading that names a side has to name an occurrence.

## Objects

* `Step T O V`: one occurrence with its stamp, its operation, the present before and the present after.
* `Hist.stepList h`: the occurrences of an actual history, in order, with their actual junction presents.  An
  occurrence is selected by its position `n` in this list.  The position distinguishes repeated operations with
  the same stamp; the pair (time, operation) does not.
* `Readings.evts w`: the event pieces of a word, in order, with their two readouts.
* `Readings.firstVal k₀ w`, `Readings.lastVal k₀ w`: the first and the last retained value of a word, with the
  retained start value `k₀` supplied for the empty word.

## Results

* `Hist.evts_word`: the event pieces of the retained word are the occurrences of the history read through the key,
  position by position.  So the side-specific readings "retained value before the `n`-th operation" and "after the
  `n`-th operation" are recovered from the retained word at every key.
* `Hist.stepList_stamp`, `Readings.evts_stamp`: dropping the two presents gives the typed log (`Hist.ops`,
  inherited `opsOf`); with the inherited `Hist.opsOf_word` this is one log on both sides.
* **How a requested side is known to exist.**  `Hist.stepList_length`: there are exactly as many occurrences as log
  entries.  `Hist.step_of_log`: on a history whose EXACT log is `l` (`h.ops = l`: the list, with order and
  repetitions), the `n`-th occurrence exists for every `n < l.length`, and its stamp and operation are the `n`-th
  log entry.  `Hist.no_step_of_log`: beyond the exact log there is none.  A log known only to be sound and complete
  as a set of entries does not give this (file `Observe`, `HistCase.logComplete`; instance
  `Interp/Furnace.lean`, `sound_complete_not_exact`).  Without the exact log the existence of the `n`-th occurrence
  is a property of the case.
* **Side-specific against any-visit.**  `Hist.stepList_visits`: both sides of an occurrence are visited at its
  stamp, so a side-specific reading is one of the any-visit readings at that stamp.  The converse is not a theorem:
  an any-visit reading at the stamp may be the other side or a side of another occurrence (checked in the two
  interpretation files).
* `Hist.firstVal_word`, `Hist.lastVal_word`: the first and last retained values of the retained word are the
  retained values of the start and stop presents, for every history (the empty one through the supplied `k₀`).
* `Hist.mem_stepList_iff`: membership in `stepList` is the Dynamics13 relation `Hist.Steps`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

universe u v w z

/-- **One operation occurrence**: its stamp, its operation, the value before and the value after. -/
structure Step (T : Type u) (O : Type z) (V : Type v) : Type (max u v z) where
  time : T
  op : O
  pre : V
  post : V

namespace Step
variable {T : Type u} {O : Type z} {V : Type v} {K : Type w}

/-- The occurrence read through a key. -/
def map (f : V → K) (s : Step T O V) : Step T O K := ⟨s.time, s.op, f s.pre, f s.post⟩

/-- The log entry of the occurrence: stamp and operation, both values dropped. -/
def stamp (s : Step T O V) : T × O := (s.time, s.op)

theorem map_stamp (f : V → K) (s : Step T O V) : (s.map f).stamp = s.stamp := rfl

end Step

namespace Readings

section Words
variable {T : Type u} {K : Type w} {O : Type z}

/-- **The event pieces of a word**, in order, with their two readouts. -/
def evts : List (OpPiece T K O) → List (Step T O K)
  | [] => []
  | OpPiece.seg _ _ _ :: ms => evts ms
  | OpPiece.evt a o k l :: ms => ⟨a, o, k, l⟩ :: evts ms

/-- Dropping the readouts of the event pieces gives the inherited typed log. -/
theorem evts_stamp : ∀ w : List (OpPiece T K O), (evts w).map Step.stamp = opsOf w
  | [] => rfl
  | OpPiece.seg _ _ _ :: ms => evts_stamp ms
  | OpPiece.evt a o _ _ :: ms => congrArg (fun l => (a, o) :: l) (evts_stamp ms)

/-- **The first retained value of a word**: the value at the start of its first piece; the supplied `k₀` for the
empty word. -/
def firstVal (k₀ : K) : List (OpPiece T K O) → K
  | [] => k₀
  | OpPiece.seg a _ q :: _ => q a
  | OpPiece.evt _ _ k _ :: _ => k

/-- **The last retained value of a word**: the value at the end of its last piece; the supplied `k₀` for the empty
word. -/
def lastVal (k₀ : K) : List (OpPiece T K O) → K
  | [] => k₀
  | OpPiece.seg _ b q :: ms => lastVal (q b) ms
  | OpPiece.evt _ _ _ l :: ms => lastVal l ms

end Words

section WordReads
variable {T : Type u} {K : Type w} {O : Type z} [LE T]

/-- Both readouts of an event piece are readings of the word at the piece's stamp. -/
theorem evts_reads : ∀ {w : List (OpPiece T K O)} {s : Step T O K}, s ∈ evts w →
    Reads w s.time s.pre ∧ Reads w s.time s.post
  | [], _, hs => absurd hs List.not_mem_nil
  | OpPiece.seg _ _ _ :: ms, _, hs => ⟨Or.inr (evts_reads (w := ms) hs).1, Or.inr (evts_reads (w := ms) hs).2⟩
  | OpPiece.evt a o k l :: ms, s, hs => by
    rcases List.mem_cons.1 hs with e | hs'
    · rw [e]
      exact ⟨Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨Or.inr (evts_reads (w := ms) hs').1, Or.inr (evts_reads (w := ms) hs').2⟩

end WordReads

end Readings

end ASIMath.Dynamics

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings

universe u v w z

section Sides
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

/-- **The occurrences of an actual history**, in order, each with its stamp, operation and the two actual
junction presents. -/
def stepList : {a c : T} → {x y : V} → Hist D Ev a c x y → List (Step T O V)
  | _, _, _, _, done _ _ _ => []
  | _, _, _, _, seg _ _ _ _ rest => stepList rest
  | a, _, x, _, evt (z := z) o _ rest => ⟨a, o, x, z⟩ :: stepList rest

/-- **The event pieces of the retained word are the occurrences read through the key**, position by position. -/
theorem evts_word (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y),
    evts (h.word π) = h.stepList.map (Step.map π)
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => evts_word π rest
  | _, _, _, _, evt _ _ rest => congrArg (List.cons _) (evts_word π rest)

/-- Dropping the two presents of every occurrence gives the timed operations of the history. -/
theorem stepList_stamp : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.stepList.map Step.stamp = h.ops
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => stepList_stamp rest
  | _, _, _, _, evt _ _ rest => congrArg (List.cons _) (stepList_stamp rest)

/-- There are exactly as many occurrences as log entries. -/
theorem stepList_length {a c : T} {x y : V} (h : Hist D Ev a c x y) : h.stepList.length = h.ops.length := by
  rw [← stepList_stamp h, List.length_map]

/-- Membership in `stepList` is the Dynamics13 relation `Steps`. -/
theorem mem_stepList_iff : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V},
    s ∈ h.stepList ↔ h.Steps s.time s.op s.pre s.post
  | _, _, _, _, done _ _ _, _ => ⟨fun hs => absurd hs List.not_mem_nil, fun hs => hs.elim⟩
  | _, _, _, _, seg _ _ _ _ rest, _ => mem_stepList_iff rest
  | _, _, _, _, evt o hE rest, s => by
    constructor
    · intro hs
      rcases List.mem_cons.1 hs with e | hs'
      · rw [e]
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ((mem_stepList_iff rest).1 hs')
    · intro hs
      rcases hs with ⟨h1, h2, h3, h4⟩ | hs'
      · refine List.mem_cons.2 (Or.inl ?_)
        cases s
        simp only at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      · exact List.mem_cons_of_mem _ ((mem_stepList_iff rest).2 hs')

/-- An occurrence is a typed step between its two presents. -/
theorem stepList_ev {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    Ev s.op s.pre s.post :=
  steps_ev h ((mem_stepList_iff h).1 hs)

/-- **Both sides of an occurrence are visited at its stamp.**  So a side-specific reading is one of the any-visit
readings at that stamp. -/
theorem stepList_visits {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    h.Visits s.time s.pre ∧ h.Visits s.time s.post :=
  steps_visits h ((mem_stepList_iff h).1 hs)

/-- The stamp of an occurrence lies in the span. -/
theorem stepList_time {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    a ≤ s.time ∧ s.time ≤ c :=
  visits_time h (stepList_visits h hs).1

/-- Position by position, the stamp and operation of an occurrence are the log entry. -/
theorem stepList_getElem?_stamp {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) :
    (h.stepList[n]?).map Step.stamp = h.ops[n]? := by
  rw [← stepList_stamp h, List.getElem?_map]

/-- Position by position, the event piece of the retained word is the occurrence read through the key. -/
theorem evts_word_getElem? (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (n : Nat) :
    (evts (h.word π))[n]? = (h.stepList[n]?).map (Step.map π) := by
  rw [evts_word π h, List.getElem?_map]

/-- **How a requested side is known to exist: from the exact typed log.**  On a history whose exact log is `l`,
the `n`-th occurrence exists for every position of the log, and its stamp and operation are the `n`-th entry. -/
theorem step_of_log {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)} (hl : h.ops = l) {n : Nat}
    (hn : n < l.length) : ∃ s, h.stepList[n]? = some s ∧ s.stamp = l[n] := by
  have hlen : n < h.stepList.length := by rw [stepList_length h, hl]; exact hn
  refine ⟨h.stepList[n], List.getElem?_eq_getElem hlen, ?_⟩
  have e := stepList_getElem?_stamp h n
  rw [List.getElem?_eq_getElem hlen, hl, List.getElem?_eq_getElem hn] at e
  exact Option.some.inj e

/-- Beyond the exact log there is no occurrence. -/
theorem no_step_of_log {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)} (hl : h.ops = l) {n : Nat}
    (hn : l.length ≤ n) : h.stepList[n]? = none := by
  apply List.getElem?_eq_none
  rw [stepList_length h, hl]
  exact hn

/-- An occurrence selected by position is an occurrence of the history. -/
theorem mem_of_getElem? {a c : T} {x y : V} (h : Hist D Ev a c x y) {n : Nat} {s : Step T O V}
    (hs : h.stepList[n]? = some s) : s ∈ h.stepList :=
  List.mem_of_getElem? hs

/-! ## The first and the last retained value -/

/-- **The first retained value of the retained word is the retained value of the start present**, for every
history. -/
theorem firstVal_word (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y),
    firstVal (π x) (h.word π) = π x
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ hx _ => congrArg π hx
  | _, _, _, _, evt _ _ _ => rfl

/-- **The last retained value of the retained word is the retained value of the stop present**, for every
history. -/
theorem lastVal_word (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y),
    lastVal (π x) (h.word π) = π y
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => lastVal_word π rest
  | _, _, _, _, evt _ _ rest => lastVal_word π rest

end Hist

end Sides

end ASIMath.Inquiry
