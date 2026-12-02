import ASIDyn.Dynamics07.Math.Record
import ASIDyn.Dynamics12.Math.Readings

/-!
# ASIDyn.Dynamics12.Math.ActualHistory — a word at the identity key presents an actual history

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 construction.  Generic.  No direct Mathlib import.

## Two different questions

Dynamics07 (`RecordBridge.attain`) asks, of a formed START `x`: which pairs (labelled word, retained end) are
attainable from `x`?  Its cases are starts and its answer is a SET of futures.

An inspection asks, of the history that actually happened: did the condition occur in it?  Its cases are
HISTORIES and its answer is a truth value.

This file supplies the cases of the second question in the vocabulary of the first.  At the identity key
`π = id` a realized labelled word records the actual present on every segment and both actual presents of every
typed operation, and consecutive pieces share one present.  So:

* `Lawful D Ev a c w`: the word `w`, read at the identity key, is time-chained from `a` to `c` and realized by
  some start and end.  A lawful word **presents** an actual history case over `[a, c]`.  It is a presentation,
  not the history: changing a profile outside its interval, or splitting a segment, gives a different lawful
  word with the same readings at every time.  Records and questions on history cases should therefore be
  functions of the readings (`Readings.Reads`) or of the typed-operation skeleton (`opsOf`); those used in
  `Interp` are.
* `start_unique`, `end_unique`: a nonempty word at the identity key has ONE actual start and ONE actual end over
  all its realizations (`end_unique` is the inherited `end_key_unique`).
* `lawful_iff_attained`: the lawful words are exactly the first components of the Dynamics07 question at the
  identity key, over all starts, for the class of all words.  This is the explicit map from attainable labelled
  words to presentations of history cases: `Prod.fst`, at the identity key.
* `realizes_retain`, `attain_retain`: a realization at the identity key is a realization of the retained word
  at ANY key through the same presents, so an attainable word at the identity key maps to an attainable word
  at the key `π` by `Readings.retain π`.  This is the explicit map downwards.  No map upwards is given or
  claimed.
* `lawful_run`: a lawful word yields a timed `Run`, by the inherited erasure and time chain (`opRealizes_run`).
  `Run` is an endpoint relation; it does not carry the word.
* `lawful_covered`: with `a ≠ c`, a lawful word is read at every time of `[a, c]`.

## The identity key fits trivially

`segFit_id`, `opFitAt_id`, `classFit_id`: at the identity key equal keys are equal presents, so the Dynamics07
premises hold for every dynamics.  `attain_id_determines`, `attain_id_hasAnswerKey`: the full start determines
its set of attainable words.  That verdict has no content beyond "the start is the start" (every question is
determined by the identity record).  It is stated only so that the set it determines can be inspected.  A
Dynamics07 instance with content is in `Interp.FurnaceAttainable` (`noBlower_determines`).

Scope.  Nothing here says a coarser key fits.  Fitting at the identity key gives no fitting at a key that
forgets something.

(`start_unique` and `realizes_retain` are adopted from the separated review, `REVIEW_DYN12_A`, probes `P02` and
`P07`, made generic.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.ActualHistory

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge ASIMath.Dynamics.Readings

universe u v w z

section Identity
variable {T : Type u} {V : Type v} {O : Type z} [LE T] [Std.IsLinearOrder T]

/-- Segments fit at the identity key: the witnessed segment itself starts at the given present. -/
theorem segFit_id (D : Dyn T V) : SegFit D (id : V → V) := by
  intro a c p _ hp x' _ hπ
  have e : p a = x' := hπ.symm
  exact ⟨p, hp, e, fun _ _ _ => rfl⟩

/-- Every operation replays at the identity key. -/
theorem opFitAt_id (D : Dyn T V) (Ev : O → V → V → Prop) (o : O) : OpFitAt D Ev (id : V → V) o := by
  intro x y x' hE _ hπ
  have e : x' = x := hπ
  rw [e]
  exact ⟨y, hE, rfl⟩

/-- Every class fits at the identity key. -/
theorem classFit_id (D : Dyn T V) (Ev : O → V → V → Prop) (W : List (OpPiece T V O) → Prop) :
    ClassFit D Ev (id : V → V) W :=
  fun ms _ => wordFit_of_opFit (opFitAt_id D Ev) ms

variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-- The full start has an answer key for its attainable words (Dynamics07, identity key; no content). -/
theorem attain_id_hasAnswerKey (hEv : ∀ o x y, Ev o x y → D.E x y) (a c : T)
    (W : List (OpPiece T V O) → Prop) :
    Cascade.AnswerKey.HasAnswerKey (formedStarts D) (id : V → V) (attain D Ev id a c W) :=
  attain_hasAnswerKey_formed hEv (segFit_id D) (classFit_id D Ev W) a c

/-- The full start determines its attainable words (Dynamics07, identity key; no content). -/
theorem attain_id_determines (hEv : ∀ o x y, Ev o x y → D.E x y) (a c : T)
    (W : List (OpPiece T V O) → Prop) :
    Cascade.Determination.Determines (formedStarts D) (id : V → V) (attain D Ev id a c W) :=
  attain_determines_formed hEv (segFit_id D) (classFit_id D Ev W) a c

/-- **A presentation of an actual history case over `[a, c]`**: a word that, read at the identity key, is
time-chained from `a` to `c` and realized from some start to some end. -/
def Lawful (D : Dyn T V) (Ev : O → V → V → Prop) (a c : T) (w : List (OpPiece T V O)) : Prop :=
  KChain a (w.map OpPiece.forget) c ∧ ∃ x y : V, OpRealizes D Ev (id : V → V) w x y

variable {a c : T} {w : List (OpPiece T V O)}

/-- **A nonempty word at the identity key has one actual start.** -/
theorem start_unique (hne : w ≠ []) {x y x' y' : V} (h : OpRealizes D Ev (id : V → V) w x y)
    (h' : OpRealizes D Ev (id : V → V) w x' y') : x = x' := by
  cases w with
  | nil => exact absurd rfl hne
  | cons m ms =>
    cases m with
    | seg a b q =>
      obtain ⟨p, hab, -, hpa, hag, -⟩ := h
      obtain ⟨p', -, -, hpa', hag', -⟩ := h'
      have e1 : p a = q a := hag a (tle_refl a) hab
      have e2 : p' a = q a := hag' a (tle_refl a) hab
      rw [← hpa, ← hpa', e1, e2]
    | evt a o k l =>
      obtain ⟨_, _, hk, _⟩ := h
      obtain ⟨_, _, hk', _⟩ := h'
      exact (show x = k from hk).trans (show x' = k from hk').symm

/-- **A nonempty word at the identity key has one actual end** (inherited `end_key_unique`). -/
theorem end_unique (hne : w ≠ []) {x y x' y' : V} (h : OpRealizes D Ev (id : V → V) w x y)
    (h' : OpRealizes D Ev (id : V → V) w x' y') : y = y' :=
  end_key_unique (π := (id : V → V)) w x y x' y' hne h h'

/-- A member of the Dynamics07 question at the identity key is a lawful word. -/
theorem lawful_of_attain {W : List (OpPiece T V O) → Prop} {x : V} {m : List (OpPiece T V O) × V}
    (h : m ∈ attain D Ev (id : V → V) a c W x) : Lawful D Ev a c m.1 := by
  obtain ⟨-, hc, y, hR, -⟩ := h
  exact ⟨hc, x, y, hR⟩

/-- **The lawful words are the attainable words at the identity key, over all starts.** -/
theorem lawful_iff_attained :
    Lawful D Ev a c w ↔ ∃ x y : V, (w, y) ∈ attain D Ev (id : V → V) a c (fun _ => True) x := by
  constructor
  · intro h
    obtain ⟨hc, x, y, hR⟩ := h
    exact ⟨x, y, mem_attain.2 ⟨trivial, hc, y, hR, rfl⟩⟩
  · intro h
    obtain ⟨x, y, h⟩ := h
    exact lawful_of_attain h

/-- **A realization at the identity key is a realization of the retained word at any key**, through the same
presents. -/
theorem realizes_retain {K : Type w} (π : V → K) : ∀ (w : List (OpPiece T V O)) (x y : V),
    OpRealizes D Ev (id : V → V) w x y → OpRealizes D Ev π (retain π w) x y
  | [], _, _, h => h
  | OpPiece.seg a b q :: ms, _, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
    exact ⟨p, hab, hp, hpa, fun t h1 h2 => congrArg π (hag t h1 h2), realizes_retain π ms (p b) y hr⟩
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, hE, hk, hl, hr⟩ := h
    exact ⟨z, hE, congrArg π (show x = k from hk), congrArg π (show z = l from hl),
      realizes_retain π ms z y hr⟩

/-- **The map from attainable words at the identity key to attainable words at the key `π`**: retain the word
and the end. -/
theorem attain_retain {K : Type w} (π : V → K) {W : List (OpPiece T V O) → Prop} {x : V}
    {m : List (OpPiece T V O) × V} (h : m ∈ attain D Ev (id : V → V) a c W x) :
    (retain π m.1, π m.2) ∈ attain D Ev π a c (fun _ => True) x := by
  obtain ⟨-, hc, y, hR, hy⟩ := h
  have hy' : y = m.2 := hy
  rw [← hy']
  exact mem_attain.2 ⟨trivial, (retain_chain π m.1 a c).2 hc, y, realizes_retain π m.1 x y hR, rfl⟩

/-- **A lawful word yields a timed run**, by the inherited erasure and time chain. -/
theorem lawful_run (hEv : ∀ o x y, Ev o x y → D.E x y) (h : Lawful D Ev a c w) :
    ∃ x y : V, OpRealizes D Ev (id : V → V) w x y ∧ Run D a c x y := by
  obtain ⟨hc, x, y, hR⟩ := h
  exact ⟨x, y, hR, opRealizes_run hEv w a c x y hc hR⟩

/-- Over a span with distinct ends a lawful word is not empty. -/
theorem lawful_ne_nil (hac : a ≠ c) (h : Lawful D Ev a c w) : w ≠ [] := by
  intro e
  rw [e] at h
  exact hac h.1

/-- **A lawful word over a span with distinct ends is read at every time of the span.** -/
theorem lawful_covered (hac : a ≠ c) (h : Lawful D Ev a c w) {t : T} (h1 : a ≤ t) (h2 : t ≤ c) :
    ∃ k, Reads w t k :=
  covered w a c h.1 (lawful_ne_nil hac h) t h1 h2

/-- The actual start of a lawful word over a span with distinct ends is read at the first instant. -/
theorem lawful_start_read (hac : a ≠ c) (hc : KChain a (w.map OpPiece.forget) c) {x y : V}
    (hR : OpRealizes D Ev (id : V → V) w x y) : Reads w a x :=
  start_read hR hc (lawful_ne_nil hac ⟨hc, x, y, hR⟩)

end Identity

end ASIMath.Dynamics.ActualHistory
