import ASIDyn.Dynamics12.Math.Readings
import ASIDyn.Dynamics13.Math.History

/-!
# ASIDyn.Dynamics14.Math.Bridge — the readings of a retained word are the visits of the actual history

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 construction.  Generic over the time order, the presents, the retained key and the operation type.
Dynamics12 and Dynamics13 are imported as provisional overlays; nothing here changes them.

## The question

Dynamics12 reads a labelled word: `Readings.Reads w t k` says some piece of `w` reads the retained value `k` at
time `t` (a segment piece on its closed interval, an event piece both readouts at its instant).  Dynamics13 keeps
the actual history: `Hist.Visits h t v` says the history visits the present `v` at time `t`.  The retained word of a
history is `h.word π`.  This file proves when the two say the same thing.

## Results

* `Hist.readsFrom_word_iff` (**every history, every key**): with the start stamp `a` and the retained start value
  `π x` supplied, `ReadsFrom a (π x) (h.word π) t k ↔ ∃ v, h.Visits t v ∧ π v = k`.
  `ReadsFrom a k₀ w` is `Reads w`, except that the EMPTY word reads `k₀` at `a`.  The anchors are supplied from
  outside the word; `Hist.retained` (file `Observe`) takes them from the history.  For a nonempty word they are not
  read.  On retained words of histories the guard "the word is empty" could be dropped
  (`Hist.readsFrom_word_iff_unguarded`: the start is read at the start time anyway, `Hist.reads_word_start`); it is
  kept so that an anchor adds no reading to a nonempty SUPPLIED word.
* `Hist.reads_word_iff` (**nonempty word**): `Reads (h.word π) t k ↔ ∃ v, h.Visits t v ∧ π v = k`.  No anchor is
  needed: the last `done` of a history with at least one piece is visited at a time and present that its last
  piece already reads.  `Hist.visits_of_reads_word`: the direction from a reading to a visit needs no hypothesis.
* `Hist.reads_word_done`, `Hist.visits_done_self`, `Hist.done_reads_ne_visits` (**the standalone `Hist.done`**):
  its word is empty and reads nothing; the history visits its one formed present at its one instant.  So the
  unanchored statement is false for `done`, and the anchor is exactly what repairs it
  (`Hist.readsFrom_done_iff`).
* `Hist.pieces`, `Hist.word_length`, `Hist.word_ne_nil_iff`, `Hist.word_ne_nil_of_ne`: a word is nonempty exactly
  when the history has a piece; a history whose two end times differ has one.  Nonempty is NOT positive duration:
  `Hist.reads_pointSeg` (one segment of zero length) and `Hist.reads_evtOnly` (one event and nothing else) are
  nonempty histories over a single instant.  The first word reads one value there; the second reads the retained
  values of the two presents of the step, which are two values or one (they coincide when the key does not
  separate the two presents).
* `Hist.someAt_word_iff`, `Hist.allAt_word_iff`, `Hist.sometime_word_iff`, `Hist.onWhole_word_iff`,
  `HistCase.onWhole_iff_throughout`, `HistCase.sometime_iff`: FOR A HISTORY WITH A PIECE (hypothesis
  `h.word π ≠ []` on each), the Dynamics12 predicates on the retained word are the corresponding statements about
  visited presents, for a condition `P` on retained values (that is, a condition `P ∘ π` on presents: one that
  factors through the key).  For `done` the equivalences fail in the directions that need a reading.
* **Occupancy.**  `AllAt` and `OnWhole` hold vacuously where nothing is read.  `Occupied w t` says something is
  read.  `Hist.occupied_word_iff`: a nonempty retained word is occupied exactly on the span `[a, c]`.
  `Hist.allAt_done`: the empty word satisfies `AllAt P` for EVERY `P`, the false condition included
  (`Hist.allAt_false_done`), although the history visits a present.  `Hist.held_of_allAt`,
  `Hist.held_of_onWhole`: with occupancy, an all-read observation is evidence that the condition held at a visited
  present at the time, and at every time of the interval.  `Hist.allAt_outside`: outside the span an all-read
  observation holds for every `P` and is evidence of nothing.  `Hist.held_of_onWhole` over an interval `[s, e]`
  with `¬ s ≤ e` concludes about no time; the interval has to be nonempty for it to say anything.

Scope.  Readings at a key are retained values, not presents.  A condition on presents that does not factor through
the key is not reached by any statement here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.Readings

open ASIMath ASIMath.Dynamics

universe u w z

section Anchored
variable {T : Type u} {K : Type w} {O : Type z} [LE T]

/-- **The anchored reading of a word.**  The word reads `k` at `t`, or the word is empty and `(t, k)` is the
supplied start stamp and retained start value.  The second case is the standalone formed present: a word with no
piece records no time and no value, so both have to be supplied. -/
def ReadsFrom (a : T) (k₀ : K) (w : List (OpPiece T K O)) (t : T) (k : K) : Prop :=
  Reads w t k ∨ (w = [] ∧ t = a ∧ k = k₀)

/-- For a nonempty word the anchor is not read. -/
theorem readsFrom_of_ne_nil {a : T} {k₀ : K} {w : List (OpPiece T K O)} (hne : w ≠ []) {t : T} {k : K} :
    ReadsFrom a k₀ w t k ↔ Reads w t k :=
  ⟨fun h => h.elim id fun h' => absurd h'.1 hne, Or.inl⟩

/-- The empty word, anchored, reads exactly the anchor. -/
theorem readsFrom_nil {a : T} {k₀ : K} {t : T} {k : K} :
    ReadsFrom a k₀ ([] : List (OpPiece T K O)) t k ↔ t = a ∧ k = k₀ :=
  ⟨fun h => h.elim (fun h' => h'.elim) fun h' => h'.2, fun h => Or.inr ⟨rfl, h⟩⟩

/-- **Occupancy**: the word reads something at `t`. -/
def Occupied (w : List (OpPiece T K O)) (t : T) : Prop := ∃ k, Reads w t k

/-- The empty word is occupied nowhere. -/
theorem not_occupied_nil (t : T) : ¬ Occupied ([] : List (OpPiece T K O)) t := fun ⟨_, h⟩ => h

/-- The empty word satisfies every all-read observation at every time. -/
theorem allAt_nil (P : K → Prop) (t : T) : AllAt P ([] : List (OpPiece T K O)) t := fun _ h => h.elim

/-- With occupancy an all-read observation gives a reading that satisfies the condition. -/
theorem someAt_of_allAt_occupied {P : K → Prop} {w : List (OpPiece T K O)} {t : T} (h : AllAt P w t)
    (ho : Occupied w t) : SomeAt P w t := by
  obtain ⟨k, hk⟩ := ho
  exact ⟨k, hk, h k hk⟩

end Anchored

end ASIMath.Dynamics.Readings

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings

universe u v w z

section Bridge
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

/-! ## The number of pieces; nonempty words -/

/-- The number of pieces (segments and events) of a history. -/
def pieces : {a c : T} → {x y : V} → Hist D Ev a c x y → Nat
  | _, _, _, _, done _ _ _ => 0
  | _, _, _, _, seg _ _ _ _ rest => pieces rest + 1
  | _, _, _, _, evt _ _ rest => pieces rest + 1

/-- The retained word has one piece per piece of the history, at every key. -/
theorem word_length (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), (h.word π).length = h.pieces
  | _, _, _, _, done _ _ _ => rfl
  | _, _, _, _, seg _ _ _ _ rest => congrArg Nat.succ (word_length π rest)
  | _, _, _, _, evt _ _ rest => congrArg Nat.succ (word_length π rest)

/-- **The retained word is nonempty exactly when the history has a piece.**  This does not depend on the key. -/
theorem word_ne_nil_iff (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) : h.word π ≠ [] ↔ 0 < h.pieces := by
  rw [← word_length π h]
  exact ⟨fun hne => List.length_pos_of_ne_nil hne, fun hpos hnil => by rw [hnil] at hpos; exact Nat.lt_irrefl 0 hpos⟩

/-- A history without pieces stays at one instant. -/
theorem time_eq_of_pieces_zero : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.pieces = 0 → a = c
  | _, _, _, _, done _ _ _, _ => rfl
  | _, _, _, _, seg _ _ _ _ rest, h0 => absurd h0 (Nat.succ_ne_zero (pieces rest))
  | _, _, _, _, evt _ _ rest, h0 => absurd h0 (Nat.succ_ne_zero (pieces rest))

/-- **A history whose end times differ has a nonempty retained word.**  The converse fails: `reads_pointSeg`,
`reads_evtOnly`. -/
theorem word_ne_nil_of_ne (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (hac : a ≠ c) : h.word π ≠ [] :=
  (word_ne_nil_iff π h).2 (Nat.pos_of_ne_zero fun h0 => hac (time_eq_of_pieces_zero h h0))

/-! ## Actual to retained -/

/-- The `done` case of `readsFrom_word_iff`. -/
theorem readsFrom_word_done (π : V → K) (a : T) (x : V) (hx : D.Φ x) (t : T) (k : K) :
    ReadsFrom a (π x) ((done (Ev := Ev) a x hx).word π) t k ↔ ∃ v, (done (Ev := Ev) a x hx).Visits t v ∧ π v = k :=
  ⟨fun h => h.elim (fun h' => h'.elim) fun h' => ⟨x, ⟨h'.2.1, rfl⟩, h'.2.2.symm⟩,
    fun ⟨_, hv, hk⟩ => Or.inr ⟨rfl, hv.1, by rw [← hk, hv.2]⟩⟩

/-- The segment step of `readsFrom_word_iff`: the head segment reads what it visits, and the tail's anchor, if the
tail is `done`, is read by the head segment at its right end. -/
theorem readsFrom_word_seg (π : V → K) {a b c : T} {x y : V} (p : T → V) (hab : a ≤ b) (hp : D.L.Adm a b p)
    (hx : p a = x) (rest : Hist D Ev b c (p b) y) (t : T) (k : K)
    (ih : ReadsFrom b (π (p b)) (rest.word π) t k ↔ ∃ v, rest.Visits t v ∧ π v = k) :
    ReadsFrom a (π x) ((seg p hab hp hx rest).word π) t k ↔
      ∃ v, (seg p hab hp hx rest).Visits t v ∧ π v = k := by
  constructor
  · intro h
    rcases h with h | h
    · rcases h with ⟨h1, h2, e⟩ | h
      · exact ⟨p t, Or.inl ⟨h1, h2, rfl⟩, e⟩
      · obtain ⟨v, hv, e⟩ := ih.1 (Or.inl h)
        exact ⟨v, Or.inr hv, e⟩
    · exact absurd h.1 (List.cons_ne_nil _ _)
  · rintro ⟨v, hv, e⟩
    rcases hv with ⟨h1, h2, ev⟩ | hv
    · exact Or.inl (Or.inl ⟨h1, h2, (congrArg π ev).symm.trans e⟩)
    · rcases ih.2 ⟨v, hv, e⟩ with h | ⟨-, ht, hk⟩
      · exact Or.inl (Or.inr h)
      · refine Or.inl (Or.inl ⟨?_, ?_, ?_⟩)
        · rw [ht]; exact hab
        · rw [ht]; exact tle_refl b
        · show π (p t) = k
          rw [ht, hk]

/-- The event step of `readsFrom_word_iff`: the event piece reads both presents of the step, and the present after
the step is the start of the tail, which the tail visits. -/
theorem readsFrom_word_evt (π : V → K) {a c : T} {x z y : V} (o : O) (hE : Ev o x z) (rest : Hist D Ev a c z y)
    (t : T) (k : K) (ih : ReadsFrom a (π z) (rest.word π) t k ↔ ∃ v, rest.Visits t v ∧ π v = k) :
    ReadsFrom a (π x) ((evt o hE rest).word π) t k ↔ ∃ v, (evt o hE rest).Visits t v ∧ π v = k := by
  constructor
  · intro h
    rcases h with h | h
    · rcases h with ⟨ht, e | e⟩ | h
      · exact ⟨x, Or.inl ⟨ht, rfl⟩, e.symm⟩
      · refine ⟨z, Or.inr ?_, e.symm⟩
        rw [ht]
        exact visits_start rest
      · obtain ⟨v, hv, e⟩ := ih.1 (Or.inl h)
        exact ⟨v, Or.inr hv, e⟩
    · exact absurd h.1 (List.cons_ne_nil _ _)
  · rintro ⟨v, hv, e⟩
    rcases hv with ⟨ht, ev⟩ | hv
    · exact Or.inl (Or.inl ⟨ht, Or.inl (by rw [← e, ev])⟩)
    · rcases ih.2 ⟨v, hv, e⟩ with h | ⟨-, ht, hk⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl ⟨ht, Or.inr hk⟩)

/-- **Actual to retained, for every history and every key.**  With the start stamp and the retained start value
supplied, the retained word reads `k` at `t` exactly when the history visits at `t` a present whose retained value
is `k`.  The anchor is used only by the standalone `done`. -/
theorem readsFrom_word_iff (π : V → K) : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) (k : K),
    ReadsFrom a (π x) (h.word π) t k ↔ ∃ v, h.Visits t v ∧ π v = k
  | _, _, _, _, done a x hx, t, k => readsFrom_word_done π a x hx t k
  | _, _, _, _, seg p hab hp hx rest, t, k =>
    readsFrom_word_seg π p hab hp hx rest t k (readsFrom_word_iff π rest t k)
  | _, _, _, _, evt o hE rest, t, k => readsFrom_word_evt π o hE rest t k (readsFrom_word_iff π rest t k)

/-- **Actual to retained, nonempty word.**  `Reads (h.word π) t k ↔ ∃ v, h.Visits t v ∧ π v = k`. -/
theorem reads_word_iff (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (hne : h.word π ≠ []) (t : T)
    (k : K) : Reads (h.word π) t k ↔ ∃ v, h.Visits t v ∧ π v = k :=
  (readsFrom_of_ne_nil hne).symm.trans (readsFrom_word_iff π h t k)

/-- One direction needs no hypothesis: every reading of the retained word is the retained value of a visited
present, in every history. -/
theorem visits_of_reads_word (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} {k : K}
    (hr : Reads (h.word π) t k) : ∃ v, h.Visits t v ∧ π v = k :=
  (readsFrom_word_iff π h t k).1 (Or.inl hr)

/-- **The start is read at the start time**, by every retained word with a piece. -/
theorem reads_word_start (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (hne : h.word π ≠ []) :
    Reads (h.word π) a (π x) :=
  (reads_word_iff π h hne a (π x)).2 ⟨x, visits_start h, rfl⟩

/-- On the retained word of a history the guard of the anchor is not needed: the anchored reading is the reading
of the word together with the start value at the start time.  (Observed by the separated review, probe `P02`.) -/
theorem readsFrom_word_iff_unguarded (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) (k : K) :
    ReadsFrom a (π x) (h.word π) t k ↔ Reads (h.word π) t k ∨ (t = a ∧ k = π x) := by
  constructor
  · rintro (hr | ⟨-, ht⟩)
    · exact Or.inl hr
    · exact Or.inr ht
  · rintro (hr | ⟨ht, hk⟩)
    · exact Or.inl hr
    · rw [ht, hk]
      exact (readsFrom_word_iff π h a (π x)).2 ⟨x, visits_start h, rfl⟩

/-! ## The standalone `done` -/

/-- The word of the standalone `done` reads nothing. -/
theorem reads_word_done (π : V → K) (a : T) (x : V) (hx : D.Φ x) (t : T) (k : K) :
    ¬ Reads ((done (Ev := Ev) a x hx).word π) t k := fun h => h

/-- The standalone `done` visits its formed present at its instant. -/
theorem visits_done_self (a : T) (x : V) (hx : D.Φ x) : (done (Ev := Ev) a x hx).Visits a x := ⟨rfl, rfl⟩

/-- **The unanchored statement fails for the standalone `done`**: a present is visited and nothing is read. -/
theorem done_reads_ne_visits (π : V → K) (a : T) (x : V) (hx : D.Φ x) :
    ¬ (Reads ((done (Ev := Ev) a x hx).word π) a (π x) ↔ ∃ v, (done (Ev := Ev) a x hx).Visits a v ∧ π v = π x) :=
  fun h => reads_word_done π a x hx a (π x) (h.2 ⟨x, visits_done_self a x hx, rfl⟩)

/-- **The exact rule for the standalone `done`**: anchored at its stamp and retained value, its empty word reads
exactly that value at that stamp. -/
theorem readsFrom_done_iff (π : V → K) (a : T) (x : V) (hx : D.Φ x) (t : T) (k : K) :
    ReadsFrom a (π x) ((done (Ev := Ev) a x hx).word π) t k ↔ t = a ∧ k = π x :=
  readsFrom_nil

/-! ## Nonempty is not positive duration -/

/-- One segment of zero length.  A nonempty history over a single instant. -/
def pointSeg (a : T) (p : T → V) (hp : D.L.Adm a a p) : Hist D Ev a a (p a) (p a) :=
  seg p (tle_refl a) hp rfl (done a (p a) (D.formed hp a (tle_refl a) (tle_refl a)))

/-- One event and nothing else.  A nonempty history over a single instant. -/
def evtOnly (a : T) {x z : V} (o : O) (hE : Ev o x z) (hz : D.Φ z) : Hist D Ev a a x z :=
  evt o hE (done a z hz)

theorem pointSeg_word_ne_nil (π : V → K) (a : T) (p : T → V) (hp : D.L.Adm a a p) :
    (pointSeg (Ev := Ev) a p hp).word π ≠ [] := List.cons_ne_nil _ _

theorem evtOnly_word_ne_nil (π : V → K) (a : T) {x z : V} (o : O) (hE : Ev o x z) (hz : D.Φ z) :
    (evtOnly a o hE hz).word π ≠ [] := List.cons_ne_nil _ _

/-- **A zero-length segment reads one value at its instant**, and nothing elsewhere. -/
theorem reads_pointSeg (π : V → K) (a : T) (p : T → V) (hp : D.L.Adm a a p) (t : T) (k : K) :
    Reads ((pointSeg (Ev := Ev) a p hp).word π) t k ↔ t = a ∧ k = π (p a) := by
  constructor
  · rintro (⟨h1, h2, e⟩ | h)
    · have ht : t = a := tle_antisymm h2 h1
      refine ⟨ht, ?_⟩
      have e' : π (p t) = k := e
      rw [← e', ht]
    · exact h.elim
  · rintro ⟨ht, hk⟩
    refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [ht]; exact tle_refl a
    · rw [ht]; exact tle_refl a
    · show π (p t) = k
      rw [ht, hk]

/-- **An event with nothing else reads both its presents at its instant**, and nothing elsewhere. -/
theorem reads_evtOnly (π : V → K) (a : T) {x z : V} (o : O) (hE : Ev o x z) (hz : D.Φ z) (t : T) (k : K) :
    Reads ((evtOnly a o hE hz).word π) t k ↔ t = a ∧ (k = π x ∨ k = π z) :=
  ⟨fun h => h.elim id fun h' => h'.elim, Or.inl⟩

/-- The visits of an event with nothing else: the present before and the present after, at the one instant. -/
theorem visits_evtOnly (a : T) {x z : V} (o : O) (hE : Ev o x z) (hz : D.Φ z) (t : T) (v : V) :
    (evtOnly a o hE hz).Visits t v ↔ t = a ∧ (v = x ∨ v = z) :=
  ⟨fun h => h.elim (fun h' => ⟨h'.1, Or.inl h'.2⟩) fun h' => ⟨h'.1, Or.inr h'.2⟩,
    fun h => h.2.elim (fun e => Or.inl ⟨h.1, e⟩) fun e => Or.inr ⟨h.1, e⟩⟩

/-! ## The Dynamics12 predicates on the retained word -/

section Predicates
variable (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y)

/-- **Some-read at a time**: some reading of the retained word at `t` satisfies `P` exactly when some present
visited at `t` has a retained value satisfying `P`. -/
theorem someAt_word_iff (hne : h.word π ≠ []) (P : K → Prop) (t : T) :
    SomeAt P (h.word π) t ↔ ∃ v, h.Visits t v ∧ P (π v) := by
  constructor
  · rintro ⟨k, hk, hP⟩
    obtain ⟨v, hv, e⟩ := (reads_word_iff π h hne t k).1 hk
    exact ⟨v, hv, e ▸ hP⟩
  · rintro ⟨v, hv, hP⟩
    exact ⟨π v, (reads_word_iff π h hne t (π v)).2 ⟨v, hv, rfl⟩, hP⟩

/-- **All-read at a time**: every reading of the retained word at `t` satisfies `P` exactly when every present
visited at `t` has a retained value satisfying `P`.  Both sides are vacuous when `t` is outside the span. -/
theorem allAt_word_iff (hne : h.word π ≠ []) (P : K → Prop) (t : T) :
    AllAt P (h.word π) t ↔ ∀ v, h.Visits t v → P (π v) := by
  constructor
  · intro hall v hv
    exact hall (π v) ((reads_word_iff π h hne t (π v)).2 ⟨v, hv, rfl⟩)
  · intro hall k hk
    obtain ⟨v, hv, e⟩ := (reads_word_iff π h hne t k).1 hk
    exact e ▸ hall v hv

/-- **Some-read at some time.** -/
theorem sometime_word_iff (hne : h.word π ≠ []) (P : K → Prop) :
    Sometime P (h.word π) ↔ ∃ t v, h.Visits t v ∧ P (π v) :=
  ⟨fun ⟨t, hs⟩ => ⟨t, (someAt_word_iff π h hne P t).1 hs⟩, fun ⟨t, hs⟩ => ⟨t, (someAt_word_iff π h hne P t).2 hs⟩⟩

/-- **All-read over an interval.** -/
theorem onWhole_word_iff (hne : h.word π ≠ []) (s e : T) (P : K → Prop) :
    OnWhole s e P (h.word π) ↔ ∀ τ v, s ≤ τ → τ ≤ e → h.Visits τ v → P (π v) :=
  ⟨fun hw τ v h1 h2 hv => (allAt_word_iff π h hne P τ).1 (hw τ h1 h2) v hv,
    fun hv τ h1 h2 => (allAt_word_iff π h hne P τ).2 fun v hvis => hv τ v h1 h2 hvis⟩

/-! ## Occupancy -/

/-- **A nonempty retained word is occupied exactly on the span.** -/
theorem occupied_word_iff (hne : h.word π ≠ []) (t : T) : Occupied (h.word π) t ↔ a ≤ t ∧ t ≤ c := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv, -⟩ := (reads_word_iff π h hne t k).1 hk
    exact visits_time h hv
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv⟩ := visits_exists h h1 h2
    exact ⟨π v, (reads_word_iff π h hne t (π v)).2 ⟨v, hv, rfl⟩⟩

/-- **Outside the span an all-read observation holds for every condition**, in every history. -/
theorem allAt_outside (P : K → Prop) {t : T} (ht : ¬ (a ≤ t ∧ t ≤ c)) : AllAt P (h.word π) t := fun k hk => by
  obtain ⟨v, hv, -⟩ := visits_of_reads_word π h hk
  exact absurd (visits_time h hv) ht

/-- **An all-read observation with occupancy is evidence that the condition held at the time**: inside the span
of a history with a piece, some present is visited at `t` and every present visited at `t` satisfies it. -/
theorem held_of_allAt (hne : h.word π ≠ []) {P : K → Prop} {t : T} (h1 : a ≤ t) (h2 : t ≤ c)
    (hall : AllAt P (h.word π) t) : (∃ v, h.Visits t v) ∧ ∀ v, h.Visits t v → P (π v) :=
  ⟨visits_exists h h1 h2, (allAt_word_iff π h hne P t).1 hall⟩

/-- **An all-read observation over an interval inside the span is evidence that the condition held throughout
it.** -/
theorem held_of_onWhole (hne : h.word π ≠ []) {P : K → Prop} {s e : T} (hs : a ≤ s) (he : e ≤ c)
    (hw : OnWhole s e P (h.word π)) :
    ∀ τ, s ≤ τ → τ ≤ e → (∃ v, h.Visits τ v) ∧ ∀ v, h.Visits τ v → P (π v) :=
  fun τ h1 h2 => held_of_allAt π h hne (tle_trans hs h1) (tle_trans h2 he) (hw τ h1 h2)

end Predicates

/-- **The empty word passes every all-read observation**, at every time, although the history visits a present. -/
theorem allAt_done (π : V → K) (a : T) (x : V) (hx : D.Φ x) (P : K → Prop) (t : T) :
    AllAt P ((done (Ev := Ev) a x hx).word π) t :=
  allAt_nil P t

/-- The false condition included: at its own instant the standalone `done` passes "every reading is false" and
visits a present.  An all-read observation without occupancy is not evidence that a condition held. -/
theorem allAt_false_done (π : V → K) (a : T) (x : V) (hx : D.Φ x) :
    AllAt (fun _ : K => False) ((done (Ev := Ev) a x hx).word π) a ∧ (done (Ev := Ev) a x hx).Visits a x ∧
      ¬ Occupied ((done (Ev := Ev) a x hx).word π) a :=
  ⟨allAt_nil _ a, visits_done_self a x hx, not_occupied_nil a⟩

end Hist

/-- The interval predicate on the retained word of a case is the Dynamics13 observation `throughout` for the
condition read through the key. -/
theorem HistCase.onWhole_iff_throughout (π : V → K) {a c : T} (h : HistCase D Ev a c)
    (hne : h.hist.word π ≠ []) (s e : T) (P : K → Prop) :
    OnWhole s e P (h.hist.word π) ↔ HistCase.throughout s e (fun v => P (π v)) h :=
  Hist.onWhole_word_iff π h.hist hne s e P

/-- The some-read predicate over the whole word is the Dynamics13 observation `sometime`, restricted to a window,
for the condition read through the key. -/
theorem HistCase.sometime_iff (π : V → K) {a c : T} (h : HistCase D Ev a c) (hne : h.hist.word π ≠ []) (s e : T)
    (P : K → Prop) :
    (∃ τ, s ≤ τ ∧ τ ≤ e ∧ SomeAt P (h.hist.word π) τ) ↔ HistCase.sometime s e (fun v => P (π v)) h := by
  constructor
  · rintro ⟨τ, h1, h2, hs⟩
    obtain ⟨v, hv, hP⟩ := (Hist.someAt_word_iff π h.hist hne P τ).1 hs
    exact ⟨τ, v, h1, h2, hv, hP⟩
  · rintro ⟨τ, v, h1, h2, hv, hP⟩
    exact ⟨τ, h1, h2, (Hist.someAt_word_iff π h.hist hne P τ).2 ⟨v, hv, hP⟩⟩

end Bridge

end ASIMath.Inquiry
