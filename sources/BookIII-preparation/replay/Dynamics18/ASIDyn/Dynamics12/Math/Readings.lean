import ASIDyn.Dynamics01.Math.Labelled

/-!
# ASIDyn.Dynamics12.Math.Readings — what a labelled word reads at a time

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics12 construction.  Generic over the time order, the retained values and the operation type.  No direct
Mathlib import.

## Why this file exists

The inherited labelled layer (`Dynamics01.Math.Labelled`) says when a word is realized and, with the time chain,
that the realization is a `Run`.  It has no notion of *the value the word carries at a time*.  A question such as
"was the condition `P` present at time `t`", "at some time", "at every time of `[a, c]`" needs one.  This file
adds that reading, and the reading of a word through a coarser key.

## Objects

* `PieceReads m t k`: the piece `m` reads the retained value `k` at time `t`.  A segment piece `seg a b q` reads
  `q t` at every `t` of the CLOSED interval `[a, b]`.  An event piece `evt a o k₁ l₁` reads BOTH its readouts at
  the instant `a`: `k₁` (before the operation) and `l₁` (after).
* `Reads w t k`: some piece of the word reads `k` at `t`.
* `SomeAt P w t`: some reading at `t` satisfies `P`.  `AllAt P w t`: every reading at `t` satisfies `P`.
* `Sometime P w`: `SomeAt P w t` at some `t`.  `OnWhole a c P w`: `AllAt P w t` at every `t` of `[a, c]`.
* `retain f w`: the word with every profile value and readout sent through `f`; operations and times kept.

## The convention at event instants

An event piece reads its before-readout and its after-readout at its instant.  The adjacent segment pieces read
their endpoint values there too.  So an instant can have one reading (the readouts coincide, as they can at a
coarse key), two, or more (several events at one instant).  `SomeAt P w t` says `P` is read at `t` on at least
one side; `AllAt P w t` says it is read on every side.  Where there is more than one reading they can differ,
and choosing between them is a choice of convention that each question must state.  Nothing here decides which
side "is" the present at the instant, and nothing here proves that a word has a single reading at other times;
for the witnesses the readings are written out in full.

`AllAt` and `OnWhole` hold vacuously where the word has no reading.  `covered` says when that cannot happen.

## Results

* `reads_iff_mem`: a reading comes from a piece of the word.
* `covered`: a time-chained, NONEMPTY word reads some value at every time of its span.  This is a fact about the
  time stamps alone; the word need not be realizable.  The empty word reads nothing.
* `reads_in_span`: every reading of a REALIZED, time-chained word lies in its span.  (Adopted from the
  separated review, `REVIEW_DYN12_A`, probe `P04`, made generic.)
* `start_read`: at the identity key, the actual start of a realization is read at the first instant.
* `reads_retain`, `opsOf_retain`, `retain_chain`: the retained word reads the images of the readings, has the
  same typed-operation skeleton and the same time chain.  (`reads_retain` adopted from probe `P07`.)

Scope.  Readings are of the supplied word.  At a key `π` they are retained values, not presents; they are the
actual presents only at the identity key (file `ActualHistory`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.Readings

open ASIMath ASIMath.Dynamics

universe u v w w' z

section Defs
variable {T : Type u} {K : Type w} {O : Type z} [LE T]

/-- **One piece reads `k` at `t`.**  A segment piece reads its profile on its closed interval; an event piece
reads both its readouts at its instant. -/
def PieceReads : OpPiece T K O → T → K → Prop
  | OpPiece.seg a b q, t, k => a ≤ t ∧ t ≤ b ∧ q t = k
  | OpPiece.evt a _ k₁ l₁, t, k => t = a ∧ (k = k₁ ∨ k = l₁)

/-- **The word reads `k` at `t`**: some piece does. -/
def Reads : List (OpPiece T K O) → T → K → Prop
  | [], _, _ => False
  | m :: ms, t, k => PieceReads m t k ∨ Reads ms t k

/-- Some reading at `t` satisfies `P`. -/
def SomeAt (P : K → Prop) (w : List (OpPiece T K O)) (t : T) : Prop := ∃ k, Reads w t k ∧ P k

/-- Every reading at `t` satisfies `P`.  Vacuous where the word has no reading at `t`. -/
def AllAt (P : K → Prop) (w : List (OpPiece T K O)) (t : T) : Prop := ∀ k, Reads w t k → P k

/-- `P` is read at some time. -/
def Sometime (P : K → Prop) (w : List (OpPiece T K O)) : Prop := ∃ t, SomeAt P w t

/-- Every reading at every time of `[a, c]` satisfies `P`. -/
def OnWhole (a c : T) (P : K → Prop) (w : List (OpPiece T K O)) : Prop :=
  ∀ t, a ≤ t → t ≤ c → AllAt P w t

variable {P : K → Prop} {w : List (OpPiece T K O)} {t : T} {k : K}

/-- A reading comes from a piece of the word. -/
theorem reads_iff_mem : ∀ {w : List (OpPiece T K O)}, Reads w t k ↔ ∃ m, m ∈ w ∧ PieceReads m t k
  | [] => ⟨fun h => h.elim, fun h => by obtain ⟨_, hm, _⟩ := h; cases hm⟩
  | m :: ms => by
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨m, List.mem_cons.2 (Or.inl rfl), h⟩
      · obtain ⟨m', hm', hr⟩ := (reads_iff_mem (w := ms)).1 h
        exact ⟨m', List.mem_cons.2 (Or.inr hm'), hr⟩
    · intro h
      obtain ⟨m', hm', hr⟩ := h
      rcases List.mem_cons.1 hm' with e | hm''
      · rw [e] at hr
        exact Or.inl hr
      · exact Or.inr ((reads_iff_mem (w := ms)).2 ⟨m', hm'', hr⟩)

theorem sometime_of_someAt (h : SomeAt P w t) : Sometime P w := ⟨t, h⟩

/-! ## Reading a word through a coarser key -/

/-- One piece with its values sent through `f`. -/
def retainPiece {K' : Type w'} (f : K → K') : OpPiece T K O → OpPiece T K' O
  | OpPiece.seg a b q => OpPiece.seg a b (fun t => f (q t))
  | OpPiece.evt a o k l => OpPiece.evt a o (f k) (f l)

/-- **The word retained at `f`**: every profile value and readout sent through `f`; times and operations
kept. -/
def retain {K' : Type w'} (f : K → K') (w : List (OpPiece T K O)) : List (OpPiece T K' O) :=
  w.map (retainPiece f)

/-- **The retained word reads exactly the images of the readings.** -/
theorem reads_retain {K' : Type w'} (f : K → K') : ∀ (w : List (OpPiece T K O)) (t : T) (k' : K'),
    Reads (retain f w) t k' ↔ ∃ k, Reads w t k ∧ f k = k'
  | [], _, _ => ⟨fun h => h.elim, fun h => by obtain ⟨_, h, _⟩ := h; exact h.elim⟩
  | OpPiece.seg a b q :: ms, t, k' => by
    have ih := reads_retain f ms t k'
    constructor
    · intro h
      rcases h with ⟨h1, h2, e⟩ | h
      · exact ⟨q t, Or.inl ⟨h1, h2, rfl⟩, e⟩
      · obtain ⟨k, hk, e⟩ := ih.1 h
        exact ⟨k, Or.inr hk, e⟩
    · intro h
      obtain ⟨k, hk, e'⟩ := h
      rcases hk with ⟨h1, h2, e⟩ | hk
      · refine Or.inl ⟨h1, h2, ?_⟩
        rw [← e', ← e]
      · exact Or.inr (ih.2 ⟨k, hk, e'⟩)
  | OpPiece.evt a o k₁ l₁ :: ms, t, k' => by
    have ih := reads_retain f ms t k'
    constructor
    · intro h
      rcases h with ⟨ht, e | e⟩ | h
      · exact ⟨k₁, Or.inl ⟨ht, Or.inl rfl⟩, e.symm⟩
      · exact ⟨l₁, Or.inl ⟨ht, Or.inr rfl⟩, e.symm⟩
      · obtain ⟨k, hk, e⟩ := ih.1 h
        exact ⟨k, Or.inr hk, e⟩
    · intro h
      obtain ⟨k, hk, e'⟩ := h
      rcases hk with ⟨ht, e | e⟩ | hk
      · refine Or.inl ⟨ht, Or.inl ?_⟩
        rw [← e', e]
      · refine Or.inl ⟨ht, Or.inr ?_⟩
        rw [← e', e]
      · exact Or.inr (ih.2 ⟨k, hk, e'⟩)

/-- The retained word has the same typed-operation skeleton. -/
theorem opsOf_retain {K' : Type w'} (f : K → K') : ∀ w : List (OpPiece T K O), opsOf (retain f w) = opsOf w
  | [] => rfl
  | OpPiece.seg _ _ _ :: ms => opsOf_retain f ms
  | OpPiece.evt a o _ _ :: ms => congrArg (fun l => (a, o) :: l) (opsOf_retain f ms)

/-- The retained word has the same time chain. -/
theorem retain_chain {K' : Type w'} (f : K → K') : ∀ (w : List (OpPiece T K O)) (a c : T),
    KChain a ((retain f w).map OpPiece.forget) c ↔ KChain a (w.map OpPiece.forget) c
  | [], _, _ => Iff.rfl
  | OpPiece.seg _ b _ :: ms, _, c =>
    ⟨fun h => ⟨h.1, (retain_chain f ms b c).1 h.2⟩, fun h => ⟨h.1, (retain_chain f ms b c).2 h.2⟩⟩
  | OpPiece.evt _ _ _ _ :: ms, a, c =>
    ⟨fun h => ⟨h.1, (retain_chain f ms a c).1 h.2⟩, fun h => ⟨h.1, (retain_chain f ms a c).2 h.2⟩⟩

end Defs

section Chained
variable {T : Type u} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]

/-- **A time-chained, nonempty word is read at every time of its span.**  Only the time stamps are used; the
word need not be realizable.  (The realization hypothesis of the first version was unused: separated review,
`REVIEW_DYN12_A`, probe `P12`.) -/
theorem covered : ∀ (ms : List (OpPiece T K O)) (a c : T), KChain a (ms.map OpPiece.forget) c → ms ≠ [] →
    ∀ t, a ≤ t → t ≤ c → ∃ k, Reads ms t k
  | [], _, _, _, hne => absurd rfl hne
  | OpPiece.seg a' b q :: ms, a, c, hc, _ => by
    intro t h1 h2
    obtain ⟨ha, hc'⟩ := hc
    have h1' : a' ≤ t := by
      rw [← ha]
      exact h1
    by_cases htb : t ≤ b
    · exact ⟨q t, Or.inl ⟨h1', htb, rfl⟩⟩
    · have hbt : b ≤ t := tle_of_not htb
      have hne : ms ≠ [] := by
        intro e
        rw [e] at hc'
        have hbc : b = c := hc'
        apply htb
        rw [hbc]
        exact h2
      obtain ⟨k, hk⟩ := covered ms b c hc' hne t hbt h2
      exact ⟨k, Or.inr hk⟩
  | OpPiece.evt a' o k₁ l₁ :: ms, a, c, hc, _ => by
    intro t h1 h2
    obtain ⟨ha, hc'⟩ := hc
    by_cases hne : ms = []
    · rw [hne] at hc'
      have hac : a = c := hc'
      have h2' : t ≤ a := by
        rw [hac]
        exact h2
      have hta : t = a := tle_antisymm h2' h1
      exact ⟨k₁, Or.inl ⟨hta.trans ha, Or.inl rfl⟩⟩
    · obtain ⟨k, hk⟩ := covered ms a c hc' hne t h1 h2
      exact ⟨k, Or.inr hk⟩

end Chained

section Realized
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

/-- **Every reading of a realized, time-chained word lies in its span**, and the span is ordered.  Here the
realization is used: it supplies `a ≤ b` for every segment piece. -/
theorem reads_in_span : ∀ (ms : List (OpPiece T K O)) (a c : T) (x y : V), OpRealizes D Ev π ms x y →
    KChain a (ms.map OpPiece.forget) c → a ≤ c ∧ ∀ (t : T) (k : K), Reads ms t k → a ≤ t ∧ t ≤ c
  | [], a, c, _, _, _, hc => by
    have e : a = c := hc
    rw [e]
    exact ⟨tle_refl c, fun _ _ h => h.elim⟩
  | OpPiece.seg a' b q :: ms, a, c, _, y, h, hc => by
    obtain ⟨p, hab, -, -, -, hr⟩ := h
    obtain ⟨ha, hc'⟩ := hc
    obtain ⟨hbc, ih⟩ := reads_in_span ms b c (p b) y hr hc'
    rw [ha]
    refine ⟨tle_trans hab hbc, fun t k hrd => ?_⟩
    rcases hrd with ⟨h1, h2, -⟩ | hrd
    · exact ⟨h1, tle_trans h2 hbc⟩
    · exact ⟨tle_trans hab (ih t k hrd).1, (ih t k hrd).2⟩
  | OpPiece.evt a' o k₁ l₁ :: ms, a, c, _, y, h, hc => by
    obtain ⟨z, -, -, -, hr⟩ := h
    obtain ⟨ha, hc'⟩ := hc
    obtain ⟨hac, ih⟩ := reads_in_span ms a c z y hr hc'
    refine ⟨hac, fun t k hrd => ?_⟩
    rcases hrd with ⟨ht, -⟩ | hrd
    · have hta : t = a := ht.trans ha.symm
      rw [hta]
      exact ⟨tle_refl a, hac⟩
    · exact ih t k hrd

/-- **At the identity key the actual start is read at the first instant.** -/
theorem start_read {Ev' : O → V → V → Prop} {w : List (OpPiece T V O)} {a c : T} {x y : V}
    (h : OpRealizes D Ev' (id : V → V) w x y) (hc : KChain a (w.map OpPiece.forget) c) (hne : w ≠ []) :
    Reads w a x := by
  cases w with
  | nil => exact absurd rfl hne
  | cons m ms =>
    cases m with
    | seg a' b q =>
      obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
      obtain ⟨ha, -⟩ := hc
      have e : q a' = x := (hag a' (tle_refl a') hab).symm.trans hpa
      rw [ha]
      exact Or.inl ⟨tle_refl a', hab, e⟩
    | evt a' o k l =>
      obtain ⟨z, hE, hk, hl, hr⟩ := h
      obtain ⟨ha, -⟩ := hc
      exact Or.inl ⟨ha, Or.inl (show x = k from hk)⟩

end Realized

end ASIMath.Dynamics.Readings
