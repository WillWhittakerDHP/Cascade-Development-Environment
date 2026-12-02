import ASIDyn.Dynamics03.Math.Relabel
import ASIDyn.Dynamics04.Math.Recut

/-!
# ASIDyn.Dynamics06.Math.TwoEventWord — two event-free blocks joined by two ordered events at one instant

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  Real time; generic over a dynamics `D : Dyn ℝ V`, an operation-indexed step relation
`Ev : O → V → V → Prop` and a retained description `π : V → K`.  No pair structure, no physics.
Declarations are in the namespace `ASIMath.Dynamics.TwoEvent`.

## The gap this file closes

Dynamics03 (`ASIMath.Dynamics`, module `ASIDyn.Dynamics03.Math.Relabel`) has ONE two-event word
`seesWord` with a single profile on each side, and its unpacked content `SEESReal` with the intermediate
present named.  Dynamics04 (`ASIMath.Dynamics.EventAssembly`) has two independently CUT blocks around ONE
event (`blockWord`, `EvJoin`) and recutting at four fixed presents.  Neither states a history whose two
sides are cut words and whose scheduled instant carries two events in a fixed order.

## Objects

* `blockWord2 a w b o₁ o₂ k km l v` — the cells of `w` from `a`; at the time `b` the operation `o₁`
  with readouts `k`, `km` and then the operation `o₂` with readouts `km`, `l`; the cells of `v` from `b`.
  The order of the two events, both operations, the three readouts and the event time are syntactic
  parts of the word.  `blockWord2At` is the same word with arbitrary time stamps on the two event pieces.
* `Ev2Join D Ev π a w b o₁ o₂ v x y m z u` — the unpacked content with its FIVE presents named:
  `x` the start; `y` the end present of the realization of `w` (the last present before the first
  event); `m` the intermediate present; `z` the start present of the realization of `v` (the first
  present after the second event); `u` the end.  Both event steps mention the SAME `m`: `Ev o₁ y m` and
  `Ev o₂ m z`.  This is the witness-indexed form; `realizes_blockWord2_iff` is the existential one.
* `Ev2Carry` — one carrying behaviour per block and the intermediate present.
* `Exchanged` — the relation "the supplied order is joined through `m` AND the other order is joined
  through `m'`, between the same `x`, `y`, `z`, `u`".

## Results

* Word level: `evtsOf_blockWord2`, `opsOf_blockWord2`, `blockWord2_event_times`, `evt_mem_blockWord2`,
  `blockWord2_forget`, `blockWord2_chain`.  `seesWord_eq_blockWord2`, `sesWord_eq_blockWord`: Dynamics03's
  and Dynamics01's one-cell words ARE the one-cell block words (by `rfl`); `ev2Join_of_sees`,
  `ev2Join_single`: the two-event realizations correspond through the same presents.
* Time: `opRealizes_stamp_iff` — a labelled realization does not read the time stamps of the two event
  pieces; `chain_stamps` — the time chain of the erased pieces forces both stamps to be the end of the
  first block (and the start of the second, when it is nonempty).  So timing is stated by the chain
  (`blockWord2_chain`, `Ev2Join.run`, `Ev2Join.runs`), never by the stamp alone.
* `Ev2Join.realizes`, `ev2Join_of_realizes`, `realizes_blockWord2_iff`, `Ev2Join.formed`,
  `Ev2Join.erased`, `Ev2Join.run`, `Ev2Join.runs`, `Ev2Carry.join`, `Ev2Join.carry`.
* Recut: `ev2Join_recut` (the same FIVE presents join the recut blocks; the two steps are literally the
  same components), `ev2Carry_recut`, `blockWord2_recut`, `recut2_event`, `ev2Join_recut_keeps`.
* Exchange at word level: `Ev2Join.swap` (a re-packaging: it does not produce the two steps of the other
  order), `exchanged_iff`, `exchanged_recut_iff`, `exchanged_swap`, `Exchanged.run`.
* Replay: `wordFit_blockWord2`, `ev2Join_replay`, `ev2Join_replay_recut`, `blockWord2_replay_iff`.

Scope.  Two events at one instant, in the supplied order.  Neither `Ev2Join` nor `Ev2Carry` states
`endT a w = b`; that equation is a hypothesis wherever time is read.  Nothing here shows that the two
steps of the other order exist: that is the business of `ASIDyn.Dynamics06.Math.Exchange`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TwoEvent

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly

noncomputable section

/-! ## The labelled word of two blocks and two ordered events -/

section Word

variable {K O : Type}

/-- The word with arbitrary time stamps `t₁`, `t₂` on its two event pieces.  Used only to state what the
stamps do and do not enforce. -/
def blockWord2At (a : ℝ) (w : SegWord K) (t₁ t₂ : ℝ) (o₁ o₂ : O) (k km l : K) (b : ℝ)
    (v : SegWord K) : List (OpPiece ℝ K O) :=
  segOps a w ++ OpPiece.evt t₁ o₁ k km :: OpPiece.evt t₂ o₂ km l :: segOps b v

/-- **The labelled word of two blocks and two ordered events at one instant**: the cells of `w` from
`a`; at the time `b` the operation `o₁` (readouts `k`, `km`) and then the operation `o₂` (readouts `km`,
`l`); the cells of `v` from `b`. -/
def blockWord2 (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K) (v : SegWord K) :
    List (OpPiece ℝ K O) :=
  segOps a w ++ OpPiece.evt b o₁ k km :: OpPiece.evt b o₂ km l :: segOps b v

/-- The word is the stamped word with both stamps at `b`. -/
theorem blockWord2_eq_at (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K) (v : SegWord K) :
    blockWord2 a w b o₁ o₂ k km l v = blockWord2At a w b b o₁ o₂ k km l b v := rfl

/-- **The word has exactly two events**, in order: `o₁` stamped `b` with readouts `k`, `km`; `o₂`
stamped `b` with readouts `km`, `l`.  (A statement about the word's syntax; the time statement is
`blockWord2_chain`.) -/
theorem evtsOf_blockWord2 (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K) (v : SegWord K) :
    evtsOf (blockWord2 a w b o₁ o₂ k km l v) = [(b, o₁, k, km), (b, o₂, km, l)] := by
  show evtsOf (segOps a w ++ OpPiece.evt b o₁ k km :: OpPiece.evt b o₂ km l :: segOps b v) = _
  rw [evtsOf_segOps_append]
  show (b, o₁, k, km) :: (b, o₂, km, l) :: evtsOf (segOps (O := O) b v) = _
  rw [evtsOf_segOps]

/-- The same through Dynamics01's `opsOf`: the two operations with their times, in order. -/
theorem opsOf_blockWord2 (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K) (v : SegWord K) :
    opsOf (blockWord2 a w b o₁ o₂ k km l v) = [(b, o₁), (b, o₂)] := by
  show opsOf (segOps a w ++ OpPiece.evt b o₁ k km :: OpPiece.evt b o₂ km l :: segOps b v) = _
  rw [opsOf_segOps_append]
  have h := opsOf_segOps_append (O := O) v b []
  rw [List.append_nil] at h
  show (b, o₁) :: (b, o₂) :: opsOf (segOps (O := O) b v) = _
  rw [h]
  rfl

/-- Both recorded events are stamped with the one time `b`.  (Syntax of the word; see `chain_stamps` for
what a time chain makes of the stamps.) -/
theorem blockWord2_event_times (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K)
    (v : SegWord K) :
    (evtsOf (blockWord2 a w b o₁ o₂ k km l v)).map (fun e => e.1) = [b, b] := by
  simp only [evtsOf_blockWord2, List.map_cons, List.map_nil]

/-- The only event pieces of the word are the two recorded ones. -/
theorem evt_mem_blockWord2 {t : ℝ} {o' o₁ o₂ : O} {k' l' k km l : K} {a b : ℝ} {w v : SegWord K}
    (h : OpPiece.evt t o' k' l' ∈ blockWord2 a w b o₁ o₂ k km l v) :
    (t = b ∧ o' = o₁ ∧ k' = k ∧ l' = km) ∨ (t = b ∧ o' = o₂ ∧ k' = km ∧ l' = l) := by
  have h' : OpPiece.evt t o' k' l' ∈
      segOps a w ++ OpPiece.evt b o₁ k km :: OpPiece.evt b o₂ km l :: segOps b v := h
  rcases List.mem_append.1 h' with h₁ | h₂
  · exact absurd h₁ (evt_not_mem_segOps w a)
  · rcases List.mem_cons.1 h₂ with e | h₃
    · cases e
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · rcases List.mem_cons.1 h₃ with e | h₄
      · cases e
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd h₄ (evt_not_mem_segOps v b)

/-- **Erasure forgets exactly the two operations.** -/
theorem blockWord2_forget (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K) (v : SegWord K) :
    (blockWord2 a w b o₁ o₂ k km l v).map OpPiece.forget =
      pieces a w ++ KPiece.evt b k km :: KPiece.evt b km l :: pieces b v := by
  show (segOps a w ++ OpPiece.evt b o₁ k km :: OpPiece.evt b o₂ km l :: segOps b v).map
    OpPiece.forget = _
  rw [List.map_append, segOps_forget]
  show pieces a w ++ KPiece.evt b k km :: KPiece.evt b km l ::
    (segOps (O := O) b v).map OpPiece.forget = _
  rw [segOps_forget]

/-- **The time chain after erasure.**  With the first block ending at `b`, the erased pieces follow one
another from `a` to the end of the second block, BOTH event pieces standing at `b`. -/
theorem blockWord2_chain {a b : ℝ} {w : SegWord K} (hb : endT a w = b) (o₁ o₂ : O) (k km l : K)
    (v : SegWord K) :
    KChain a ((blockWord2 a w b o₁ o₂ k km l v).map OpPiece.forget) (endT b v) := by
  refine chain_segOps_append w a _ _ ?_
  show KChain (endT a w)
    (KPiece.evt b k km :: KPiece.evt b km l :: (segOps (O := O) b v).map OpPiece.forget) (endT b v)
  rw [segOps_forget, hb]
  exact ⟨rfl, rfl, pieces_kchain v b⟩

/-- A time chain of an event-free prefix followed by `ms` restricts to a chain of `ms` from the end of
the prefix.  (Converse of Dynamics04's `chain_segOps_append`.) -/
theorem chain_segOps_append_inv : ∀ (w : SegWord K) (a : ℝ) (ms : List (OpPiece ℝ K O)) (c : ℝ),
    KChain a ((segOps a w ++ ms).map OpPiece.forget) c →
      KChain (endT a w) (ms.map OpPiece.forget) c
  | [], _, _, _, h => h
  | (b, q) :: w, a, ms, c, h => by
      have h' : KChain a (KPiece.seg a b q :: (segOps b w ++ ms).map OpPiece.forget) c := h
      exact chain_segOps_append_inv w b ms c h'.2

/-- **The time chain forces the stamps.**  If the erased pieces of the stamped word are chained in time,
both event stamps are the end of the first block. -/
theorem chain_stamps {a b t₁ t₂ c : ℝ} {w v : SegWord K} {o₁ o₂ : O} {k km l : K}
    (h : KChain a ((blockWord2At a w t₁ t₂ o₁ o₂ k km l b v).map OpPiece.forget) c) :
    t₁ = endT a w ∧ t₂ = endT a w := by
  have h' := chain_segOps_append_inv w a
    (OpPiece.evt t₁ o₁ k km :: OpPiece.evt t₂ o₂ km l :: segOps b v) c h
  have h'' : endT a w = t₁ ∧ endT a w = t₂ ∧
      KChain (endT a w) ((segOps (O := O) b v).map OpPiece.forget) c := h'
  exact ⟨h''.1.symm, h''.2.1.symm⟩

/-- With a nonempty second block the chain also forces the block's start to be that instant. -/
theorem chain_stamps_start {a b t₁ t₂ c e : ℝ} {w v : SegWord K} {q : ℝ → K} {o₁ o₂ : O}
    {k km l : K}
    (h : KChain a ((blockWord2At a w t₁ t₂ o₁ o₂ k km l b ((e, q) :: v)).map OpPiece.forget) c) :
    t₁ = b ∧ t₂ = b ∧ endT a w = b := by
  have h' := chain_segOps_append_inv w a
    (OpPiece.evt t₁ o₁ k km :: OpPiece.evt t₂ o₂ km l :: segOps b ((e, q) :: v)) c h
  have h'' : endT a w = t₁ ∧ endT a w = t₂ ∧ endT a w = b ∧
      KChain e ((segOps (O := O) e v).map OpPiece.forget) c := h'
  exact ⟨h''.1.symm.trans h''.2.2.1, h''.2.1.symm.trans h''.2.2.1, h''.2.2.1⟩

/-- **Dynamics03's one-cell two-event word is the one-cell block word.** -/
theorem seesWord_eq_blockWord2 (a b c : ℝ) (q₁ q₂ : ℝ → K) (o₁ o₂ : O) (km : K) :
    seesWord a b c q₁ q₂ o₁ o₂ km =
      blockWord2 a [(b, q₁)] b o₁ o₂ (q₁ b) km (q₂ b) [(c, q₂)] := rfl

/-- **Dynamics01's one-cell one-event word is Dynamics04's one-cell block word.** -/
theorem sesWord_eq_blockWord (a b c : ℝ) (q₁ q₂ : ℝ → K) (o : O) :
    sesWord a b c q₁ q₂ o = blockWord a [(b, q₁)] b o (q₁ b) (q₂ b) [(c, q₂)] := rfl

end Word

/-! ## Realizations -/

section Real

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}

/-- A realization of an event-free prefix followed by `ms` depends on `ms` only through its realizations
from the end of the prefix. -/
theorem opRealizes_prefix_congr {ms ms' : List (OpPiece ℝ K O)} {u : V}
    (h : ∀ y, OpRealizes D Ev π ms y u ↔ OpRealizes D Ev π ms' y u) :
    ∀ (w : SegWord K) (a : ℝ) (x : V),
      OpRealizes D Ev π (segOps a w ++ ms) x u ↔ OpRealizes D Ev π (segOps a w ++ ms') x u
  | [], _, x => h x
  | (b, q) :: w, a, x => by
      constructor
      · intro hR
        have hR' : OpRealizes D Ev π (OpPiece.seg a b q :: (segOps b w ++ ms)) x u := hR
        obtain ⟨p, hab, hp, hpa, hag, hT⟩ := hR'
        exact ⟨p, hab, hp, hpa, hag, (opRealizes_prefix_congr h w b (p b)).1 hT⟩
      · intro hR
        have hR' : OpRealizes D Ev π (OpPiece.seg a b q :: (segOps b w ++ ms')) x u := hR
        obtain ⟨p, hab, hp, hpa, hag, hT⟩ := hR'
        exact ⟨p, hab, hp, hpa, hag, (opRealizes_prefix_congr h w b (p b)).2 hT⟩

/-- **A labelled realization does not read the time stamps of the two event pieces.**  Timing is carried
by the time chain (`chain_stamps`, `blockWord2_chain`), not by the stamps. -/
theorem opRealizes_stamp_iff {a b t₁ t₂ : ℝ} {w v : SegWord K} {o₁ o₂ : O} {k km l : K} {x u : V} :
    OpRealizes D Ev π (blockWord2At a w t₁ t₂ o₁ o₂ k km l b v) x u ↔
      OpRealizes D Ev π (blockWord2 a w b o₁ o₂ k km l v) x u :=
  opRealizes_prefix_congr
    (ms := OpPiece.evt t₁ o₁ k km :: OpPiece.evt t₂ o₂ km l :: segOps b v)
    (ms' := OpPiece.evt b o₁ k km :: OpPiece.evt b o₂ km l :: segOps b v) (fun _ => Iff.rfl) w a x

/-- **Two realized blocks and the two typed events between their actual presents, through ONE
intermediate.**  `y` is the end present of the realization of `w`, `m` the intermediate present, `z` the
start present of the realization of `v`.  The step of `o₁` is from `y` to `m` and the step of `o₂` from
that same `m` to `z`. -/
structure Ev2Join (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) (a : ℝ) (w : SegWord K) (b : ℝ)
    (o₁ o₂ : O) (v : SegWord K) (x y m z u : V) : Prop where
  pre : Realizes D π (pieces a w) x y
  ev₁ : Ev o₁ y m
  ev₂ : Ev o₂ m z
  post : Realizes D π (pieces b v) z u

variable {a b : ℝ} {w v : SegWord K} {o₁ o₂ : O} {x y m z u : V}

/-- The witness-indexed content, as a conjunction. -/
theorem ev2Join_iff :
    Ev2Join D Ev π a w b o₁ o₂ v x y m z u ↔
      Realizes D π (pieces a w) x y ∧ (Ev o₁ y m ∧ Ev o₂ m z) ∧ Realizes D π (pieces b v) z u :=
  ⟨fun h => ⟨h.pre, ⟨h.ev₁, h.ev₂⟩, h.post⟩, fun h => ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩

/-- **The labelled realization at the actual presents.**  The recorded readouts are the retained values
of the actual pre-event present, the actual intermediate and the actual post-event present. -/
theorem Ev2Join.realizes (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) :
    OpRealizes D Ev π (blockWord2 a w b o₁ o₂ (π y) (π m) (π z) v) x u :=
  opRealizes_prefix_intro w a
    (OpPiece.evt b o₁ (π y) (π m) :: OpPiece.evt b o₂ (π m) (π z) :: segOps b v) x y u h.pre
    ⟨m, h.ev₁, rfl, rfl, z, h.ev₂, rfl, rfl, (opRealizes_segOps v b z u).2 h.post⟩

/-- A labelled realization of the word has the unpacked content, at three event presents with the
recorded readouts.  The intermediate is existential here: the word records only its retained value. -/
theorem ev2Join_of_realizes (hEv : ∀ o x y, Ev o x y → D.E x y) {k km l : K}
    (h : OpRealizes D Ev π (blockWord2 a w b o₁ o₂ k km l v) x u) :
    ∃ y m z, Ev2Join D Ev π a w b o₁ o₂ v x y m z u ∧ π y = k ∧ π m = km ∧ π z = l := by
  obtain ⟨y, hy, hms⟩ := opRealizes_prefix_elim hEv w a _ x u h
  obtain ⟨m, hE₁, hk, hm, z, hE₂, -, hl, hR⟩ := hms
  exact ⟨y, m, z, ⟨hy, hE₁, hE₂, (opRealizes_segOps v b z u).1 hR⟩, hk, hm, hl⟩

/-- **A labelled realization of the word is an `Ev2Join` through some event presents with the recorded
readouts.** -/
theorem realizes_blockWord2_iff (hEv : ∀ o x y, Ev o x y → D.E x y) {k km l : K} :
    OpRealizes D Ev π (blockWord2 a w b o₁ o₂ k km l v) x u ↔
      ∃ y m z, Ev2Join D Ev π a w b o₁ o₂ v x y m z u ∧ π y = k ∧ π m = km ∧ π z = l := by
  constructor
  · exact ev2Join_of_realizes hEv
  · rintro ⟨y, m, z, h, rfl, rfl, rfl⟩
    exact h.realizes

/-- All five presents are formed. -/
theorem Ev2Join.formed (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) : D.Φ x ∧ D.Φ y ∧ D.Φ m ∧ D.Φ z ∧ D.Φ u :=
  ⟨Realizes.valid_start h.pre, (D.ev_valid (hEv o₁ y m h.ev₁)).1, (D.ev_valid (hEv o₁ y m h.ev₁)).2,
    (D.ev_valid (hEv o₂ m z h.ev₂)).2, Realizes.valid_end h.post⟩

/-- **Erasure**: an `Ev2Join` is an inherited realization of the erased pieces through the same
presents. -/
theorem Ev2Join.erased (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) :
    Realizes D π
      (pieces a w ++ KPiece.evt b (π y) (π m) :: KPiece.evt b (π m) (π z) :: pieces b v) x u := by
  have h' := opRealizes_realizes hEv _ x u h.realizes
  rw [blockWord2_forget] at h'
  exact h'

/-- **The timed run.**  With the first block ending at `b`, an `Ev2Join` is a run of `D` from `a` to the
end of the second block. -/
theorem Ev2Join.run (hEv : ∀ o x y, Ev o x y → D.E x y) (hb : endT a w = b)
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) : Run D a (endT b v) x u :=
  opRealizes_run hEv _ a (endT b v) x u (blockWord2_chain hb o₁ o₂ (π y) (π m) (π z) v) h.realizes

/-- **The run split at the instant.**  A run to `y` over `[a, b]`; the two events as zero-span runs at
`b` through the intermediate `m`; a run from `z` over the second block's span.  The two middle conjuncts
would hold at any instant (an event is a zero-span run wherever it is placed, `Ev2Join.run_instant`); it
is the first and the last conjunct, through `hb`, that pin the instant to `b`. -/
theorem Ev2Join.runs (hEv : ∀ o x y, Ev o x y → D.E x y) (hb : endT a w = b)
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) :
    Run D a b x y ∧ Run D b b y m ∧ Run D b b m z ∧ Run D b (endT b v) z u := by
  have r₁ : Run D a (endT a w) x y := word_run h.pre
  rw [hb] at r₁
  exact ⟨r₁, Run.ev (hEv o₁ y m h.ev₁), Run.ev (hEv o₂ m z h.ev₂), word_run h.post⟩

/-- The two events together are a zero-span run from the pre-event present to the post-event present. -/
theorem Ev2Join.run_instant (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) (t : ℝ) : Run D t t y z :=
  Run.seq (Run.ev (hEv o₁ y m h.ev₁)) (Run.ev (hEv o₂ m z h.ev₂))

/-! ### The one-cell case: Dynamics03's `SEESReal` -/

/-- **Dynamics03's unpacked two-event history is an `Ev2Join` of one-cell blocks**, through the same
presents: the actual end `p₁ b` of the first segment, the same intermediate, the actual start `p₂ b` of
the second. -/
theorem ev2Join_of_sees {c : ℝ} {q₁ q₂ : ℝ → K} {x' : V} {p₁ p₂ : ℝ → V}
    (h : SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m) :
    Ev2Join D Ev π a [(b, q₁)] b o₁ o₂ [(c, q₂)] x' (p₁ b) m (p₂ b) (p₂ c) :=
  ⟨⟨p₁, h.le₁, h.adm₁, h.start, h.prof₁, rfl, D.formed h.adm₁ b h.le₁ (le_refl b)⟩, h.ev₁, h.ev₂,
    ⟨p₂, h.le₂, h.adm₂, rfl, h.prof₂, rfl, D.formed h.adm₂ c h.le₂ (le_refl c)⟩⟩

/-- Conversely an `Ev2Join` of one-cell blocks has Dynamics03's unpacked content for some two segments
through the same five presents. -/
theorem ev2Join_single {c : ℝ} {q₁ q₂ : ℝ → K}
    (h : Ev2Join D Ev π a [(b, q₁)] b o₁ o₂ [(c, q₂)] x y m z u) :
    ∃ p₁ p₂ : ℝ → V, SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x p₁ p₂ m ∧ p₁ b = y ∧ p₂ b = z ∧ p₂ c = u := by
  have hp : Realizes D π [KPiece.seg a b q₁] x y := h.pre
  have hq : Realizes D π [KPiece.seg b c q₂] z u := h.post
  obtain ⟨p₁, hab, hp₁, hpa, hag₁, hy, -⟩ := hp
  obtain ⟨p₂, hbc, hp₂, hpb, hag₂, hu, -⟩ := hq
  refine ⟨p₁, p₂, ⟨hab, hbc, hp₁, hpa, hag₁, ?_, ?_, hp₂, hag₂⟩, hy, hpb, hu⟩
  · rw [hy]
    exact h.ev₁
  · rw [hpb]
    exact h.ev₂

/-! ### One carrying behaviour per block -/

/-- **The carrier form.**  `g` carries the first block and `g'` the second; the first event relates
`g b` to the intermediate `m` and the second relates `m` to `g' b`.  There is no time field: `g b` is the
end present of the first block when `endT a w = b` is also given (`Ev2Carry.join`). -/
structure Ev2Carry (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) (a : ℝ) (w : SegWord K) (b : ℝ)
    (o₁ o₂ : O) (v : SegWord K) (g g' : ℝ → V) (m : V) : Prop where
  pre : Carries D π g a w
  ev₁ : Ev o₁ (g b) m
  ev₂ : Ev o₂ m (g' b)
  post : Carries D π g' b v

variable {g g' : ℝ → V}

/-- Carriers give the `Ev2Join` through their own presents and the same intermediate. -/
theorem Ev2Carry.join (hb : endT a w = b) (h : Ev2Carry D Ev π a w b o₁ o₂ v g g' m) :
    Ev2Join D Ev π a w b o₁ o₂ v (g a) (g b) m (g' b) (g' (endT b v)) := by
  have r₁ := carries_realizes h.pre
  rw [hb] at r₁
  exact ⟨r₁, h.ev₁, h.ev₂, carries_realizes h.post⟩

/-- An `Ev2Join` has carriers through the same five presents. -/
theorem Ev2Join.carry (hb : endT a w = b) (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) :
    ∃ g g' : ℝ → V, Ev2Carry D Ev π a w b o₁ o₂ v g g' m ∧ g a = x ∧ g b = y ∧ g' b = z ∧
      g' (endT b v) = u := by
  obtain ⟨g, hc, hx, hy⟩ := realizes_carrier h.pre
  obtain ⟨g', hc', hz, hu⟩ := realizes_carrier h.post
  rw [hb] at hy
  refine ⟨g, g', ⟨hc, ?_, ?_, hc'⟩, hx, hy, hz, hu⟩
  · rw [hy]
    exact h.ev₁
  · rw [hz]
    exact h.ev₂

end Real

/-! ## Recutting either block -/

section Recut

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}
variable {a b : ℝ} {w w' v v' : SegWord K} {o₁ o₂ : O}

/-- **Recutting either block keeps all five actual presents.**  For subdivisions `w'` of `w` and `v'`
of `v`, the presents `x`, `y`, `m`, `z`, `u` join the recut blocks exactly when they join the original
ones.  The two steps `Ev o₁ y m`, `Ev o₂ m z` are literally the same components on both sides, so the
intermediate is not re-chosen. -/
theorem ev2Join_recut (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) {x y m z u : V} :
    Ev2Join D Ev π a w' b o₁ o₂ v' x y m z u ↔ Ev2Join D Ev π a w b o₁ o₂ v x y m z u :=
  ⟨fun h => ⟨(realizes_refines_iff hr₁).1 h.pre, h.ev₁, h.ev₂, (realizes_refines_iff hr₂).1 h.post⟩,
    fun h => ⟨(realizes_refines_iff hr₁).2 h.pre, h.ev₁, h.ev₂, (realizes_refines_iff hr₂).2 h.post⟩⟩

/-- **The same two behaviours and the same intermediate carry both presentations.** -/
theorem ev2Carry_recut (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) {g g' : ℝ → V} {m : V} :
    Ev2Carry D Ev π a w' b o₁ o₂ v' g g' m ↔ Ev2Carry D Ev π a w b o₁ o₂ v g g' m :=
  ⟨fun h => ⟨carries_rejoin hr₁ h.pre, h.ev₁, h.ev₂, carries_rejoin hr₂ h.post⟩,
    fun h => ⟨carries_restrict hr₁ h.pre, h.ev₁, h.ev₂, carries_restrict hr₂ h.post⟩⟩

/-- **The whole labelled realizations coincide** between fixed outer endpoints, for the same recorded
time, operations, order and three readouts. -/
theorem blockWord2_recut (hEv : ∀ o x y, Ev o x y → D.E x y) (hr₁ : Refines a w' w)
    (hr₂ : Refines b v' v) {k km l : K} {x u : V} :
    OpRealizes D Ev π (blockWord2 a w' b o₁ o₂ k km l v') x u ↔
      OpRealizes D Ev π (blockWord2 a w b o₁ o₂ k km l v) x u := by
  rw [realizes_blockWord2_iff hEv, realizes_blockWord2_iff hEv]
  constructor
  · rintro ⟨y, m, z, h, hk, hm, hl⟩
    exact ⟨y, m, z, (ev2Join_recut hr₁ hr₂).1 h, hk, hm, hl⟩
  · rintro ⟨y, m, z, h, hk, hm, hl⟩
    exact ⟨y, m, z, (ev2Join_recut hr₁ hr₂).2 h, hk, hm, hl⟩

/-- Two words around the same two recorded events have the same events: time, operation, readouts,
order.  No subdivision hypothesis is needed for this; that the event WITNESSES survive is
`ev2Join_recut`. -/
theorem recut2_event (k km l : K) :
    evtsOf (blockWord2 a w' b o₁ o₂ k km l v') = evtsOf (blockWord2 a w b o₁ o₂ k km l v) ∧
      opsOf (blockWord2 a w' b o₁ o₂ k km l v') = opsOf (blockWord2 a w b o₁ o₂ k km l v) := by
  rw [evtsOf_blockWord2, evtsOf_blockWord2, opsOf_blockWord2, opsOf_blockWord2]
  exact ⟨rfl, rfl⟩

/-- **What a recut of a joined history keeps**, in one statement.  Through the SAME five presents: the
recut blocks are joined; the labelled word has the same two events (time `b`, operations, order, the
readouts of the actual `y`, `m`, `z`); its erased pieces are chained in time from `a` to the same end,
both events at `b`; every cell of a recut block lies in a cell of the original block and has that
cell's profile on the closed recut cell; and no recut cell contains the event time in its interior.
(`Asc` is asked of the ORIGINAL blocks only.) -/
theorem ev2Join_recut_keeps (hw : Asc a w) (hb : endT a w = b) (hv : Asc b v)
    (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) {x y m z u : V}
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) :
    Ev2Join D Ev π a w' b o₁ o₂ v' x y m z u ∧
      evtsOf (blockWord2 a w' b o₁ o₂ (π y) (π m) (π z) v') =
        [(b, o₁, π y, π m), (b, o₂, π m, π z)] ∧
      KChain a ((blockWord2 a w' b o₁ o₂ (π y) (π m) (π z) v').map OpPiece.forget) (endT b v) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell a w' s e r →
        ∃ s₀ e₀ q₀, Cell a w s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell b v' s e r →
        ∃ s₀ e₀ q₀, Cell b v s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell a w' s e r → e ≤ b) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell b v' s e r → b ≤ s) := by
  have hc := blockWord2_chain (O := O) ((refines_endT hr₁).trans hb) o₁ o₂ (π y) (π m) (π z) v'
  rw [refines_endT hr₂] at hc
  obtain ⟨c₁, c₂⟩ := recut_cell (K := K) hr₁ hr₂
  obtain ⟨s₁, s₂⟩ := recut_cells_separated (K := K) hw hb hv hr₁ hr₂
  exact ⟨(ev2Join_recut hr₁ hr₂).2 h, evtsOf_blockWord2 _ _ _ _ _ _ _ _ _, hc,
    fun hc' => c₁ hc', fun hc' => c₂ hc', fun hc' => s₁ hc', fun hc' => s₂ hc'⟩

end Recut

/-! ## Exchange at word level -/

section Swap

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}
variable {a b : ℝ} {w w' v v' : SegWord K} {o₁ o₂ : O} {x y m m' z u : V}

/-- **An exchange at word level.**  If, between the SAME actual pre-event present `y` and post-event
present `z`, the operation `o₂` has a step to some `m'` and `o₁` a step from `m'`, the two blocks are
joined in the other order through the same `x`, `y`, `z`, `u` and the alternate intermediate `m'`.  This
only re-packages: it does not produce the two steps. -/
theorem Ev2Join.swap (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) (h₁ : Ev o₂ y m')
    (h₂ : Ev o₁ m' z) : Ev2Join D Ev π a w b o₂ o₁ v x y m' z u :=
  ⟨h.pre, h₁, h₂, h.post⟩

/-- **The supplied order joined through `m` and the other order joined through `m'`**, between the same
outer presents `x`, `u` and the same block-junction presents `y`, `z`. -/
def Exchanged (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) (a : ℝ) (w : SegWord K) (b : ℝ)
    (o₁ o₂ : O) (v : SegWord K) (x y m m' z u : V) : Prop :=
  Ev2Join D Ev π a w b o₁ o₂ v x y m z u ∧ Ev2Join D Ev π a w b o₂ o₁ v x y m' z u

/-- **What an exchange is, at fixed presents.**  The two orders are joined through `m` and `m'` exactly
when the supplied order is joined through `m` and the two steps of the other order exist between the
same `y` and `z` through `m'`.  Nothing about the blocks enters the second condition. -/
theorem exchanged_iff :
    Exchanged D Ev π a w b o₁ o₂ v x y m m' z u ↔
      Ev2Join D Ev π a w b o₁ o₂ v x y m z u ∧ Ev o₂ y m' ∧ Ev o₁ m' z :=
  ⟨fun h => ⟨h.1, h.2.ev₁, h.2.ev₂⟩, fun h => ⟨h.1, h.1.swap h.2.1 h.2.2⟩⟩

/-- **Exchange and recutting commute at fixed presents.**  For subdivisions of either block, the pair
"supplied order through `m`, other order through `m'`" holds for the recut blocks exactly when it holds
for the original ones: exchanging and then recutting, and recutting and then exchanging, have the same
pairs of intermediates between the same `x`, `y`, `z`, `u`.  No uniqueness of `m'` is asserted. -/
theorem exchanged_recut_iff (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) :
    Exchanged D Ev π a w' b o₁ o₂ v' x y m m' z u ↔ Exchanged D Ev π a w b o₁ o₂ v x y m m' z u :=
  ⟨fun h => ⟨(ev2Join_recut hr₁ hr₂).1 h.1, (ev2Join_recut hr₁ hr₂).1 h.2⟩,
    fun h => ⟨(ev2Join_recut hr₁ hr₂).2 h.1, (ev2Join_recut hr₁ hr₂).2 h.2⟩⟩

/-- The relation is symmetric in the two orders. -/
theorem exchanged_swap :
    Exchanged D Ev π a w b o₁ o₂ v x y m m' z u ↔ Exchanged D Ev π a w b o₂ o₁ v x y m' m z u :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The outer presents of an exchanged pair are joined by a timed run over the span.  A `Run` records
endpoints only, so this is ONE statement, obtained from the supplied order alone; it does not see the
order of the events. -/
theorem Exchanged.run (hEv : ∀ o x y, Ev o x y → D.E x y) (hb : endT a w = b)
    (h : Exchanged D Ev π a w b o₁ o₂ v x y m m' z u) : Run D a (endT b v) x u :=
  h.1.run hEv hb

end Swap

/-! ## Replay of the fixed two-event word from a chosen formed start -/

section Replay

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}
variable {a b : ℝ} {w v : SegWord K} {o₁ o₂ : O}

/-- Only the two recorded operations have to replay. -/
theorem wordFit_blockWord2 (he₁ : OpFitAt D Ev π o₁) (he₂ : OpFitAt D Ev π o₂) (k km l : K) :
    WordFit D Ev π (blockWord2 a w b o₁ o₂ k km l v) := by
  intro t o' k' l' hm
  rcases evt_mem_blockWord2 hm with ⟨-, e, -, -⟩ | ⟨-, e, -, -⟩
  · rw [e]
    exact he₁
  · rw [e]
    exact he₂

/-- **Replay of the fixed two-event history from a chosen formed start with the same retained value.**
The SAME word — the same two operations in the same order at the same recorded time, every interval
profile — is realized from `x'`, through the replay's OWN three event presents `y'`, `m'`, `z'`, whose
retained values are those of the witnessed `y`, `m`, `z`; the retained end is kept.  Nothing is asserted
about the unretained content of `y'`, `m'`, `z'`. -/
theorem ev2Join_replay (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    (he₁ : OpFitAt D Ev π o₁) (he₂ : OpFitAt D Ev π o₂) {x y m z u : V}
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) {x' : V} (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y' m' z' u' : V, Ev2Join D Ev π a w b o₁ o₂ v x' y' m' z' u' ∧ π y' = π y ∧ π m' = π m ∧
      π z' = π z ∧ π u' = π u := by
  obtain ⟨u', hR, hu'⟩ :=
    opRealizes_lift hEv hs (wordFit_blockWord2 he₁ he₂ (π y) (π m) (π z)) h.realizes hx' hπ
  obtain ⟨y', m', z', hJ, hy', hm', hz'⟩ := ev2Join_of_realizes hEv hR
  exact ⟨y', m', z', u', hJ, hy', hm', hz', hu'⟩

/-- **Recutting the replay keeps the replay's own presents**, its own intermediate included. -/
theorem ev2Join_replay_recut (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    (he₁ : OpFitAt D Ev π o₁) (he₂ : OpFitAt D Ev π o₂) {x y m z u : V}
    (h : Ev2Join D Ev π a w b o₁ o₂ v x y m z u) {x' : V} (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y' m' z' u' : V, Ev2Join D Ev π a w b o₁ o₂ v x' y' m' z' u' ∧ π y' = π y ∧ π m' = π m ∧
      π z' = π z ∧ π u' = π u ∧
      ∀ {w' v' : SegWord K}, Refines a w' w → Refines b v' v →
        Ev2Join D Ev π a w' b o₁ o₂ v' x' y' m' z' u' := by
  obtain ⟨y', m', z', u', hJ, hy', hm', hz', hu'⟩ := ev2Join_replay hEv hs he₁ he₂ h hx' hπ
  exact ⟨y', m', z', u', hJ, hy', hm', hz', hu', fun hr₁ hr₂ => (ev2Join_recut hr₁ hr₂).2 hJ⟩

/-- **At the retained level replay is an equivalence**: two formed presents with the same retained value
realize the same two-event word to the same retained ends. -/
theorem blockWord2_replay_iff (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    (he₁ : OpFitAt D Ev π o₁) (he₂ : OpFitAt D Ev π o₂) {k km l : K} {x x' : V} (hx : D.Φ x)
    (hx' : D.Φ x') (hπ : π x' = π x) (n : K) :
    (∃ u, OpRealizes D Ev π (blockWord2 a w b o₁ o₂ k km l v) x u ∧ π u = n) ↔
      (∃ u', OpRealizes D Ev π (blockWord2 a w b o₁ o₂ k km l v) x' u' ∧ π u' = n) := by
  constructor
  · rintro ⟨u, hR, hn⟩
    obtain ⟨u', hR', hu'⟩ := opRealizes_lift hEv hs (wordFit_blockWord2 he₁ he₂ k km l) hR hx' hπ
    exact ⟨u', hR', hu'.trans hn⟩
  · rintro ⟨u', hR', hn⟩
    obtain ⟨u, hR, hu⟩ := opRealizes_lift hEv hs (wordFit_blockWord2 he₁ he₂ k km l) hR' hx hπ.symm
    exact ⟨u, hR, hu.trans hn⟩

end Replay

end

end ASIMath.Dynamics.TwoEvent
