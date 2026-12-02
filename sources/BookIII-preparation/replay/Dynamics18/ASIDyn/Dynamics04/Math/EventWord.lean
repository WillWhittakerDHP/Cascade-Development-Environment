import ASIDyn.Dynamics01.Math.Labelled
import ASIDyn.Dynamics02.Math.Refine

/-!
# ASIDyn.Dynamics04.Math.EventWord — two event-free blocks joined by one typed event

STATUS: Private candidate of the isolated ASI extension (Dynamics04; not accepted, not promoted; Cascade
unchanged).  Real time; generic over a dynamics `D : Dyn ℝ V`, an operation-indexed step relation
`Ev : O → V → V → Prop` and a retained description `π : V → K`.  No pair structure, no physics.
Declarations are in the namespace `ASIMath.Dynamics.EventAssembly`.

## The gap this file closes

Dynamics01 (`ASIMath.Dynamics`, module `ASIDyn.Dynamics01.Math.Labelled`) has labelled words `OpPiece`,
their realization `OpRealizes` through shared presents, and ONE segment–event–segment word `sesWord`
with a single profile on each side.  Dynamics02 (`ASIMath.Dynamics.TimeSubdivision`) has event-free
segment words `SegWord`, their pieces, carriers and subdivisions, and `junction_recut` for a FIXED
relation on two endpoint presents.  Neither says what a labelled history is whose two sides are cut
words, and an unlabelled run obtained by erasure does not keep which operation took place.

## Objects

* `segOps a w` — the pieces of an event-free word as labelled pieces (no event piece).
* `blockWord a w b o k l v` — the labelled word: the cells of `w` from `a`, then ONE event piece at the
  time `b` of the operation `o` with retained readouts `k` (before) and `l` (after), then the cells of `v`
  from `b`.  The event time, the operation and both readouts are syntactic parts of the word.
* `EvJoin D Ev π a w b o v x y z u` — the unpacked content with its four presents NAMED: a realization
  of `w` from `x` to `y`, the step `Ev o y z`, a realization of `v` from `z` to `u`.  `y` is the actual end
  present of the first block and `z` the actual start present of the second.
* `EvCarry D Ev π a w b o v g g'` — one carrying behaviour per block: the event relates `g b` and
  `g' b`, two presents at the same time `b`.  It has the content of `EvJoin` ONLY TOGETHER WITH
  `endT a w = b` (`EvCarry.join`, `EvJoin.carry`): a carrier is constrained on its block's span, so
  without that equation `g b` need not be the end present of the first block.

## Results

* `opRealizes_segOps` (**the event-free bridge**): on an event-free labelled word `OpRealizes` IS the
  inherited `Realizes` of the pieces.  No label has to be recovered, because there is none.
* `realizes_blockWord_iff`: under `hEv` (every labelled step is an event of `D`; needed for the empty
  first block) a labelled realization of `blockWord` between `x` and `u` is exactly an `EvJoin` through
  SOME pair of event presents `y`, `z` whose retained values are the recorded readouts.
* `opsOf_blockWord`, `evtsOf_blockWord`: the word has exactly one event: its time, operation, readouts.
* `blockWord_forget`, `erasure_not_injective`, `EvJoin.erased`, `EvJoin.relabel`: erasure forgets exactly
  the operation; words differing only in the operation have the same erased pieces; the blocks do not
  read the label.
* `blockWord_chain`, `EvJoin.run`: with `endT a w = b` the erased pieces are chained in time from `a` to
  `endT b v` and the realization is a timed `Run`.
* `EvCarry.join`, `EvJoin.carry`: the two presentations have the same four presents.
* `EvJoin.formed`: all four presents are formed.

Scope.  One event.  The two blocks are separate words.  The time recorded on the event piece is a tag:
the inherited `OpRealizes` does not read the time of an event piece (`b` is also the start of the second
block, which is read when that block is nonempty), and neither `EvJoin` nor `EvCarry` states
`endT a w = b`.  That equation is a HYPOTHESIS wherever time is read (`blockWord_chain`, `EvJoin.run`,
`EvCarry.join`, `EvJoin.carry`, `block_cells_separated`); with it the event time is the end of the first
block and the start of the second and, for strictly increasing cuts on each side, is never inside a
cell.  The pair-level files supply it through
`Frame`.  Without it the recut and replay statements remain true and say nothing about time.
Erasure: `blockWord_forget` and `erasure_not_injective` are statements about WORDS (the erased pieces do
not contain the operation).  That an erased realization can exist where the labelled one does not is shown
on a model in `ASIDyn.Dynamics04.Interp.ThermalEvent` (`erasure_not_equivalent`), not here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.EventAssembly

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision

noncomputable section

/-! ## The labelled word of two blocks and one event -/

section Word

variable {K O : Type}

/-- The cells of an event-free word started at `a`, as labelled pieces.  There is no event piece. -/
def segOps : ℝ → SegWord K → List (OpPiece ℝ K O)
  | _, [] => []
  | a, (b, q) :: w => OpPiece.seg a b q :: segOps b w

/-- **The labelled word of two blocks and one event**: the cells of `w` from `a`; the operation `o` at
the time `b` with readouts `k` before and `l` after; the cells of `v` from `b`. -/
def blockWord (a : ℝ) (w : SegWord K) (b : ℝ) (o : O) (k l : K) (v : SegWord K) :
    List (OpPiece ℝ K O) :=
  segOps a w ++ OpPiece.evt b o k l :: segOps b v

@[simp] theorem segOps_nil (a : ℝ) : segOps (O := O) a ([] : SegWord K) = [] := rfl

@[simp] theorem segOps_cons (a b : ℝ) (q : ℝ → K) (w : SegWord K) :
    segOps (O := O) a ((b, q) :: w) = OpPiece.seg a b q :: segOps b w := rfl

/-- Forgetting the (absent) labels of an event-free word gives its inherited pieces. -/
theorem segOps_forget : ∀ (w : SegWord K) (a : ℝ),
    (segOps (O := O) a w).map OpPiece.forget = pieces a w
  | [], _ => rfl
  | (b, q) :: w, a => by
      show KPiece.seg a b q :: (segOps (O := O) b w).map OpPiece.forget = KPiece.seg a b q :: pieces b w
      rw [segOps_forget w b]

/-- The events of a labelled word with their time, operation and both readouts, in order. -/
def evtsOf : List (OpPiece ℝ K O) → List (ℝ × O × K × K)
  | [] => []
  | OpPiece.seg _ _ _ :: ms => evtsOf ms
  | OpPiece.evt a o k l :: ms => (a, o, k, l) :: evtsOf ms

theorem evtsOf_segOps_append : ∀ (w : SegWord K) (a : ℝ) (ms : List (OpPiece ℝ K O)),
    evtsOf (segOps a w ++ ms) = evtsOf ms
  | [], _, _ => rfl
  | (b, q) :: w, a, ms => by
      show evtsOf (OpPiece.seg a b q :: (segOps b w ++ ms)) = evtsOf ms
      exact evtsOf_segOps_append w b ms

theorem opsOf_segOps_append : ∀ (w : SegWord K) (a : ℝ) (ms : List (OpPiece ℝ K O)),
    opsOf (segOps a w ++ ms) = opsOf ms
  | [], _, _ => rfl
  | (b, q) :: w, a, ms => by
      show opsOf (OpPiece.seg a b q :: (segOps b w ++ ms)) = opsOf ms
      exact opsOf_segOps_append w b ms

/-- An event-free word has no events. -/
theorem evtsOf_segOps (w : SegWord K) (a : ℝ) : evtsOf (segOps (O := O) a w) = [] := by
  have h := evtsOf_segOps_append (O := O) w a []
  rw [List.append_nil] at h
  exact h

/-- **The word has exactly one event**: at the time `b`, of the operation `o`, with readouts `k`, `l`. -/
theorem evtsOf_blockWord (a : ℝ) (w : SegWord K) (b : ℝ) (o : O) (k l : K) (v : SegWord K) :
    evtsOf (blockWord a w b o k l v) = [(b, o, k, l)] := by
  show evtsOf (segOps a w ++ OpPiece.evt b o k l :: segOps b v) = [(b, o, k, l)]
  rw [evtsOf_segOps_append]
  show (b, o, k, l) :: evtsOf (segOps (O := O) b v) = [(b, o, k, l)]
  rw [evtsOf_segOps]

/-- The same through Dynamics01's `opsOf`: one operation, at the time `b`. -/
theorem opsOf_blockWord (a : ℝ) (w : SegWord K) (b : ℝ) (o : O) (k l : K) (v : SegWord K) :
    opsOf (blockWord a w b o k l v) = [(b, o)] := by
  show opsOf (segOps a w ++ OpPiece.evt b o k l :: segOps b v) = [(b, o)]
  rw [opsOf_segOps_append]
  show (b, o) :: opsOf (segOps (O := O) b v) = [(b, o)]
  have h := opsOf_segOps_append (O := O) v b []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-- An event piece is not among the pieces of an event-free word. -/
theorem evt_not_mem_segOps {t : ℝ} {o : O} {k l : K} : ∀ (w : SegWord K) (a : ℝ),
    OpPiece.evt t o k l ∉ segOps (O := O) a w
  | [], _ => fun h => by simp at h
  | (b, q) :: w, a => fun h => by
      have h' : OpPiece.evt t o k l ∈ OpPiece.seg a b q :: segOps (O := O) b w := h
      rcases List.mem_cons.1 h' with e | h''
      · cases e
      · exact evt_not_mem_segOps w b h''

/-- The only event piece of the word is the recorded one. -/
theorem evt_mem_blockWord {t : ℝ} {o' o : O} {k' l' k l : K} {a b : ℝ} {w v : SegWord K}
    (h : OpPiece.evt t o' k' l' ∈ blockWord a w b o k l v) : t = b ∧ o' = o ∧ k' = k ∧ l' = l := by
  have h' : OpPiece.evt t o' k' l' ∈ segOps a w ++ OpPiece.evt b o k l :: segOps b v := h
  rcases List.mem_append.1 h' with h₁ | h₂
  · exact absurd h₁ (evt_not_mem_segOps w a)
  · rcases List.mem_cons.1 h₂ with e | h₃
    · cases e
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd h₃ (evt_not_mem_segOps v b)

/-- **Erasure forgets exactly the operation.**  The erased pieces of the word are the pieces of the two
blocks with one unlabelled event piece between them; the operation does not occur in them. -/
theorem blockWord_forget (a : ℝ) (w : SegWord K) (b : ℝ) (o : O) (k l : K) (v : SegWord K) :
    (blockWord a w b o k l v).map OpPiece.forget = pieces a w ++ KPiece.evt b k l :: pieces b v := by
  show (segOps a w ++ OpPiece.evt b o k l :: segOps b v).map OpPiece.forget = _
  rw [List.map_append, segOps_forget]
  show pieces a w ++ KPiece.evt b k l :: (segOps (O := O) b v).map OpPiece.forget = _
  rw [segOps_forget]

/-- **The erased word does not determine the operation.**  Two words that differ only in the operation
have the same erased pieces and different operation lists: nothing read from the erased pieces can say
which operation took place. -/
theorem erasure_not_injective {o o' : O} (hne : o ≠ o') (a : ℝ) (w : SegWord K) (b : ℝ) (k l : K)
    (v : SegWord K) :
    (blockWord a w b o k l v).map OpPiece.forget = (blockWord a w b o' k l v).map OpPiece.forget ∧
      opsOf (blockWord a w b o k l v) ≠ opsOf (blockWord a w b o' k l v) := by
  refine ⟨by rw [blockWord_forget, blockWord_forget], ?_⟩
  rw [opsOf_blockWord, opsOf_blockWord]
  intro h
  exact hne (Prod.mk.inj (List.cons.inj h).1).2

/-- The erased pieces of an event-free prefix followed by `ms` are chained from `a` when `ms` is chained
from the end of the prefix. -/
theorem chain_segOps_append : ∀ (w : SegWord K) (a : ℝ) (ms : List (OpPiece ℝ K O)) (c : ℝ),
    KChain (endT a w) (ms.map OpPiece.forget) c →
      KChain a ((segOps a w ++ ms).map OpPiece.forget) c
  | [], _, _, _, h => h
  | (b, q) :: w, a, ms, c, h => by
      show KChain a (KPiece.seg a b q :: (segOps b w ++ ms).map OpPiece.forget) c
      exact ⟨rfl, chain_segOps_append w b ms c h⟩

/-- **The time chain after erasure.**  With the first block ending at `b`, the erased pieces of the word
follow one another from `a` to the end of the second block, the event piece standing at `b`. -/
theorem blockWord_chain {a b : ℝ} {w : SegWord K} (hb : endT a w = b) (o : O) (k l : K)
    (v : SegWord K) :
    KChain a ((blockWord a w b o k l v).map OpPiece.forget) (endT b v) := by
  refine chain_segOps_append w a _ _ ?_
  show KChain (endT a w) (KPiece.evt b k l :: (segOps (O := O) b v).map OpPiece.forget) (endT b v)
  rw [segOps_forget, hb]
  exact ⟨rfl, pieces_kchain v b⟩

/-- Every cell of the first block ends no later than `b` and every cell of the second starts no earlier:
the event time is never inside a cell.  (Strictly increasing cuts on each side.) -/
theorem block_cells_separated {a b : ℝ} {w v : SegWord K} (hw : Asc a w) (hb : endT a w = b)
    (hv : Asc b v) :
    (∀ {s e : ℝ} {r : ℝ → K}, Cell a w s e r → s < e ∧ e ≤ b) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell b v s e r → b ≤ s ∧ s < e) := by
  constructor
  · intro s e r hc
    obtain ⟨-, h2, h3⟩ := cell_span hw hc
    exact ⟨h2, by rw [← hb]; exact h3⟩
  · intro s e r hc
    obtain ⟨h1, h2, -⟩ := cell_span hv hc
    exact ⟨h1, h2⟩

end Word

/-! ## Realizations -/

section Real

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}

/-- The start of a labelled realization is formed (the labelled steps are events of `D`). -/
theorem opRealizes_valid_start (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ {ms : List (OpPiece ℝ K O)} {x y : V}, OpRealizes D Ev π ms x y → D.Φ x
  | [], _, _, h => h.2
  | OpPiece.seg a b _ :: _, _, _, h => by
      obtain ⟨p, hab, hp, hpa, -, -⟩ := h
      rw [← hpa]
      exact D.formed hp a (le_refl a) hab
  | OpPiece.evt _ o _ _ :: _, x, _, h => by
      obtain ⟨z, hE, -, -, -⟩ := h
      exact (D.ev_valid (hEv o x z hE)).1

/-- **The event-free bridge.**  On the labelled pieces of an event-free word, a labelled realization is
exactly the inherited realization of the word's pieces, between the same presents. -/
theorem opRealizes_segOps : ∀ (w : SegWord K) (a : ℝ) (x y : V),
    OpRealizes D Ev π (segOps a w) x y ↔ Realizes D π (pieces a w) x y
  | [], _, _, _ => Iff.rfl
  | (b, q) :: w, a, x, y => by
      constructor
      · intro h
        have h' : OpRealizes D Ev π (OpPiece.seg a b q :: segOps b w) x y := h
        obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h'
        exact ⟨p, hab, hp, hpa, hag, (opRealizes_segOps w b (p b) y).1 hR⟩
      · intro h
        have h' : Realizes D π (KPiece.seg a b q :: pieces b w) x y := h
        obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h'
        exact ⟨p, hab, hp, hpa, hag, (opRealizes_segOps w b (p b) y).2 hR⟩

/-- An event-free prefix realized up to `y`, then the rest from `y`: a realization of the whole. -/
theorem opRealizes_prefix_intro : ∀ (w : SegWord K) (a : ℝ) (ms : List (OpPiece ℝ K O)) (x y u : V),
    Realizes D π (pieces a w) x y → OpRealizes D Ev π ms y u →
      OpRealizes D Ev π (segOps a w ++ ms) x u
  | [], _, _, _, _, _, h, hms => by
      obtain ⟨e, -⟩ := h
      rw [e]
      exact hms
  | (b, q) :: w, a, ms, x, y, u, h, hms => by
      have h' : Realizes D π (KPiece.seg a b q :: pieces b w) x y := h
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h'
      exact ⟨p, hab, hp, hpa, hag, opRealizes_prefix_intro w b ms (p b) y u hR hms⟩

/-- A realization of an event-free prefix followed by `ms` passes through one present at the end of the
prefix. -/
theorem opRealizes_prefix_elim (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ (w : SegWord K) (a : ℝ) (ms : List (OpPiece ℝ K O)) (x u : V),
      OpRealizes D Ev π (segOps a w ++ ms) x u →
        ∃ y, Realizes D π (pieces a w) x y ∧ OpRealizes D Ev π ms y u
  | [], _, _, x, _, h => ⟨x, ⟨rfl, opRealizes_valid_start hEv h⟩, h⟩
  | (b, q) :: w, a, ms, x, u, h => by
      have h' : OpRealizes D Ev π (OpPiece.seg a b q :: (segOps b w ++ ms)) x u := h
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h'
      obtain ⟨y, hy, hms⟩ := opRealizes_prefix_elim hEv w b ms (p b) u hR
      exact ⟨y, ⟨p, hab, hp, hpa, hag, hy⟩, hms⟩

/-- **Two realized blocks and the typed event between their actual presents.**  `y` is the end present
of the realization of `w` and `z` the start present of the realization of `v`; the step of the operation
`o` relates exactly these two. -/
structure EvJoin (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) (a : ℝ) (w : SegWord K) (b : ℝ)
    (o : O) (v : SegWord K) (x y z u : V) : Prop where
  pre : Realizes D π (pieces a w) x y
  ev : Ev o y z
  post : Realizes D π (pieces b v) z u

variable {a b : ℝ} {w v : SegWord K} {o : O} {x y z u : V}

/-- The unpacked content is a labelled realization of the word whose recorded readouts are the retained
values of the two actual event presents. -/
theorem EvJoin.realizes (h : EvJoin D Ev π a w b o v x y z u) :
    OpRealizes D Ev π (blockWord a w b o (π y) (π z) v) x u :=
  opRealizes_prefix_intro w a (OpPiece.evt b o (π y) (π z) :: segOps b v) x y u h.pre
    ⟨z, h.ev, rfl, rfl, (opRealizes_segOps v b z u).2 h.post⟩

/-- A labelled realization of the word has the unpacked content, at event presents with the recorded
readouts. -/
theorem evJoin_of_realizes (hEv : ∀ o x y, Ev o x y → D.E x y) {k l : K}
    (h : OpRealizes D Ev π (blockWord a w b o k l v) x u) :
    ∃ y z, EvJoin D Ev π a w b o v x y z u ∧ π y = k ∧ π z = l := by
  obtain ⟨y, hy, hms⟩ := opRealizes_prefix_elim hEv w a _ x u h
  obtain ⟨z, hE, hk, hl, hR⟩ := hms
  exact ⟨y, z, ⟨hy, hE, (opRealizes_segOps v b z u).1 hR⟩, hk, hl⟩

/-- **A labelled realization of the word is an `EvJoin` through some event presents with the recorded
readouts.** -/
theorem realizes_blockWord_iff (hEv : ∀ o x y, Ev o x y → D.E x y) {k l : K} :
    OpRealizes D Ev π (blockWord a w b o k l v) x u ↔
      ∃ y z, EvJoin D Ev π a w b o v x y z u ∧ π y = k ∧ π z = l := by
  constructor
  · exact evJoin_of_realizes hEv
  · rintro ⟨y, z, h, rfl, rfl⟩
    exact h.realizes

/-- All four presents are formed. -/
theorem EvJoin.formed (hEv : ∀ o x y, Ev o x y → D.E x y) (h : EvJoin D Ev π a w b o v x y z u) :
    D.Φ x ∧ D.Φ y ∧ D.Φ z ∧ D.Φ u :=
  ⟨Realizes.valid_start h.pre, (D.ev_valid (hEv o y z h.ev)).1, (D.ev_valid (hEv o y z h.ev)).2,
    Realizes.valid_end h.post⟩

/-- **Erasure.**  An `EvJoin` is an inherited realization of the erased pieces, through the same presents.
Only this direction is proved here.  The erased event piece says that SOME event of `D` has the two
readouts; a model where the erased pieces are realized and the labelled word is not is
`ASIDyn.Dynamics04.Interp.ThermalEvent.erasure_not_equivalent`. -/
theorem EvJoin.erased (hEv : ∀ o x y, Ev o x y → D.E x y) (h : EvJoin D Ev π a w b o v x y z u) :
    Realizes D π (pieces a w ++ KPiece.evt b (π y) (π z) :: pieces b v) x u := by
  have h' := opRealizes_realizes hEv _ x u h.realizes
  rw [blockWord_forget] at h'
  exact h'

/-- The two blocks do not read the label: any operation whose step relates the same two actual presents
joins the same blocks through the same four presents. -/
theorem EvJoin.relabel {o' : O} (h : EvJoin D Ev π a w b o v x y z u) (hE : Ev o' y z) :
    EvJoin D Ev π a w b o' v x y z u :=
  ⟨h.pre, hE, h.post⟩

/-- **The timed run.**  With the first block ending at `b`, an `EvJoin` is a run of `D` from `a` to the
end of the second block: the first block, the event at `b`, the second block. -/
theorem EvJoin.run (hEv : ∀ o x y, Ev o x y → D.E x y) (hb : endT a w = b)
    (h : EvJoin D Ev π a w b o v x y z u) : Run D a (endT b v) x u :=
  opRealizes_run hEv _ a (endT b v) x u (blockWord_chain hb o (π y) (π z) v) h.realizes

/-- The run splits at the event: a run to `y` over `[a, b]`, the event, a run from `z` over the second
block's span. -/
theorem EvJoin.runs (hEv : ∀ o x y, Ev o x y → D.E x y) (hb : endT a w = b)
    (h : EvJoin D Ev π a w b o v x y z u) :
    Run D a b x y ∧ D.E y z ∧ Run D b (endT b v) z u := by
  have r₁ : Run D a (endT a w) x y := word_run h.pre
  rw [hb] at r₁
  exact ⟨r₁, hEv o y z h.ev, word_run h.post⟩

/-! ## One carrying behaviour per block -/

/-- **The carrier form.**  `g` carries the first block and `g'` the second; the event of `o` relates the
presents `g b` and `g' b`, both at the time `b`.  There is no time field: `g b` is the end present of the
first block when `endT a w = b` is also given (`EvCarry.join`), and need not be otherwise. -/
structure EvCarry (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) (a : ℝ) (w : SegWord K) (b : ℝ)
    (o : O) (v : SegWord K) (g g' : ℝ → V) : Prop where
  pre : Carries D π g a w
  ev : Ev o (g b) (g' b)
  post : Carries D π g' b v

variable {g g' : ℝ → V}

/-- Carriers give the `EvJoin` through their own presents: the event presents are `g b` and `g' b`. -/
theorem EvCarry.join (hb : endT a w = b) (h : EvCarry D Ev π a w b o v g g') :
    EvJoin D Ev π a w b o v (g a) (g b) (g' b) (g' (endT b v)) := by
  have r₁ := carries_realizes h.pre
  rw [hb] at r₁
  exact ⟨r₁, h.ev, carries_realizes h.post⟩

/-- An `EvJoin` has carriers through the same four presents. -/
theorem EvJoin.carry (hb : endT a w = b) (h : EvJoin D Ev π a w b o v x y z u) :
    ∃ g g' : ℝ → V, EvCarry D Ev π a w b o v g g' ∧ g a = x ∧ g b = y ∧ g' b = z ∧
      g' (endT b v) = u := by
  obtain ⟨g, hc, hx, hy⟩ := realizes_carrier h.pre
  obtain ⟨g', hc', hz, hu⟩ := realizes_carrier h.post
  rw [hb] at hy
  refine ⟨g, g', ⟨hc, ?_, hc'⟩, hx, hy, hz, hu⟩
  rw [hy, hz]
  exact h.ev

/-- **The retained profiles of a carrier form.**  On every cell of either block the carrying behaviour
has the cell's supplied profile. -/
theorem EvCarry.profiles (h : EvCarry D Ev π a w b o v g g') :
    (∀ {s e : ℝ} {r : ℝ → K}, Cell a w s e r → Agree s e (fun t => π (g t)) r) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell b v s e r → Agree s e (fun t => π (g' t)) r) := by
  have cellProfile : ∀ {f : ℝ → V} {w₀ : SegWord K} {a₀ s e : ℝ} {r : ℝ → K},
      Carries D π f a₀ w₀ → Cell a₀ w₀ s e r → Agree s e (fun t => π (f t)) r := by
    intro f w₀
    induction w₀ with
    | nil => exact fun _ hc => False.elim hc
    | cons c w₀ ih =>
        obtain ⟨b₀, q₀⟩ := c
        intro a₀ s e r hcar hc
        rcases hc with ⟨rfl, rfl, rfl⟩ | hc
        · exact hcar.2.2.1
        · exact ih hcar.2.2.2 hc
  exact ⟨fun hc => cellProfile h.pre hc, fun hc => cellProfile h.post hc⟩

end Real

end

end ASIMath.Dynamics.EventAssembly
