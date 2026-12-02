import ASIDyn.Dynamics06.Math.TwoEventWord

/-!
# ASIDyn.Dynamics10.Math.SchedWord — event-free blocks joined by ordered typed events at several scheduled times

STATUS: Private candidate of the isolated ASI extension (Dynamics10; not accepted, not promoted; Cascade
unchanged).  Real time; generic over a dynamics `D : Dyn ℝ V`, an operation-indexed step relation
`Ev : O → V → V → Prop` and a retained description `π : V → K`.  No pair structure, no physics.
Declarations are in the namespace `ASIMath.Dynamics.Schedule`.

## The gap this file closes

Dynamics04 joins two event-free blocks by ONE typed event (`blockWord`, `EvJoin`); Dynamics06 by TWO
ordered events at one instant through one named intermediate (`blockWord2`, `Ev2Join`).  Dynamics01's
labelled words (`OpPiece`, `OpRealizes`) allow any finite list of pieces, but there the presents between
pieces are existentially hidden.  Here a finite SCHEDULE of blocks and event groups is given, and every
junction present is NAMED: the end of each block, the present after each operation of each group, and
the end of each later block.

## Objects

* `EvPath Ev y os ns` — the operations `os`, in order, step from `y` through the presents `ns`: `ns`
  lists the present AFTER each operation.  For `[o₁, o₂]` and `[n, z]`: `Ev o₁ y n ∧ Ev o₂ n z`.
  `lastP y ns` is the present after the last operation (`y` itself for no operation).
* `GStage K O` — one scheduled stage: the event time, the ordered operations at that time, and the
  event-free word of the block that follows, read from that time.
* `StageWit V` — the named presents of one stage: `after` (the present after each operation; the last
  one is the start of the stage's block) and `stop` (the end of the stage's block).
* `SchedJoin D Ev π a w sts x y wts` — the first block `w` is realized from `x` to `y`; then for each
  stage, in order, the typed chain from the end of the previous block through that stage's `after`
  presents, and the stage's block realized from the last of them to its `stop`.  All junctions are
  indices of the proposition.
* `schedWord a w sts kls` — the labelled word: the cells of each block and, for each stage, one
  `OpPiece.evt` per operation stamped with the stage's time, with supplied readouts `kls`.
* `TFrame a w sts` — the time hypotheses: each block ends at the time of the next stage.

## Results

* `SchedJoin.realizes`, `schedJoin_of_realizes`, `realizes_schedWord_iff`: a labelled realization of the
  schedule word is a `SchedJoin` through SOME junction presents with the recorded readouts.  The
  witness-indexed statement is `SchedJoin`; this one is existential and says so.
* `evtsOf_schedWord`, `opsOf_schedWord`: for readout lists that fit the schedule (`KShape`) the word has
  exactly the scheduled events, in order, with their stamps, operations and readouts.  (`schedWord`
  truncates on lists that do not fit; `KShape` is the guard.  The lengths of `keysOf` of a history
  always fit; it satisfies `KShape` when every stage has an operation, `keysOf_shape`.)
* `schedWord_chain`, `SchedJoin.run`: under `TFrame` the erased pieces are chained in time over the
  whole span and the realization is a timed `Run` (Dynamics01 `opRealizes_run`).
* `schedJoin_recut`, `schedEvts_recut`, `srefines_scell_within`, `scell_span`, `scell_separated`:
  subdividing any block keeps every named junction — including those between successive operations at
  one instant — the events, the end time, and on-cell agreement of profiles; no cell straddles a
  scheduled time.
* `schedJoin_append_iff`, `schedWord_append`, `evPath_append_iff`, `schedJoin_split_ops`: the law of
  splitting at a named junction: at a stage boundary, between successive operations of one chain, and
  the presentation of one multi-operation stage as single stages separated by empty blocks.
  `schedJoin_erased_append`: after erasure the two parts are composed by the inherited UNTIMED
  `ASIMath.TimedInput.realizes_append`, whose existential junction present is witnessed by the named
  one (one direction; the inherited timed `Plan` theorems are not compared).
* `schedJoin_nil_iff`, `schedJoin_one_iff`, `schedJoin_two_iff`, `schedWord_one`, `schedWord_two`: the
  event-free case, Dynamics04's `EvJoin` / `blockWord` and Dynamics06's `Ev2Join` / `blockWord2` are the
  schedules with no stage, one stage with one operation, one stage with two operations.
* `SESReal.evJoin`, `evJoin_sesReal`: Dynamics01's one-cell `SESReal` and Dynamics04's `EvJoin` at the
  realization level (a comparison; the recovery theorems do not use it).
* `schedJoin_replay`: Dynamics01's replay (`opRealizes_lift`) read on a schedule: the replay has its own
  junction presents with the witnessed readouts.

Scope.  The schedule is supplied; no event time is discovered.  The time on an event piece is a stamp:
`OpRealizes` does not read it (Dynamics06 `opRealizes_stamp_iff`).  Time is stated only through `TFrame`.
`SchedJoin` itself has no time field and does not require the operation lists to be nonempty or the
times to increase; the pair-level frame (`ASIDyn.Dynamics10.Math.Assemble`) adds those hypotheses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.Schedule

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent

noncomputable section

/-! ## An ordered chain of typed operations through named presents

`EvPath` and the step relation are timeless.  "At one instant" is said of a chain only through the
schedule that places it (`TFrame`, `schedWord_chain`). -/

section Path

variable {V O : Type}

/-- The present after the last of a list of successive presents (the start itself for the empty list). -/
def lastP : V → List V → V
  | y, [] => y
  | _, n :: ns => lastP n ns

@[simp] theorem lastP_nil (y : V) : lastP y [] = y := rfl

@[simp] theorem lastP_cons (y n : V) (ns : List V) : lastP y (n :: ns) = lastP n ns := rfl

theorem lastP_append : ∀ (ns ns' : List V) (y : V), lastP y (ns ++ ns') = lastP (lastP y ns) ns'
  | [], _, _ => rfl
  | n :: ns, ns', _ => lastP_append ns ns' n

/-- **An ordered chain of typed operations, with every present named.**  `ns` lists the present after
each operation of `os`: the first operation steps from `y` to the first of `ns`, each later operation
from the previous present to the next.  The two lists have the same length.  The chain itself carries no
time: a schedule places it at its stage's time, and the time statement is `schedWord_chain`. -/
def EvPath (Ev : O → V → V → Prop) : V → List O → List V → Prop
  | _, [], [] => True
  | y, o :: os, n :: ns => Ev o y n ∧ EvPath Ev n os ns
  | _, [], _ :: _ => False
  | _, _ :: _, [] => False

variable {Ev : O → V → V → Prop}

/-- One operation: the step itself. -/
theorem evPath_one {o : O} {y z : V} : EvPath Ev y [o] [z] ↔ Ev o y z :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Two operations: both steps through the one named intermediate. -/
theorem evPath_two {o₁ o₂ : O} {y n z : V} :
    EvPath Ev y [o₁, o₂] [n, z] ↔ Ev o₁ y n ∧ Ev o₂ n z :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, trivial⟩⟩

/-- One named present per operation. -/
theorem evPath_length : ∀ {os : List O} {ns : List V} {y : V}, EvPath Ev y os ns →
    ns.length = os.length
  | [], [], _, _ => rfl
  | _ :: os, _ :: ns, _, h => congrArg Nat.succ (evPath_length (os := os) (ns := ns) h.2)
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

/-- Two chains through a shared present compose. -/
theorem evPath_append : ∀ {os os' : List O} {ns ns' : List V} {y : V},
    EvPath Ev y os ns → EvPath Ev (lastP y ns) os' ns' → EvPath Ev y (os ++ os') (ns ++ ns')
  | [], _, [], _, _, _, h' => h'
  | _ :: os, _, _ :: ns, _, _, h, h' => ⟨h.1, evPath_append (os := os) (ns := ns) h.2 h'⟩
  | [], _, _ :: _, _, _, h, _ => False.elim h
  | _ :: _, _, [], _, _, h, _ => False.elim h

/-- A chain splits at the named present after any initial part of its operations. -/
theorem evPath_split : ∀ {os os' : List O} {ns ns' : List V} {y : V}, ns.length = os.length →
    EvPath Ev y (os ++ os') (ns ++ ns') → EvPath Ev y os ns ∧ EvPath Ev (lastP y ns) os' ns'
  | [], _, [], _, _, _, h => ⟨trivial, h⟩
  | o :: os, os', n :: ns, ns', y, hl, h => by
      have h' : Ev o y n ∧ EvPath Ev n (os ++ os') (ns ++ ns') := h
      have ih := evPath_split (os := os) (ns := ns) (Nat.succ.inj hl) h'.2
      exact ⟨⟨h'.1, ih.1⟩, ih.2⟩
  | [], _, _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, _, hl, _ => by simp at hl

/-- **Splitting a chain between successive operations.**  The chain of `os ++ os'` through `ns ++ ns'`
is the chain of `os` through `ns` followed by the chain of `os'` from the named present `lastP y ns`. -/
theorem evPath_append_iff {os os' : List O} {ns ns' : List V} {y : V} (hl : ns.length = os.length) :
    EvPath Ev y (os ++ os') (ns ++ ns') ↔ EvPath Ev y os ns ∧ EvPath Ev (lastP y ns) os' ns' :=
  ⟨evPath_split hl, fun h => evPath_append h.1 h.2⟩

/-- The last present of a nonempty chain is the target of a step. -/
theorem evPath_last_step {os : List O} {ns : List V} {y : V} (h : EvPath Ev y os ns) (hne : os ≠ []) :
    ∃ o m, Ev o m (lastP y ns) := by
  induction os generalizing y ns with
  | nil => exact absurd rfl hne
  | cons o os ih =>
    cases ns with
    | nil => exact False.elim h
    | cons n ns =>
      obtain ⟨h₁, h₂⟩ := h
      by_cases hos : os = []
      · subst hos
        cases ns with
        | nil => exact ⟨o, y, h₁⟩
        | cons _ _ => exact False.elim h₂
      · have k := ih h₂ hos
        exact k

/-- The start of a nonempty chain is the source of a step. -/
theorem evPath_first_step {os : List O} {ns : List V} {y : V} (h : EvPath Ev y os ns) (hne : os ≠ []) :
    ∃ o n, Ev o y n := by
  cases os with
  | nil => exact absurd rfl hne
  | cons o os =>
    cases ns with
    | nil => exact False.elim h
    | cons n ns => exact ⟨o, n, h.1⟩

/-- Every present of a chain satisfies a property that the steps keep at both ends. -/
theorem evPath_all {Φ : V → Prop} (hΦ : ∀ o x y, Ev o x y → Φ x ∧ Φ y) :
    ∀ {os : List O} {ns : List V} {y : V}, EvPath Ev y os ns → ∀ n ∈ ns, Φ n
  | [], [], _, _, _, hn => by simp at hn
  | o :: os, m :: ns, y, h, n, hn => by
      rcases List.mem_cons.1 hn with rfl | hn'
      · exact (hΦ o y n h.1).2
      · exact evPath_all hΦ (os := os) (ns := ns) h.2 n hn'
  | [], _ :: _, _, h, _, _ => False.elim h
  | _ :: _, [], _, h, _, _ => False.elim h

/-- The present after the chain keeps a property of the start that the steps keep. -/
theorem evPath_lastP {Φ : V → Prop} (hΦ : ∀ o x y, Ev o x y → Φ x ∧ Φ y) :
    ∀ {os : List O} {ns : List V} {y : V}, EvPath Ev y os ns → Φ y → Φ (lastP y ns)
  | [], [], _, _, hy => hy
  | o :: os, n :: ns, y, h, _ => evPath_lastP hΦ (os := os) (ns := ns) h.2 (hΦ o y n h.1).2
  | [], _ :: _, _, h, _ => False.elim h
  | _ :: _, [], _, h, _ => False.elim h

end Path

/-! ## The event pieces of one stage -/

section Pieces

variable {K O : Type}

/-- The event pieces of one chain: one `OpPiece.evt` per operation, all stamped `b`; the first records
the readout `k` before it, each records the readout after it, taken in order from the list. -/
def evPieces (b : ℝ) : K → List O → List K → List (OpPiece ℝ K O)
  | _, [], _ => []
  | k, o :: os, l :: ls => OpPiece.evt b o k l :: evPieces b l os ls
  | _, _ :: _, [] => []

/-- The same events as records `(time, operation, readout before, readout after)`. -/
def evRecs (b : ℝ) : K → List O → List K → List (ℝ × O × K × K)
  | _, [], _ => []
  | k, o :: os, l :: ls => (b, o, k, l) :: evRecs b l os ls
  | _, _ :: _, [] => []

theorem evtsOf_evPieces_append (b : ℝ) : ∀ (os : List O) (ls : List K) (k : K)
    (ms : List (OpPiece ℝ K O)), evtsOf (evPieces b k os ls ++ ms) = evRecs b k os ls ++ evtsOf ms
  | [], _, _, _ => rfl
  | o :: os, l :: ls, k, ms => by
      show (b, o, k, l) :: evtsOf (evPieces b l os ls ++ ms) =
        (b, o, k, l) :: (evRecs b l os ls ++ evtsOf ms)
      rw [evtsOf_evPieces_append b os ls l ms]
  | _ :: _, [], _, _ => rfl

theorem opsOf_evPieces_append (b : ℝ) : ∀ (os : List O) (ls : List K) (k : K)
    (ms : List (OpPiece ℝ K O)), ls.length = os.length →
      opsOf (evPieces b k os ls ++ ms) = os.map (fun o => (b, o)) ++ opsOf ms
  | [], _, _, _, _ => rfl
  | o :: os, l :: ls, k, ms, hl => by
      show (b, o) :: opsOf (evPieces b l os ls ++ ms) = (b, o) :: (os.map (fun o => (b, o)) ++ opsOf ms)
      rw [opsOf_evPieces_append b os ls l ms (Nat.succ.inj hl)]
  | _ :: _, [], _, _, hl => by simp at hl

/-- The erased event pieces of one chain all stand at the one time `b`. -/
theorem chain_evPieces_append (b : ℝ) : ∀ (os : List O) (ls : List K) (k : K)
    (ms : List (OpPiece ℝ K O)) (c : ℝ), KChain b (ms.map OpPiece.forget) c →
      KChain b ((evPieces b k os ls ++ ms).map OpPiece.forget) c
  | [], _, _, _, _, h => h
  | o :: os, l :: ls, k, ms, c, h => by
      show KChain b (KPiece.evt b k l :: (evPieces b l os ls ++ ms).map OpPiece.forget) c
      exact ⟨rfl, chain_evPieces_append b os ls l ms c h⟩
  | _ :: _, [], _, _, _, h => h

/-- An event piece among the pieces of one chain is one of its operations, stamped `b`. -/
theorem evt_mem_evPieces {b t : ℝ} {o' : O} {k' l' : K} : ∀ {os : List O} {ls : List K} {k : K},
    OpPiece.evt t o' k' l' ∈ evPieces b k os ls → t = b ∧ o' ∈ os
  | [], _, _, h => by
      have h' : OpPiece.evt t o' k' l' ∈ ([] : List (OpPiece ℝ K O)) := h
      simp at h'
  | o :: os, l :: ls, k, h => by
      have h' : OpPiece.evt t o' k' l' ∈ OpPiece.evt b o k l :: evPieces b l os ls := h
      rcases List.mem_cons.1 h' with e | h''
      · cases e
        exact ⟨rfl, List.mem_cons.2 (Or.inl rfl)⟩
      · obtain ⟨ht, ho⟩ := evt_mem_evPieces (os := os) (ls := ls) h''
        exact ⟨ht, List.mem_cons.2 (Or.inr ho)⟩
  | _ :: _, [], _, h => by
      have h' : OpPiece.evt t o' k' l' ∈ ([] : List (OpPiece ℝ K O)) := h
      simp at h'

variable {V : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}

/-- A typed chain through named presents, then the rest from its last present: a labelled realization of
the chain's event pieces followed by the rest, the readouts being the retained values of the presents. -/
theorem opRealizes_evPieces_intro (b : ℝ) : ∀ {os : List O} {ns : List V} {y u : V}
    {ms : List (OpPiece ℝ K O)}, EvPath Ev y os ns → OpRealizes D Ev π ms (lastP y ns) u →
      OpRealizes D Ev π (evPieces b (π y) os (ns.map π) ++ ms) y u
  | [], [], _, _, _, _, hms => hms
  | o :: os, n :: ns, y, u, ms, h, hms => by
      show OpRealizes D Ev π (OpPiece.evt b o (π y) (π n) :: (evPieces b (π n) os (ns.map π) ++ ms)) y u
      exact ⟨n, h.1, rfl, rfl, opRealizes_evPieces_intro b (os := os) (ns := ns) h.2 hms⟩
  | [], _ :: _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, h, _ => False.elim h

/-- A labelled realization of the event pieces of one chain followed by `ms` passes through one named
present per operation, with the recorded readouts, and continues with `ms` from the last of them. -/
theorem opRealizes_evPieces_elim (b : ℝ) : ∀ {os : List O} {ls : List K} {k : K} {y u : V}
    {ms : List (OpPiece ℝ K O)}, ls.length = os.length →
      OpRealizes D Ev π (evPieces b k os ls ++ ms) y u →
        ∃ ns : List V, EvPath Ev y os ns ∧ ns.map π = ls ∧ (os ≠ [] → π y = k) ∧
          OpRealizes D Ev π ms (lastP y ns) u
  | [], [], _, _, _, _, _, h => ⟨[], trivial, rfl, fun hne => absurd rfl hne, h⟩
  | o :: os, l :: ls, k, y, u, ms, hl, h => by
      have h' : OpRealizes D Ev π (OpPiece.evt b o k l :: (evPieces b l os ls ++ ms)) y u := h
      obtain ⟨n, hE, hk, hn, hR⟩ := h'
      obtain ⟨ns, hp, hm, -, hR'⟩ :=
        opRealizes_evPieces_elim b (os := os) (ls := ls) (Nat.succ.inj hl) hR
      refine ⟨n :: ns, ⟨hE, hp⟩, ?_, fun _ => hk, hR'⟩
      show π n :: ns.map π = l :: ls
      rw [hn, hm]
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl

end Pieces

/-! ## Schedules -/

section Sched

variable {V K O : Type}

/-- **One scheduled stage**: the event time, the ordered typed operations at that time, and the
event-free word of the block that follows, read from that time. -/
structure GStage (K O : Type) where
  time : ℝ
  ops : List O
  word : SegWord K

/-- **The named presents of one stage**: the present after each operation (the last is the actual start
of the stage's block) and the actual end of the stage's block. -/
structure StageWit (V : Type) where
  after : List V
  stop : V

/-- The end present of the whole history: the `stop` of the last stage (`y` itself for no stage). -/
def finalP : V → List (StageWit V) → V
  | y, [] => y
  | _, wt :: wts => finalP wt.stop wts

/-- The end time of the whole schedule. -/
def schedEnd : ℝ → SegWord K → List (GStage K O) → ℝ
  | a, w, [] => endT a w
  | _, _, st :: sts => schedEnd st.time st.word sts

/-- **The time hypotheses**: each block ends at the time of the stage that follows it. -/
def TFrame : ℝ → SegWord K → List (GStage K O) → Prop
  | _, _, [] => True
  | a, w, st :: sts => endT a w = st.time ∧ TFrame st.time st.word sts

/-- **A scheduled history with every junction named.**  The first block `w` is realized from `x` to `y`.
For each stage in order: its operations step, in order, from the end of the previous block through the
stage's `after` presents; the stage's block is realized from the last of those to the stage's `stop`.
The step relation is applied to exactly these presents. -/
def SchedJoin (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) :
    ℝ → SegWord K → List (GStage K O) → V → V → List (StageWit V) → Prop
  | a, w, [], x, y, [] => Realizes D π (pieces a w) x y
  | a, w, st :: sts, x, y, wt :: wts =>
      Realizes D π (pieces a w) x y ∧ EvPath Ev y st.ops wt.after ∧
        SchedJoin D Ev π st.time st.word sts (lastP y wt.after) wt.stop wts
  | _, _, [], _, _, _ :: _ => False
  | _, _, _ :: _, _, _, [] => False

/-- The retained readouts of the named junctions of a history: for each stage, the value before its
first operation and the value after each operation. -/
def keysOf (π : V → K) : V → List (StageWit V) → List (K × List K)
  | _, [] => []
  | y, wt :: wts => (π y, wt.after.map π) :: keysOf π wt.stop wts

/-- **The labelled word of a schedule**: the cells of the first block; then for each stage the event
pieces of its operations, stamped with the stage's time and carrying the supplied readouts, followed by
the cells of the stage's block.  The readout lists are meant to fit the schedule (`KShape`: one entry per
stage, one readout per operation).  On lists that do not fit, the definition TRUNCATES: a stage without
an entry is dropped with everything after it, and an operation without a readout is dropped with the
later operations of its stage.  The lengths of `keysOf` of an actual history always fit, so the word
is never truncated on it; when every stage has an operation it satisfies `KShape` (`keysOf_shape`). -/
def schedWord : ℝ → SegWord K → List (GStage K O) → List (K × List K) → List (OpPiece ℝ K O)
  | a, w, [], _ => segOps a w
  | a, w, st :: sts, kl :: kls =>
      segOps a w ++ (evPieces st.time kl.1 st.ops kl.2 ++ schedWord st.time st.word sts kls)
  | a, w, _ :: _, [] => segOps a w

/-- The supplied readouts fit the schedule: one entry per stage, one readout per operation, and every
stage has an operation. -/
def KShape : List (GStage K O) → List (K × List K) → Prop
  | [], [] => True
  | st :: sts, kl :: kls => kl.2.length = st.ops.length ∧ st.ops ≠ [] ∧ KShape sts kls
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- The events of a schedule as records, in order. -/
def schedEvts : List (GStage K O) → List (K × List K) → List (ℝ × O × K × K)
  | [], _ => []
  | st :: sts, kl :: kls => evRecs st.time kl.1 st.ops kl.2 ++ schedEvts sts kls
  | _ :: _, [] => []

/-- The operations of a schedule with their scheduled times, in order. -/
def schedOps : List (GStage K O) → List (ℝ × O)
  | [] => []
  | st :: sts => st.ops.map (fun o => (st.time, o)) ++ schedOps sts

theorem kshape_length : ∀ {sts : List (GStage K O)} {kls : List (K × List K)}, KShape sts kls →
    kls.length = sts.length
  | [], [], _ => rfl
  | _ :: sts, _ :: kls, h => congrArg Nat.succ (kshape_length (sts := sts) (kls := kls) h.2.2)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

/-! ### The word: events, operations, time chain -/

/-- **The events of the word are the event records of the schedule**, in order, with their stamps,
operations and readouts.  For readout lists that fit the schedule (`KShape`) these are exactly the
scheduled operations (`opsOf_schedWord`); on lists that do not fit, `schedWord` and `schedEvts` truncate
alike, so the equation still holds and says less.  (Syntax of the word; the time statement is
`schedWord_chain`.) -/
theorem evtsOf_schedWord : ∀ (sts : List (GStage K O)) (kls : List (K × List K)) (a : ℝ)
    (w : SegWord K), evtsOf (schedWord a w sts kls) = schedEvts sts kls
  | [], _, a, w => evtsOf_segOps w a
  | st :: sts, kl :: kls, a, w => by
      show evtsOf (segOps a w ++ (evPieces st.time kl.1 st.ops kl.2 ++
        schedWord st.time st.word sts kls)) = evRecs st.time kl.1 st.ops kl.2 ++ schedEvts sts kls
      rw [evtsOf_segOps_append, evtsOf_evPieces_append, evtsOf_schedWord sts kls]
  | _ :: _, [], a, w => evtsOf_segOps w a

theorem opsOf_segOps (w : SegWord K) (a : ℝ) : opsOf (segOps (O := O) a w) = [] := by
  have h := opsOf_segOps_append (O := O) w a []
  rw [List.append_nil] at h
  exact h

/-- **The same typed operations, in the scheduled order, each STAMPED with its stage's time**
(Dynamics01 `opsOf`), for readout lists that fit the schedule.  This is syntax of the word: no time
hypothesis is involved; the time statement is `schedWord_chain`. -/
theorem opsOf_schedWord : ∀ {sts : List (GStage K O)} {kls : List (K × List K)} (a : ℝ)
    (w : SegWord K), KShape sts kls → opsOf (schedWord a w sts kls) = schedOps sts
  | [], [], a, w, _ => opsOf_segOps w a
  | st :: sts, kl :: kls, a, w, h => by
      show opsOf (segOps a w ++ (evPieces st.time kl.1 st.ops kl.2 ++
        schedWord st.time st.word sts kls)) = st.ops.map (fun o => (st.time, o)) ++ schedOps sts
      rw [opsOf_segOps_append, opsOf_evPieces_append _ _ _ _ _ h.1,
        opsOf_schedWord (sts := sts) (kls := kls) st.time st.word h.2.2]
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h

/-- **The time chain after erasure.**  Under the time hypotheses the erased pieces of the schedule word
follow one another from `a` to the end of the schedule; the event pieces of each stage stand at that
stage's time, which is the end of the block before it and the start of the block after it.  The guard is
one readout entry per stage; if an entry has too few readouts the word has fewer event pieces
(`schedWord` truncates) and the chain of that shorter word is what is stated.  `KShape` excludes this. -/
theorem schedWord_chain : ∀ {sts : List (GStage K O)} {kls : List (K × List K)} {a : ℝ}
    {w : SegWord K}, TFrame a w sts → kls.length = sts.length →
      KChain a ((schedWord a w sts kls).map OpPiece.forget) (schedEnd a w sts)
  | [], _, a, w, _, _ => by
      show KChain a ((segOps (O := O) a w).map OpPiece.forget) (endT a w)
      rw [segOps_forget]
      exact pieces_kchain w a
  | st :: sts, kl :: kls, a, w, hT, hl => by
      show KChain a ((segOps a w ++ (evPieces st.time kl.1 st.ops kl.2 ++
        schedWord st.time st.word sts kls)).map OpPiece.forget) (schedEnd st.time st.word sts)
      refine chain_segOps_append w a _ _ ?_
      rw [hT.1]
      exact chain_evPieces_append st.time st.ops kl.2 kl.1 _ _
        (schedWord_chain (sts := sts) (kls := kls) hT.2 (Nat.succ.inj hl))
  | _ :: _, [], _, _, _, hl => by simp at hl

/-- An event piece of the schedule word carries an operation of one of the stages. -/
theorem evt_mem_schedWord {t : ℝ} {o' : O} {k' l' : K} : ∀ {sts : List (GStage K O)}
    {kls : List (K × List K)} {a : ℝ} {w : SegWord K},
    OpPiece.evt t o' k' l' ∈ schedWord a w sts kls → ∃ st ∈ sts, t = st.time ∧ o' ∈ st.ops
  | [], _, a, w, h => absurd h (evt_not_mem_segOps w a)
  | st :: sts, kl :: kls, a, w, h => by
      have h' : OpPiece.evt t o' k' l' ∈ segOps a w ++ (evPieces st.time kl.1 st.ops kl.2 ++
        schedWord st.time st.word sts kls) := h
      rcases List.mem_append.1 h' with h₁ | h₂
      · exact absurd h₁ (evt_not_mem_segOps w a)
      · rcases List.mem_append.1 h₂ with h₃ | h₄
        · obtain ⟨ht, ho⟩ := evt_mem_evPieces h₃
          exact ⟨st, List.mem_cons.2 (Or.inl rfl), ht, ho⟩
        · obtain ⟨st', hst', ht, ho⟩ := evt_mem_schedWord (sts := sts) (kls := kls) h₄
          exact ⟨st', List.mem_cons.2 (Or.inr hst'), ht, ho⟩
  | _ :: _, [], a, w, h => absurd h (evt_not_mem_segOps w a)

end Sched

/-! ## Realizations -/

section Real

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}

/-- One named stage per scheduled stage. -/
theorem schedJoin_length : ∀ {sts : List (GStage K O)} {wts : List (StageWit V)} {a : ℝ}
    {w : SegWord K} {x y : V}, SchedJoin D Ev π a w sts x y wts → wts.length = sts.length
  | [], [], _, _, _, _, _ => rfl
  | _ :: sts, _ :: wts, _, _, _, _, h =>
      congrArg Nat.succ (schedJoin_length (sts := sts) (wts := wts) h.2.2)
  | [], _ :: _, _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, _, h => False.elim h

theorem keysOf_length (π : V → K) : ∀ (wts : List (StageWit V)) (y : V),
    (keysOf π y wts).length = wts.length
  | [], _ => rfl
  | wt :: wts, _ => congrArg Nat.succ (keysOf_length π wts wt.stop)

/-- The first block of a scheduled history, between its two named presents. -/
theorem SchedJoin.first : ∀ {sts : List (GStage K O)} {wts : List (StageWit V)} {a : ℝ}
    {w : SegWord K} {x y : V}, SchedJoin D Ev π a w sts x y wts → Realizes D π (pieces a w) x y
  | [], [], _, _, _, _, h => h
  | _ :: _, _ :: _, _, _, _, _, h => h.1
  | [], _ :: _, _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, _, h => False.elim h

/-- **The labelled realization at the actual presents.**  A scheduled history is a labelled realization
of the schedule word whose recorded readouts are the retained values of its own named junctions. -/
theorem SchedJoin.realizes : ∀ {sts : List (GStage K O)} {wts : List (StageWit V)} {a : ℝ}
    {w : SegWord K} {x y : V}, SchedJoin D Ev π a w sts x y wts →
      OpRealizes D Ev π (schedWord a w sts (keysOf π y wts)) x (finalP y wts)
  | [], [], a, w, x, y, h => (opRealizes_segOps w a x y).2 h
  | st :: sts, wt :: wts, a, w, x, y, h => by
      show OpRealizes D Ev π (segOps a w ++ (evPieces st.time (π y) st.ops (wt.after.map π) ++
        schedWord st.time st.word sts (keysOf π wt.stop wts))) x (finalP wt.stop wts)
      exact opRealizes_prefix_intro w a _ x y _ h.1
        (opRealizes_evPieces_intro st.time h.2.1 (SchedJoin.realizes (sts := sts) (wts := wts) h.2.2))
  | [], _ :: _, _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, _, h => False.elim h

/-- A labelled realization of the schedule word has the unpacked content, at junction presents with the
recorded readouts.  The junction presents are existential here: the word records only their retained
values. -/
theorem schedJoin_of_realizes (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ {sts : List (GStage K O)} {kls : List (K × List K)} {a : ℝ} {w : SegWord K} {x u : V},
      KShape sts kls → OpRealizes D Ev π (schedWord a w sts kls) x u →
        ∃ (y : V) (wts : List (StageWit V)), SchedJoin D Ev π a w sts x y wts ∧
          keysOf π y wts = kls ∧ finalP y wts = u
  | [], [], a, w, x, u, _, h => ⟨u, [], (opRealizes_segOps w a x u).1 h, rfl, rfl⟩
  | st :: sts, kl :: kls, a, w, x, u, hs, h => by
      obtain ⟨hlen, hne, hs'⟩ := hs
      have h' : OpRealizes D Ev π (segOps a w ++ (evPieces st.time kl.1 st.ops kl.2 ++
        schedWord st.time st.word sts kls)) x u := h
      obtain ⟨y, hy, hms⟩ := opRealizes_prefix_elim hEv w a _ x u h'
      obtain ⟨ns, hp, hm, hk, hR⟩ := opRealizes_evPieces_elim st.time hlen hms
      obtain ⟨y', wts, hJ, hkeys, hfin⟩ := schedJoin_of_realizes hEv (sts := sts) (kls := kls) hs' hR
      refine ⟨y, ⟨ns, y'⟩ :: wts, ⟨hy, hp, hJ⟩, ?_, hfin⟩
      show (π y, ns.map π) :: keysOf π y' wts = kl :: kls
      rw [hk hne, hm, hkeys]
  | [], _ :: _, _, _, _, _, hs, _ => False.elim hs
  | _ :: _, [], _, _, _, _, hs, _ => False.elim hs

/-- **A labelled realization of the schedule word is a scheduled history through SOME junction presents
with the recorded readouts** (existential corollary of the witness-indexed `SchedJoin`). -/
theorem realizes_schedWord_iff (hEv : ∀ o x y, Ev o x y → D.E x y) {sts : List (GStage K O)}
    {kls : List (K × List K)} (hs : KShape sts kls) {a : ℝ} {w : SegWord K} {x u : V} :
    OpRealizes D Ev π (schedWord a w sts kls) x u ↔
      ∃ (y : V) (wts : List (StageWit V)), SchedJoin D Ev π a w sts x y wts ∧
        keysOf π y wts = kls ∧ finalP y wts = u := by
  constructor
  · exact schedJoin_of_realizes hEv hs
  · rintro ⟨y, wts, h, rfl, rfl⟩
    exact h.realizes

/-- The readouts of an actual history fit its schedule, when every stage has an operation. -/
theorem keysOf_shape : ∀ {sts : List (GStage K O)} {wts : List (StageWit V)} {a : ℝ} {w : SegWord K}
    {x y : V}, SchedJoin D Ev π a w sts x y wts → (∀ st ∈ sts, st.ops ≠ []) →
      KShape sts (keysOf π y wts)
  | [], [], _, _, _, _, _, _ => trivial
  | st :: sts, wt :: wts, _, _, _, _, h, hne => by
      refine ⟨?_, hne st (List.mem_cons.2 (Or.inl rfl)),
        keysOf_shape (sts := sts) (wts := wts) h.2.2
          (fun s hs => hne s (List.mem_cons.2 (Or.inr hs)))⟩
      show (wt.after.map π).length = st.ops.length
      rw [List.length_map]
      exact evPath_length h.2.1
  | [], _ :: _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, h, _ => False.elim h

/-- **The timed run.**  Under the time hypotheses a scheduled history is a run of `D` over the whole
span, from its start to its final present (Dynamics01 `opRealizes_run`). -/
theorem SchedJoin.run (hEv : ∀ o x y, Ev o x y → D.E x y) {sts : List (GStage K O)}
    {wts : List (StageWit V)} {a : ℝ} {w : SegWord K} {x y : V} (hT : TFrame a w sts)
    (h : SchedJoin D Ev π a w sts x y wts) : Run D a (schedEnd a w sts) x (finalP y wts) :=
  opRealizes_run hEv _ a (schedEnd a w sts) x (finalP y wts)
    (schedWord_chain hT ((keysOf_length π wts y).trans (schedJoin_length h))) h.realizes

/-- The two named presents of the first block of a scheduled history are formed. -/
theorem SchedJoin.formed {sts : List (GStage K O)} {wts : List (StageWit V)} {a : ℝ}
    {w : SegWord K} {x y : V} (h : SchedJoin D Ev π a w sts x y wts) : D.Φ x ∧ D.Φ y :=
  ⟨Realizes.valid_start h.first, Realizes.valid_end h.first⟩

/-! ### Recutting keeps every named junction -/

/-- Stage-by-stage subdivision: the same times and operations; each block of the first schedule is a
subdivision of the corresponding block of the second. -/
def SRefines : List (GStage K O) → List (GStage K O) → Prop
  | [], [] => True
  | st' :: sts', st :: sts =>
      st'.time = st.time ∧ st'.ops = st.ops ∧ Refines st.time st'.word st.word ∧ SRefines sts' sts
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem srefines_refl : ∀ (sts : List (GStage K O)), SRefines sts sts
  | [] => trivial
  | st :: sts => ⟨rfl, rfl, refines_refl st.word st.time, srefines_refl sts⟩

/-- **Recutting any block keeps every named junction.**  For blockwise subdivisions, the SAME presents
— the end of each block and the present after each operation of each stage — join the refined blocks
exactly when they join the original ones.  Every typed step is literally the same component on both
sides, so no intermediate is re-chosen. -/
theorem schedJoin_recut : ∀ {sts' sts : List (GStage K O)} {wts : List (StageWit V)} {a : ℝ}
    {w' w : SegWord K} {x y : V}, Refines a w' w → SRefines sts' sts →
      (SchedJoin D Ev π a w' sts' x y wts ↔ SchedJoin D Ev π a w sts x y wts)
  | [], [], [], _, _, _, _, _, hr, _ => realizes_refines_iff hr
  | [], [], _ :: _, _, _, _, _, _, _, _ => Iff.rfl
  | st' :: sts', st :: sts, wt :: wts, a, w', w, x, y, hr, hs => by
      obtain ⟨t', os', v'⟩ := st'
      obtain ⟨t, os, v⟩ := st
      obtain ⟨ht, ho, hv, hs'⟩ := hs
      have ht' : t' = t := ht
      have ho' : os' = os := ho
      subst ht' ho'
      have ih := schedJoin_recut (wts := wts) (x := lastP y wt.after) (y := wt.stop) hv hs'
      exact ⟨fun h => ⟨(realizes_refines_iff hr).1 h.1, h.2.1, ih.1 h.2.2⟩,
        fun h => ⟨(realizes_refines_iff hr).2 h.1, h.2.1, ih.2 h.2.2⟩⟩
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _ => Iff.rfl
  | [], _ :: _, _, _, _, _, _, _, _, hs => False.elim hs
  | _ :: _, [], _, _, _, _, _, _, _, hs => False.elim hs

/-- Recut schedules have the same recorded events. -/
theorem schedEvts_recut : ∀ {sts' sts : List (GStage K O)} (kls : List (K × List K)),
    SRefines sts' sts → schedEvts sts' kls = schedEvts sts kls
  | [], [], _, _ => rfl
  | st' :: sts', st :: sts, kl :: kls, hs => by
      show evRecs st'.time kl.1 st'.ops kl.2 ++ schedEvts sts' kls =
        evRecs st.time kl.1 st.ops kl.2 ++ schedEvts sts kls
      rw [hs.1, hs.2.1, schedEvts_recut (sts' := sts') (sts := sts) kls hs.2.2.2]
  | _ :: _, _ :: _, [], _ => rfl
  | [], _ :: _, _, hs => False.elim hs
  | _ :: _, [], _, hs => False.elim hs

/-- Recut schedules have the same operations at the same times. -/
theorem schedOps_recut : ∀ {sts' sts : List (GStage K O)}, SRefines sts' sts →
    schedOps sts' = schedOps sts
  | [], [], _ => rfl
  | st' :: sts', st :: sts, hs => by
      show st'.ops.map (fun o => (st'.time, o)) ++ schedOps sts' =
        st.ops.map (fun o => (st.time, o)) ++ schedOps sts
      rw [hs.1, hs.2.1, schedOps_recut (sts' := sts') (sts := sts) hs.2.2.2]
  | [], _ :: _, hs => False.elim hs
  | _ :: _, [], hs => False.elim hs

/-- Recut schedules end at the same time. -/
theorem schedEnd_recut : ∀ {sts' sts : List (GStage K O)} {a : ℝ} {w' w : SegWord K},
    Refines a w' w → SRefines sts' sts → schedEnd a w' sts' = schedEnd a w sts
  | [], [], _, _, _, hr, _ => refines_endT hr
  | st' :: sts', st :: sts, _, _, _, _, hs => by
      show schedEnd st'.time st'.word sts' = schedEnd st.time st.word sts
      rw [hs.1]
      exact schedEnd_recut (sts' := sts') (sts := sts) hs.2.2.1 hs.2.2.2
  | [], _ :: _, _, _, _, _, hs => False.elim hs
  | _ :: _, [], _, _, _, _, hs => False.elim hs

/-- The time hypotheses pass to and from a recut schedule. -/
theorem tframe_recut : ∀ {sts' sts : List (GStage K O)} {a : ℝ} {w' w : SegWord K},
    Refines a w' w → SRefines sts' sts → (TFrame a w' sts' ↔ TFrame a w sts)
  | [], [], _, _, _, _, _ => Iff.rfl
  | st' :: sts', st :: sts, a, w', w, hr, hs => by
      have ih := tframe_recut (sts' := sts') (sts := sts) (a := st.time) hs.2.2.1 hs.2.2.2
      have e : endT a w' = endT a w := refines_endT hr
      constructor
      · intro h
        have h' : endT a w' = st'.time ∧ TFrame st'.time st'.word sts' := h
        refine ⟨by rw [← e, h'.1, hs.1], ih.1 ?_⟩
        rw [← hs.1]
        exact h'.2
      · intro h
        have h' : endT a w = st.time ∧ TFrame st.time st.word sts := h
        refine ⟨by rw [e, h'.1, hs.1], ?_⟩
        show TFrame st'.time st'.word sts'
        rw [hs.1]
        exact ih.2 h'.2
  | [], _ :: _, _, _, _, _, hs => False.elim hs
  | _ :: _, [], _, _, _, _, hs => False.elim hs

/-! ### Cells of a schedule -/

/-- `SCell a w sts lo hi s e r`: `[s, e]` with profile `r` is a cell of one of the blocks of the
schedule, and that block is read from `lo` and ends at `hi`. -/
def SCell : ℝ → SegWord K → List (GStage K O) → ℝ → ℝ → ℝ → ℝ → (ℝ → K) → Prop
  | a, w, [], lo, hi, s, e, r => lo = a ∧ hi = endT a w ∧ Cell a w s e r
  | a, w, st :: sts, lo, hi, s, e, r =>
      (lo = a ∧ hi = endT a w ∧ Cell a w s e r) ∨ SCell st.time st.word sts lo hi s e r

/-- Every block of the schedule has strictly increasing cuts. -/
def AscAll : ℝ → SegWord K → List (GStage K O) → Prop
  | a, w, [] => Asc a w
  | a, w, st :: sts => Asc a w ∧ AscAll st.time st.word sts

/-- A cell of a schedule with increasing cuts has positive length and lies inside its own block. -/
theorem scell_span : ∀ {sts : List (GStage K O)} {a : ℝ} {w : SegWord K} {lo hi s e : ℝ}
    {r : ℝ → K}, AscAll a w sts → SCell a w sts lo hi s e r → lo ≤ s ∧ s < e ∧ e ≤ hi
  | [], _, _, _, _, _, _, _, hA, hc => by
      obtain ⟨rfl, rfl, hc'⟩ := hc
      exact cell_span hA hc'
  | st :: sts, a, w, lo, hi, s, e, r, hA, hc => by
      rcases hc with ⟨rfl, rfl, hc'⟩ | hc'
      · exact cell_span hA.1 hc'
      · exact scell_span (sts := sts) hA.2 hc'

/-- **Profiles of a recut schedule are related by on-cell agreement.**  Every cell of a recut block lies
in a cell of an original block WITH THE SAME SPAN `[lo, hi]`, and carries that cell's profile on the
closed refined cell.  The block is identified by its span only.  (Under increasing cuts and the time
hypotheses a block that has a cell has `lo < hi` and the span then identifies it; that is not stated as
a theorem here in general — it is carried out for two blocks in `two_event_recut_keeps`.) -/
theorem srefines_scell_within : ∀ {sts' sts : List (GStage K O)} {a : ℝ} {w' w : SegWord K}
    {lo hi s e : ℝ} {r : ℝ → K}, Refines a w' w → SRefines sts' sts → SCell a w' sts' lo hi s e r →
      ∃ s₀ e₀ q₀, SCell a w sts lo hi s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀
  | [], [], _, _, _, _, _, _, _, _, hr, _, hc => by
      obtain ⟨hlo, hhi, hc'⟩ := hc
      obtain ⟨s₀, e₀, q₀, hc₀, h1, h2, h3⟩ := refines_cell_within hr hc'
      exact ⟨s₀, e₀, q₀, ⟨hlo, hhi.trans (refines_endT hr), hc₀⟩, h1, h2, h3⟩
  | st' :: sts', st :: sts, a, w', w, lo, hi, s, e, r, hr, hs, hc => by
      have hc' : (lo = a ∧ hi = endT a w' ∧ Cell a w' s e r) ∨
          SCell st'.time st'.word sts' lo hi s e r := hc
      rcases hc' with ⟨hlo, hhi, hc''⟩ | hc''
      · obtain ⟨s₀, e₀, q₀, hc₀, h1, h2, h3⟩ := refines_cell_within hr hc''
        exact ⟨s₀, e₀, q₀, Or.inl ⟨hlo, hhi.trans (refines_endT hr), hc₀⟩, h1, h2, h3⟩
      · rw [hs.1] at hc''
        obtain ⟨s₀, e₀, q₀, hc₀, h1, h2, h3⟩ :=
          srefines_scell_within (sts' := sts') (sts := sts) hs.2.2.1 hs.2.2.2 hc''
        exact ⟨s₀, e₀, q₀, Or.inr hc₀, h1, h2, h3⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hs, _ => False.elim hs
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hs, _ => False.elim hs

/-- Under the time hypotheses and increasing cuts, the schedule runs forward: its start is no later than
its end. -/
theorem schedule_le_end : ∀ {sts : List (GStage K O)} {a : ℝ} {w : SegWord K}, AscAll a w sts →
    TFrame a w sts → a ≤ schedEnd a w sts
  | [], _, _, hA, _ => asc_le_endT hA
  | st :: sts, a, w, hA, hT => by
      have h1 : a ≤ endT a w := asc_le_endT hA.1
      rw [hT.1] at h1
      exact le_trans h1 (schedule_le_end (sts := sts) hA.2 hT.2)

/-- **Every scheduled time lies in the overall closed interval.** -/
theorem sched_time_mem : ∀ {sts : List (GStage K O)} {a : ℝ} {w : SegWord K}, AscAll a w sts →
    TFrame a w sts → ∀ st ∈ sts, a ≤ st.time ∧ st.time ≤ schedEnd a w sts
  | [], _, _, _, _, _, hst => by simp at hst
  | st₀ :: sts, a, w, hA, hT, st, hst => by
      have h1 : a ≤ st₀.time := by
        have h := asc_le_endT (w := w) hA.1
        rw [hT.1] at h
        exact h
      rcases List.mem_cons.1 hst with rfl | hst'
      · exact ⟨h1, schedule_le_end (sts := sts) hA.2 hT.2⟩
      · obtain ⟨h2, h3⟩ := sched_time_mem (sts := sts) hA.2 hT.2 st hst'
        exact ⟨le_trans h1 h2, h3⟩

/-- A cell of a schedule starts no earlier than the schedule. -/
theorem scell_ge_start : ∀ {sts : List (GStage K O)} {a : ℝ} {w : SegWord K} {lo hi s e : ℝ}
    {r : ℝ → K}, AscAll a w sts → TFrame a w sts → SCell a w sts lo hi s e r → a ≤ s
  | [], _, _, _, _, _, _, _, hA, _, hc => (cell_span hA hc.2.2).1
  | st :: sts, a, w, lo, hi, s, e, r, hA, hT, hc => by
      rcases hc with ⟨-, -, hc'⟩ | hc'
      · exact (cell_span hA.1 hc').1
      · have h1 : a ≤ st.time := by
          have h := asc_le_endT (w := w) hA.1
          rw [hT.1] at h
          exact h
        exact le_trans h1 (scell_ge_start (sts := sts) hA.2 hT.2 hc')

/-- **No cell straddles a scheduled time.**  Under the time hypotheses and increasing cuts, each cell of
the schedule ends by, or starts at or after, every scheduled event time. -/
theorem scell_separated : ∀ {sts : List (GStage K O)} {a : ℝ} {w : SegWord K} {lo hi s e : ℝ}
    {r : ℝ → K}, AscAll a w sts → TFrame a w sts → SCell a w sts lo hi s e r →
      ∀ st ∈ sts, e ≤ st.time ∨ st.time ≤ s
  | [], _, _, _, _, _, _, _, _, _, _, _, hst => by simp at hst
  | st₀ :: sts, a, w, lo, hi, s, e, r, hA, hT, hc, st, hst => by
      rcases hc with ⟨-, -, hc'⟩ | hc'
      · have he : e ≤ st₀.time := by
          have h := (cell_span hA.1 hc').2.2
          rw [hT.1] at h
          exact h
        rcases List.mem_cons.1 hst with rfl | hst'
        · exact Or.inl he
        · exact Or.inl (le_trans he (sched_time_mem (sts := sts) hA.2 hT.2 st hst').1)
      · rcases List.mem_cons.1 hst with rfl | hst'
        · exact Or.inr (scell_ge_start (sts := sts) hA.2 hT.2 hc')
        · exact scell_separated (sts := sts) hA.2 hT.2 hc' st hst'

/-! ### Splitting at a named junction -/

theorem finalP_append : ∀ (wts₁ : List (StageWit V)) (wt : StageWit V) (wts₂ : List (StageWit V))
    (y : V), finalP y (wts₁ ++ wt :: wts₂) = finalP wt.stop wts₂
  | [], _, _, _ => rfl
  | t :: wts₁, wt, wts₂, _ => finalP_append wts₁ wt wts₂ t.stop

/-- **The law of splitting at a named stage junction.**  A scheduled history over `sts₁ ++ st :: sts₂`
is exactly: a scheduled history over `sts₁`; the typed chain of `st` from ITS final present through the
named `after` presents; and a scheduled history over `sts₂` from the last of those.  Both sides are
propositions indexed by the same presents, and the split point is universally quantified: by the
representation, composing and splitting are the two directions of one equivalence and the composite does
not depend on where the schedule is split.  No further theorem is behind that sentence. -/
theorem schedJoin_append_iff : ∀ {sts₁ : List (GStage K O)} {wts₁ : List (StageWit V)}
    {st : GStage K O} {sts₂ : List (GStage K O)} {wt : StageWit V} {wts₂ : List (StageWit V)}
    {a : ℝ} {w : SegWord K} {x y : V}, wts₁.length = sts₁.length →
      (SchedJoin D Ev π a w (sts₁ ++ st :: sts₂) x y (wts₁ ++ wt :: wts₂) ↔
        SchedJoin D Ev π a w sts₁ x y wts₁ ∧ EvPath Ev (finalP y wts₁) st.ops wt.after ∧
          SchedJoin D Ev π st.time st.word sts₂ (lastP (finalP y wts₁) wt.after) wt.stop wts₂)
  | [], [], _, _, _, _, _, _, _, _, _ => Iff.rfl
  | s :: sts₁, t :: wts₁, st, sts₂, wt, wts₂, a, w, x, y, hl => by
      have ih := schedJoin_append_iff (sts₁ := sts₁) (wts₁ := wts₁)
        (st := st) (sts₂ := sts₂) (wt := wt) (wts₂ := wts₂) (a := s.time) (w := s.word)
        (x := lastP y t.after) (y := t.stop) (Nat.succ.inj hl)
      constructor
      · intro h
        have h' : Realizes D π (pieces a w) x y ∧ EvPath Ev y s.ops t.after ∧
            SchedJoin D Ev π s.time s.word (sts₁ ++ st :: sts₂) (lastP y t.after) t.stop
              (wts₁ ++ wt :: wts₂) := h
        obtain ⟨k₁, k₂, k₃⟩ := ih.1 h'.2.2
        exact ⟨⟨h'.1, h'.2.1, k₁⟩, k₂, k₃⟩
      · rintro ⟨⟨h₁, h₂, k₁⟩, k₂, k₃⟩
        exact ⟨h₁, h₂, ih.2 ⟨k₁, k₂, k₃⟩⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, hl => by simp at hl

/-- The schedule word splits at the same junction. -/
theorem schedWord_append : ∀ {sts₁ : List (GStage K O)} {kls₁ : List (K × List K)}
    (st : GStage K O) (sts₂ : List (GStage K O)) (kl : K × List K) (kls₂ : List (K × List K))
    (a : ℝ) (w : SegWord K), kls₁.length = sts₁.length →
      schedWord a w (sts₁ ++ st :: sts₂) (kls₁ ++ kl :: kls₂) =
        schedWord a w sts₁ kls₁ ++
          (evPieces st.time kl.1 st.ops kl.2 ++ schedWord st.time st.word sts₂ kls₂)
  | [], [], _, _, _, _, _, _, _ => rfl
  | s :: sts₁, k :: kls₁, st, sts₂, kl, kls₂, a, w, hl => by
      show segOps a w ++ (evPieces s.time k.1 s.ops k.2 ++
          schedWord s.time s.word (sts₁ ++ st :: sts₂) (kls₁ ++ kl :: kls₂)) =
        (segOps a w ++ (evPieces s.time k.1 s.ops k.2 ++ schedWord s.time s.word sts₁ kls₁)) ++
          (evPieces st.time kl.1 st.ops kl.2 ++ schedWord st.time st.word sts₂ kls₂)
      rw [schedWord_append (sts₁ := sts₁) (kls₁ := kls₁) st sts₂ kl kls₂ s.time s.word
        (Nat.succ.inj hl), List.append_assoc, List.append_assoc]
  | [], _ :: _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl => by simp at hl

/-- **Splitting between successive operations at one instant.**  One stage with the operations
`os ++ os'` through the presents `ns ++ ns'` is the same history as two stages at the same time: `os`
through `ns`, an EMPTY block at the named present `lastP y ns`, then `os'` through `ns'`.  The present
between the two operation lists is the same on both sides. -/
theorem schedJoin_split_ops (hEv : ∀ o x y, Ev o x y → D.E x y) {t : ℝ} {os os' : List O}
    {v : SegWord K} {sts : List (GStage K O)} {ns ns' : List V} {u : V} {wts : List (StageWit V)}
    {a : ℝ} {w : SegWord K} {x y : V} (hl : ns.length = os.length) :
    SchedJoin D Ev π a w (⟨t, os ++ os', v⟩ :: sts) x y (⟨ns ++ ns', u⟩ :: wts) ↔
      SchedJoin D Ev π a w (⟨t, os, []⟩ :: ⟨t, os', v⟩ :: sts) x y
        (⟨ns, lastP y ns⟩ :: ⟨ns', u⟩ :: wts) := by
  have hΦ : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y := fun o x y h => D.ev_valid (hEv o x y h)
  constructor
  · intro h
    have h' : Realizes D π (pieces a w) x y ∧ EvPath Ev y (os ++ os') (ns ++ ns') ∧
        SchedJoin D Ev π t v sts (lastP y (ns ++ ns')) u wts := h
    obtain ⟨h₁, h₂, h₃⟩ := h'
    obtain ⟨p₁, p₂⟩ := evPath_split hl h₂
    rw [lastP_append] at h₃
    have hm : D.Φ (lastP y ns) := evPath_lastP hΦ p₁ (Realizes.valid_end h₁)
    exact ⟨h₁, p₁, ⟨rfl, hm⟩, p₂, h₃⟩
  · intro h
    have h' : Realizes D π (pieces a w) x y ∧ EvPath Ev y os ns ∧
        (Realizes D π (pieces t ([] : SegWord K)) (lastP y ns) (lastP y ns) ∧
          EvPath Ev (lastP y ns) os' ns' ∧
          SchedJoin D Ev π t v sts (lastP (lastP y ns) ns') u wts) := h
    obtain ⟨h₁, p₁, -, p₂, h₃⟩ := h'
    refine ⟨h₁, evPath_append p₁ p₂, ?_⟩
    show SchedJoin D Ev π t v sts (lastP y (ns ++ ns')) u wts
    rw [lastP_append]
    exact h₃

theorem keysOf_append (π : V → K) : ∀ (wts₁ : List (StageWit V)) (wt : StageWit V)
    (wts₂ : List (StageWit V)) (y : V),
    keysOf π y (wts₁ ++ wt :: wts₂) =
      keysOf π y wts₁ ++ (π (finalP y wts₁), wt.after.map π) :: keysOf π wt.stop wts₂
  | [], _, _, _ => rfl
  | t :: wts₁, wt, wts₂, y =>
      congrArg (List.cons (π y, t.after.map π)) (keysOf_append π wts₁ wt wts₂ t.stop)

/-- **The labelled word with the ACTUAL readouts splits at the named junction**: the word of the part
before, the event pieces of the stage with the readouts of the named junction present, and the word of
the part after.  (Adapted from the separated review, probe P09.) -/
theorem schedWord_split_actual {sts₁ : List (GStage K O)} {wts₁ : List (StageWit V)}
    (st : GStage K O) (sts₂ : List (GStage K O)) (wt : StageWit V) (wts₂ : List (StageWit V)) (a : ℝ)
    (w : SegWord K) (y : V) (hl : wts₁.length = sts₁.length) :
    schedWord a w (sts₁ ++ st :: sts₂) (keysOf π y (wts₁ ++ wt :: wts₂)) =
      schedWord a w sts₁ (keysOf π y wts₁) ++
        (evPieces st.time (π (finalP y wts₁)) st.ops (wt.after.map π) ++
          schedWord st.time st.word sts₂ (keysOf π wt.stop wts₂)) := by
  rw [keysOf_append]
  exact schedWord_append st sts₂ _ _ a w ((keysOf_length π wts₁ y).trans hl)

/-- The two presentations of two operations at one instant — one stage, or two stages around an empty
block — have the same labelled word with the actual readouts.  (Adapted from the separated review,
probe P09.) -/
theorem schedWord_split_ops (t : ℝ) (o o' : O) (v : SegWord K) (a : ℝ) (w : SegWord K)
    (y n z u : V) :
    schedWord a w [⟨t, [o, o'], v⟩] (keysOf π y [⟨[n, z], u⟩]) =
      schedWord a w [⟨t, [o], []⟩, ⟨t, [o'], v⟩] (keysOf π y [⟨[n], n⟩, ⟨[z], u⟩]) := rfl

/-- **Comparison with the inherited unlabelled, untimed append** (`ASIMath.TimedInput.realizes_append`,
where the junction present is existential).  After erasure, the two parts of a scheduled history split
at a stage junction are inherited realizations that meet at the NAMED junction present `finalP y wts₁`
(first two conjuncts), and the inherited append composes them through it (third conjunct; its piece list
is the erased word of the whole by `schedWord_split_actual`, so that conjunct is also plain erasure).
One direction only: the named present witnesses the inherited existential.  Time is not in this
statement. -/
theorem schedJoin_erased_append (hEv : ∀ o x y, Ev o x y → D.E x y) {sts₁ : List (GStage K O)}
    {wts₁ : List (StageWit V)} {st : GStage K O} {sts₂ : List (GStage K O)} {wt : StageWit V}
    {wts₂ : List (StageWit V)} {a : ℝ} {w : SegWord K} {x y : V} (hl : wts₁.length = sts₁.length)
    (h : SchedJoin D Ev π a w (sts₁ ++ st :: sts₂) x y (wts₁ ++ wt :: wts₂)) :
    Realizes D π ((schedWord a w sts₁ (keysOf π y wts₁)).map OpPiece.forget) x (finalP y wts₁) ∧
      Realizes D π
        ((evPieces st.time (π (finalP y wts₁)) st.ops (wt.after.map π) ++
          schedWord st.time st.word sts₂ (keysOf π wt.stop wts₂)).map OpPiece.forget)
        (finalP y wts₁) (finalP wt.stop wts₂) ∧
      Realizes D π
        ((schedWord a w sts₁ (keysOf π y wts₁)).map OpPiece.forget ++
          (evPieces st.time (π (finalP y wts₁)) st.ops (wt.after.map π) ++
            schedWord st.time st.word sts₂ (keysOf π wt.stop wts₂)).map OpPiece.forget)
        x (finalP wt.stop wts₂) := by
  obtain ⟨h₁, hp, h₂⟩ := (schedJoin_append_iff hl).1 h
  have r₁ := opRealizes_realizes hEv _ _ _ h₁.realizes
  have r₂ := opRealizes_realizes hEv _ _ _ (opRealizes_evPieces_intro st.time hp h₂.realizes)
  exact ⟨r₁, r₂, (realizes_append _ _ x _).2 ⟨finalP y wts₁, r₁, r₂⟩⟩

/-! ### The inherited cases -/

variable {a b : ℝ} {w v : SegWord K} {x y z u : V}

/-- **The event-free case** (Dynamics02): a schedule with no stage is one realized block. -/
theorem schedJoin_nil_iff :
    SchedJoin D Ev π a w ([] : List (GStage K O)) x y [] ↔ Realizes D π (pieces a w) x y :=
  Iff.rfl

/-- **The one-event case** (Dynamics04): one stage with one operation is `EvJoin` through the same four
presents. -/
theorem schedJoin_one_iff {o : O} :
    SchedJoin D Ev π a w [⟨b, [o], v⟩] x y [⟨[z], u⟩] ↔ EvJoin D Ev π a w b o v x y z u :=
  ⟨fun h => ⟨h.1, h.2.1.1, h.2.2⟩, fun h => ⟨h.pre, ⟨h.ev, trivial⟩, h.post⟩⟩

/-- **Two ordered events at one instant** (Dynamics06): one stage with two operations is `Ev2Join`
through the same five presents; the named intermediate is the first `after` present. -/
theorem schedJoin_two_iff {o₁ o₂ : O} {m : V} :
    SchedJoin D Ev π a w [⟨b, [o₁, o₂], v⟩] x y [⟨[m, z], u⟩] ↔
      Ev2Join D Ev π a w b o₁ o₂ v x y m z u :=
  ⟨fun h => ⟨h.1, h.2.1.1, h.2.1.2.1, h.2.2⟩, fun h => ⟨h.pre, ⟨h.ev₁, h.ev₂, trivial⟩, h.post⟩⟩

/-- The schedule word of one stage with one operation is Dynamics04's `blockWord`. -/
theorem schedWord_one (a : ℝ) (w : SegWord K) (b : ℝ) (o : O) (k l : K) (v : SegWord K) :
    schedWord a w [⟨b, [o], v⟩] [(k, [l])] = blockWord a w b o k l v := rfl

/-- The schedule word of one stage with two operations is Dynamics06's `blockWord2`. -/
theorem schedWord_two (a : ℝ) (w : SegWord K) (b : ℝ) (o₁ o₂ : O) (k km l : K) (v : SegWord K) :
    schedWord a w [⟨b, [o₁, o₂], v⟩] [(k, [km, l])] = blockWord2 a w b o₁ o₂ k km l v := rfl

/-! ### Dynamics01's one-cell history at the realization level -/

/-- Dynamics01's unpacked one-cell segment–event–segment content is an `EvJoin` of the two one-cell
words through the actual presents of its two named segments.  (Comparison only: the schedule recovery
does not use it.) -/
theorem SESReal.evJoin {c : ℝ} {q₁ q₂ : ℝ → K} {o : O} {x' : V} {p₁ p₂ : ℝ → V}
    (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) :
    EvJoin D Ev π a [(b, q₁)] b o [(c, q₂)] x' (p₁ b) (p₂ b) (p₂ c) :=
  ⟨⟨p₁, h.le₁, h.adm₁, h.start, h.prof₁, rfl, D.formed h.adm₁ b h.le₁ (le_refl b)⟩, h.ev,
    ⟨p₂, h.le₂, h.adm₂, rfl, h.prof₂, rfl, D.formed h.adm₂ c h.le₂ (le_refl c)⟩⟩

/-- Conversely an `EvJoin` of two one-cell words has Dynamics01's unpacked content, with segments
through the same four presents.  The two segments are existential: `EvJoin` names presents, not
behaviours. -/
theorem evJoin_sesReal {c : ℝ} {q₁ q₂ : ℝ → K} {o : O}
    (h : EvJoin D Ev π a [(b, q₁)] b o [(c, q₂)] x y z u) :
    ∃ p₁ p₂ : ℝ → V, SESReal D Ev π a b c q₁ q₂ o x p₁ p₂ ∧ p₁ b = y ∧ p₂ b = z ∧ p₂ c = u := by
  obtain ⟨p₁, hab, hp₁, hpa, hag₁, hy, -⟩ := h.pre
  obtain ⟨p₂, hbc, hp₂, hpb, hag₂, hu, -⟩ := h.post
  refine ⟨p₁, p₂, ⟨hab, hbc, hp₁, hpa, hag₁, ?_, hp₂, hag₂⟩, hy, hpb, hu⟩
  rw [hy, hpb]
  exact h.ev

/-! ### Replay (Dynamics01) read on a schedule -/

/-- Only the scheduled operations have to replay. -/
theorem wordFit_schedWord {sts : List (GStage K O)}
    (he : ∀ st ∈ sts, ∀ o ∈ st.ops, OpFitAt D Ev π o) (kls : List (K × List K)) (a : ℝ)
    (w : SegWord K) : WordFit D Ev π (schedWord a w sts kls) := by
  intro t o k l hm
  obtain ⟨st, hst, -, ho⟩ := evt_mem_schedWord hm
  exact he st hst o ho

/-- **Replay of a scheduled history from a chosen formed start with the same retained value**, by
Dynamics01's `opRealizes_lift`.  The same schedule is realized from `x'` through the replay's OWN
junction presents, whose retained readouts are those of the witnessed junctions; the retained end is
kept.  Nothing is asserted about unretained content relative to the witnessed presents. -/
theorem schedJoin_replay (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {sts : List (GStage K O)} (hne : ∀ st ∈ sts, st.ops ≠ [])
    (he : ∀ st ∈ sts, ∀ o ∈ st.ops, OpFitAt D Ev π o) {wts : List (StageWit V)}
    (h : SchedJoin D Ev π a w sts x y wts) {x' : V} (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ (y' : V) (wts' : List (StageWit V)), SchedJoin D Ev π a w sts x' y' wts' ∧
      keysOf π y' wts' = keysOf π y wts ∧ π (finalP y' wts') = π (finalP y wts) := by
  obtain ⟨u', hR, hu'⟩ :=
    opRealizes_lift hEv hs (wordFit_schedWord he (keysOf π y wts) a w) h.realizes hx' hπ
  obtain ⟨y', wts', hJ, hk, hf⟩ := schedJoin_of_realizes hEv (keysOf_shape h hne) hR
  exact ⟨y', wts', hJ, hk, by rw [hf]; exact hu'⟩

end Real

end

end ASIMath.Dynamics.Schedule
