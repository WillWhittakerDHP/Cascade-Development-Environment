import ASIDyn.Dynamics15.Math.Transport
import ASIDyn.Dynamics10.Math.Assemble

/-!
# ASIDyn.Dynamics15.Math.Schedule — a finite schedule with named junctions as one actual history

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
Real time.  Generic over a dynamics, its typed steps, a retained key and Dynamics10's finite schedules.

## The bridge, and why it has to be strengthened

Dynamics10's `SchedJoin` is a scheduled history with EVERY junction named (`StageWit`): the first block from `x` to
`y`; at each stage the typed chain from the actual end of the previous block through the named `after` presents;
the stage's block to its named `stop`.  `SchedJoin.realizes` turns it into a labelled realization of `schedWord`, and
Dynamics13 `hist_of_realizes` / Dynamics14 `hist_of_realizes_tracks` turn that into an actual history.  But the
labelled word records only the RETAINED values of the junctions; a history recovered from the word has its own
junction presents, which agree with the named ones only at the key.  Dynamics10's
`ThermalUnshared.same_readouts` shows two junction lists with the same readouts of which only one is a history.

`schedJoin_hist` is the strengthened bridge.  From the assembly data itself (not from its word) it builds an actual
Dynamics13 history that
* tracks the schedule word (`Tracks`: event pieces with the recorded readouts, piece count, readings at every time),
* has exactly the named junctions as its occurrences, in schedule order (`stepList = schedSteps y sts wts`).

`Strict` is not assumed: equal adjacent stage times with an empty intervening block give consecutive occurrences at
one time through the named intermediate.

## Pieces

* `evChain`: a typed chain through named presents, put in front of a history from its last present;
  `evChain_stepList`, `evChain_tracks`.
* `Hist.append` (Dynamics13) with `append_stepList`, `append_word`, `Tracks.append`.
* `eligible_before_append`, `eligible_after_append`: **local occurrence indices after a split** — the `n`-th
  occurrence of the second part is the `(m + n)`-th of the whole, `m` the number of occurrences of the first part.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Dynamics.Schedule ASIMath.TimedInput
open ASIMath.Dynamics.TimeSubdivision ASIMath.Dynamics.EventAssembly

universe u v w z

/-! ## Appending histories -/

section Append
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

theorem append_stepList : ∀ {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z),
    (h₁.append h₂).stepList = h₁.stepList ++ h₂.stepList
  | _, _, _, _, _, _, Hist.done _ _ _, _ => rfl
  | _, _, _, _, _, _, Hist.seg _ _ _ _ rest, h₂ => append_stepList rest h₂
  | _, _, _, _, _, _, Hist.evt _ _ rest, h₂ => congrArg _ (append_stepList rest h₂)

theorem append_ops {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) :
    (h₁.append h₂).ops = h₁.ops ++ h₂.ops := by
  rw [← Hist.stepList_stamp, append_stepList, List.map_append, Hist.stepList_stamp, Hist.stepList_stamp]

theorem append_word (π : V → K) : ∀ {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z),
    (h₁.append h₂).word π = h₁.word π ++ h₂.word π
  | _, _, _, _, _, _, Hist.done _ _ _, _ => rfl
  | _, _, _, _, _, _, Hist.seg _ _ _ _ rest, h₂ => congrArg _ (append_word π rest h₂)
  | _, _, _, _, _, _, Hist.evt _ _ rest, h₂ => congrArg _ (append_word π rest h₂)

theorem evts_append : ∀ (l₁ l₂ : List (OpPiece T K O)), evts (l₁ ++ l₂) = evts l₁ ++ evts l₂
  | [], _ => rfl
  | OpPiece.seg _ _ _ :: l₁, l₂ => evts_append l₁ l₂
  | OpPiece.evt _ _ _ _ :: l₁, l₂ => congrArg _ (evts_append l₁ l₂)

theorem reads_append (l₁ l₂ : List (OpPiece T K O)) (t : T) (k : K) :
    Reads (l₁ ++ l₂) t k ↔ Reads l₁ t k ∨ Reads l₂ t k := by
  rw [reads_iff_mem, reads_iff_mem, reads_iff_mem]
  constructor
  · rintro ⟨m, hm, hr⟩
    rcases List.mem_append.1 hm with h | h
    · exact Or.inl ⟨m, h, hr⟩
    · exact Or.inr ⟨m, h, hr⟩
  · rintro (⟨m, hm, hr⟩ | ⟨m, hm, hr⟩)
    · exact ⟨m, List.mem_append.2 (Or.inl hm), hr⟩
    · exact ⟨m, List.mem_append.2 (Or.inr hm), hr⟩

/-- **Tracking is compositional along `append`.** -/
theorem Tracks.append {π : V → K} {ms₁ ms₂ : List (OpPiece T K O)} {a b c : T} {x y z : V}
    {h₁ : Hist D Ev a b x y} {h₂ : Hist D Ev b c y z} (t₁ : Tracks π ms₁ h₁) (t₂ : Tracks π ms₂ h₂) :
    Tracks π (ms₁ ++ ms₂) (h₁.append h₂) where
  evts := by rw [append_word, evts_append, evts_append, t₁.evts, t₂.evts]
  length := by rw [append_word, List.length_append, List.length_append, t₁.length, t₂.length]
  reads := fun t k => by rw [append_word, reads_append, reads_append, t₁.reads t k, t₂.reads t k]

/-- **Local index after a split, `before` side**: the `n`-th occurrence of the second part is the `(m + n)`-th of the
whole, `m` the occurrence count of the first. -/
theorem eligible_before_append {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) (n : Nat)
    (v : V) : (h₁.append h₂).Eligible (Window.before (h₁.stepList.length + n)) v ↔ h₂.Eligible (Window.before n) v := by
  show (∃ st, (h₁.append h₂).stepList[h₁.stepList.length + n]? = some st ∧ v = st.pre) ↔
    ∃ st, h₂.stepList[n]? = some st ∧ v = st.pre
  rw [append_stepList, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem eligible_after_append {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) (n : Nat)
    (v : V) : (h₁.append h₂).Eligible (Window.after (h₁.stepList.length + n)) v ↔ h₂.Eligible (Window.after n) v := by
  show (∃ st, (h₁.append h₂).stepList[h₁.stepList.length + n]? = some st ∧ v = st.post) ↔
    ∃ st, h₂.stepList[n]? = some st ∧ v = st.post
  rw [append_stepList, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The first part's occurrences keep their indices. -/
theorem eligible_before_append_left {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z)
    {n : Nat} (hn : n < h₁.stepList.length) (v : V) :
    (h₁.append h₂).Eligible (Window.before n) v ↔ h₁.Eligible (Window.before n) v := by
  show (∃ st, (h₁.append h₂).stepList[n]? = some st ∧ v = st.pre) ↔ ∃ st, h₁.stepList[n]? = some st ∧ v = st.pre
  rw [append_stepList, List.getElem?_append_left hn]

theorem eligible_after_append_left {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z)
    {n : Nat} (hn : n < h₁.stepList.length) (v : V) :
    (h₁.append h₂).Eligible (Window.after n) v ↔ h₁.Eligible (Window.after n) v := by
  show (∃ st, (h₁.append h₂).stepList[n]? = some st ∧ v = st.post) ↔ ∃ st, h₁.stepList[n]? = some st ∧ v = st.post
  rw [append_stepList, List.getElem?_append_left hn]

end Append

/-! ## Typed chains through named presents -/

section Chain
variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop}

/-- **A typed chain through named presents, in front of a history from its last present.**  All its occurrences
are at the start time of the history. -/
def evChain {t c : ℝ} {z : V} : (y : V) → (os : List O) → (ns : List V) → EvPath Ev y os ns →
    Hist D Ev t c (lastP y ns) z → Hist D Ev t c y z
  | _, [], [], _, rest => rest
  | _, o :: os, n :: ns, hp, rest => Hist.evt (z := n) o hp.1 (evChain n os ns hp.2 rest)
  | _, [], _ :: _, hp, _ => False.elim hp
  | _, _ :: _, [], hp, _ => False.elim hp

/-- The occurrences of one stage, at its time, through the named presents. -/
def evSteps (t : ℝ) : V → List O → List V → List (Step ℝ O V)
  | y, o :: os, n :: ns => ⟨t, o, y, n⟩ :: evSteps t n os ns
  | _, _, _ => []

theorem evChain_stepList {t c : ℝ} {z : V} : ∀ (y : V) (os : List O) (ns : List V) (hp : EvPath Ev y os ns)
    (rest : Hist D Ev t c (lastP y ns) z), (evChain y os ns hp rest).stepList = evSteps t y os ns ++ rest.stepList
  | _, [], [], _, _ => rfl
  | _, _ :: os, n :: ns, hp, rest => congrArg _ (evChain_stepList n os ns hp.2 rest)
  | _, [], _ :: _, hp, _ => False.elim hp
  | _, _ :: _, [], hp, _ => False.elim hp

theorem evChain_tracks {π : V → K} {t c : ℝ} {z : V} {ms : List (OpPiece ℝ K O)} :
    ∀ (y : V) (os : List O) (ns : List V) (hp : EvPath Ev y os ns) (rest : Hist D Ev t c (lastP y ns) z),
      Tracks π ms rest → Tracks π (evPieces t (π y) os (ns.map π) ++ ms) (evChain y os ns hp rest)
  | _, [], [], _, _, ht => ht
  | _, _ :: os, n :: ns, hp, rest, ht => Tracks.evt hp.1 (evChain_tracks n os ns hp.2 rest ht)
  | _, [], _ :: _, hp, _, _ => False.elim hp
  | _, _ :: _, [], hp, _, _ => False.elim hp

end Chain

/-! ## The strengthened bridge -/

section Bridge
variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}

/-- The occurrences of a schedule at its named junctions, in order. -/
def schedSteps : V → List (GStage K O) → List (StageWit V) → List (Step ℝ O V)
  | y, st :: sts, wt :: wts => evSteps st.time y st.ops wt.after ++ schedSteps wt.stop sts wts
  | _, _, _ => []

/-- One block of a schedule as an actual history tracking its cells. -/
theorem block_hist {a c : ℝ} {w : SegWord K} {x y : V} (hc : endT a w = c) (h : Realizes D π (pieces a w) x y) :
    ∃ hh : Hist D Ev a c x y, Tracks π (segOps a w) hh ∧ hh.stepList = [] := by
  have hr : OpRealizes D Ev π (segOps a w) x y := (opRealizes_segOps w a x y).2 h
  have hch : KChain a ((segOps (O := O) a w).map OpPiece.forget) c := by
    rw [segOps_forget, ← hc]
    exact pieces_kchain w a
  obtain ⟨hh, ht⟩ := hist_of_realizes_tracks (segOps a w) a c x y hch hr
  refine ⟨hh, ht, ?_⟩
  have e : evts (hh.word π) = [] := by
    rw [ht.evts]
    have h1 := evts_stamp (segOps (O := O) a w)
    rw [opsOf_segOps] at h1
    exact List.map_eq_nil_iff.1 h1
  rw [Hist.evts_word] at e
  exact List.map_eq_nil_iff.1 e

/-- **The strengthened bridge.**  A scheduled history with named junctions (Dynamics10 `SchedJoin`) under its time
hypotheses is an actual Dynamics13 history over the whole schedule, from its start to its final named present,
that tracks the schedule word with the named junctions' readouts and whose occurrences are exactly the named
junction steps, in schedule order. -/
theorem schedJoin_hist : ∀ {sts : List (GStage K O)} {wts : List (StageWit V)} {a c : ℝ} {w : SegWord K}
    {x y : V}, TFrame a w sts → schedEnd a w sts = c → SchedJoin D Ev π a w sts x y wts →
      ∃ h : Hist D Ev a c x (finalP y wts),
        Tracks π (schedWord a w sts (keysOf π y wts)) h ∧ h.stepList = schedSteps y sts wts
  | [], [], a, c, w, x, y, _, hc, hJ => by
    obtain ⟨hh, ht, hs⟩ := block_hist (D := D) (Ev := Ev) (c := c) hc hJ
    exact ⟨hh, ht, hs⟩
  | st :: sts, wt :: wts, a, c, w, x, y, hT, hc, hJ => by
    obtain ⟨hB, hP, hR⟩ := hJ
    obtain ⟨h₁, t₁, s₁⟩ := block_hist (D := D) (Ev := Ev) hT.1 hB
    obtain ⟨h₃', t₃, s₃⟩ := schedJoin_hist hT.2 hc hR
    let h₃ : Hist D Ev st.time c (lastP y wt.after) (finalP y (wt :: wts)) := h₃'
    refine ⟨h₁.append (evChain y st.ops wt.after hP h₃), ?_, ?_⟩
    · show Tracks π (segOps a w ++ (evPieces st.time (π y) st.ops (wt.after.map π) ++
        schedWord st.time st.word sts (keysOf π wt.stop wts))) _
      exact Tracks.append t₁ (evChain_tracks y st.ops wt.after hP h₃ t₃)
    · rw [append_stepList, s₁, evChain_stepList, show h₃.stepList = _ from s₃]
      rfl
  | [], _ :: _, _, _, _, _, _, _, _, hJ => False.elim hJ
  | _ :: _, [], _, _, _, _, _, _, _, hJ => False.elim hJ

end Bridge

end ASIMath.Inquiry
