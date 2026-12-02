import ASIDyn.Dynamics01.Math.Labelled

/-!
# ASIDyn.Dynamics07.Math.Record — what a retained start key determines about labelled histories

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 construction.  Generic over the time order, the presents, the retained key and the operation type.
No direct Mathlib import (Cascade 3.0.0 imports Mathlib; `Set` is Mathlib's).

## The three ingredients of a Cascade verdict

* **Cases**: formed actual starts.  Either the full family `formedStarts D : {x // D.Φ x} → V`, or any family
  `ι : I → V` with the explicit premise `∀ j, D.Φ (ι j)`.
* **Record**: the retained start key `π : V → K`.
* **Question**: for supplied interval bounds `a c` and a supplied class `W` of labelled words (a predicate on words,
  fixed before any start is looked at), `attain D Ev π a c W x` is the set of pairs `(word, retained end)` such that
  the word is in `W`, its pieces are chained in time from `a` to `c` (`KChain`), and SOME labelled realization
  (`OpRealizes`) from the actual start `x` ends at a present with that retained value.  A word carries its segment
  profiles, event stamps, operations and readouts, so a member of the set is a typed retained future, not an
  endpoint.

## Results

* `attain_subset_answer` (**soundness**, no premise): an attained pair is in `answer … (π x)`, the set built from
  the piecewise-witnessed `OpKRun` with the same time chain and class restriction.
* `attain_eq_answer` (**exact membership**): under event inclusion `hEv`, `SegFit` and replay of the operations of
  every word of the class (`ClassFit`), the two sets are equal at every formed start.  The route is the inherited
  `opRealizes_kRun` (one way) and `opKRun_lift` (the other); nothing is re-proved.
* `attain_hasAnswerKey`, `attain_determines`: the actual `Cascade.AnswerKey.HasAnswerKey` and
  `Cascade.Determination.Determines`, with `answer` as the explicit answer key.
* `ends`, `kEnds`, `ends_hasAnswerKey`, `ends_determines`, `mem_attain_fixed`: the fixed-word specialization.
  `ends` and `kEnds` are UNTIMED (bare `OpRealizes` / `OpKRun`); the question adds the word's time chain.
  `end_key_unique`, `ends_subsingleton`, `attain_snd_of_fst`: a nonempty word fixes its own retained end (the last
  profile value or readout), so for a fixed nonempty word `ends` is empty or one value, and in a member
  `(word, end)` the second component is a function of the word, except for `[]`, where it is the key of the
  start.
* `opsClass`, `classFit_opsClass`: a class that fixes the timed operations and leaves profiles, readouts and the
  segmentation free needs replay only of the operations of the skeleton.
* `attain_run`, `answer_realized`, `attain_transfer`: a member is realized as a timed `Run D a c` from the start,
  by `opRealizes_run`, the labelled realization kept in the statement.
* `answer_eq_empty`, `opKRun_start_occupied`: at a key that no formed present has, the answer key returns the empty
  set.  `HasAnswerKey` constrains the key function only at keys of cases.
* `nil_mem_attain_iff`, `evt_mem_attain_iff`: the empty word and a one-event word.  No positive span is assumed
  anywhere: for these words the chain condition forces `a = c`.  `attain_nilClass_determines`: the empty-word
  question is determined on formed starts with no fitting premise.
* `feasible_determines`, `ends_determines_of_feasible`, `feasible_determines_iff_ends`: for a FIXED word the yes/no
  question "is the word realizable from here" is determined exactly when its retained ends are, on any family.
  The weaker-question phenomenon is at the level of an operation with free readouts (`opFeasible` against
  `succKeys`, file `OneEvent`), not of a fixed word.

## What is not claimed

The verdict concerns the set of retained futures available from a start.  It does not identify the actual start
within its key class, nor the actual history: two formed starts with one key have equal sets, and the realizing
presents may differ (`GuardRecord.ends_differ`; inherited `ASIInterp.Dynamics.Thermal.replay_B_flows`).  `SegFit`
and `OpFitAt` are hypotheses here.  They are sufficient for determination.  File `Exact` shows they are necessary
on the full family for classes containing the one-piece words (`determines_allWords_iff`); for a smaller class or
family the verdict can be positive with a premise false (`FeasibilityGap.smaller_class`,
`FeasibilityGap.singleton_family_determined`).  For a `Set`-valued question `HasAnswerKey` and `Determines` are
equivalent in Cascade, classically (`Cascade.AnswerKey.hasAnswerKey_iff_of_determines`); `attain_hasAnswerKey` is
an existence statement, and the statement that carries the explicit key is `attain_eq_answer`.  The chain condition
reads the word only; without it a "realization" need not be a timed run, which is why it is part of the question
and why `attain_run` uses it.

Names in these comments are declaration names in `ASIMath.Dynamics.RecordBridge` unless a sub-namespace
(`GuardRecord`, `FeasibilityGap`) or a full name is written; "file `X`" names a module of this candidate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.RecordBridge

open ASIMath ASIMath.Dynamics

universe u v w z i r

/-! ## Cases -/

section Cases
variable {T : Type u} {V : Type v} {K : Type w} [LE T]

/-- **The full family of formed starts**: every formed present, once. -/
abbrev formedStarts (D : Dyn T V) : {x : V // D.Φ x} → V := Subtype.val

/-- What `Determines` says on the full family of formed starts: equal keys give equal answers. -/
theorem determines_formed_iff {A : Type r} (D : Dyn T V) (π : V → K) (q : V → A) :
    Cascade.Determination.Determines (formedStarts D) π q ↔
      ∀ x x' : V, D.Φ x → D.Φ x' → π x = π x' → q x = q x' :=
  ⟨fun h x x' hx hx' e => @h ⟨x, hx⟩ ⟨x', hx'⟩ e, fun h j j' e => h j.1 j'.1 j.2 j'.2 e⟩

end Cases

section Query
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]

/-! ## Record, question -/

/-- **Retained ends of a fixed word from the actual start `x`**: the retained values of the presents at which some
labelled realization of `ms` from `x` ends.  Untimed: no time chain is asked of `ms` here; `attain` adds it.  For a
nonempty word this set has at most one element (`ends_subsingleton`). -/
def ends (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (ms : List (OpPiece T K O)) (x : V) : Set K :=
  {l | ∃ y : V, OpRealizes D Ev π ms x y ∧ π y = l}

/-- **Retained ends of a fixed word from a key**, by piecewise witnesses (`OpKRun`): no single start is used.
Untimed, as `ends`. -/
def kEnds (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (ms : List (OpPiece T K O)) (k : K) : Set K :=
  {l | OpKRun D Ev π ms k l}

/-- **The question.**  The attainable pairs `(word, retained end)` from the actual start `x`, for supplied bounds
`a c` and a supplied class `W` of words. -/
def attain (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (a c : T) (W : List (OpPiece T K O) → Prop)
    (x : V) : Set (List (OpPiece T K O) × K) :=
  {m | W m.1 ∧ KChain a (m.1.map OpPiece.forget) c ∧ m.2 ∈ ends D Ev π m.1 x}

/-- **The answer key.**  The same class and time chain, with `OpKRun` from the key in place of a realization from
a start. -/
def answer (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (a c : T) (W : List (OpPiece T K O) → Prop)
    (k : K) : Set (List (OpPiece T K O) × K) :=
  {m | W m.1 ∧ KChain a (m.1.map OpPiece.forget) c ∧ m.2 ∈ kEnds D Ev π m.1 k}

/-- **Replay for a class**: the operations occurring in every word of the class replay at the key. -/
def ClassFit (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (W : List (OpPiece T K O) → Prop) : Prop :=
  ∀ ms, W ms → WordFit D Ev π ms

variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

theorem mem_ends {ms : List (OpPiece T K O)} {x : V} {l : K} :
    l ∈ ends D Ev π ms x ↔ ∃ y : V, OpRealizes D Ev π ms x y ∧ π y = l := Iff.rfl

theorem mem_kEnds {ms : List (OpPiece T K O)} {k l : K} :
    l ∈ kEnds D Ev π ms k ↔ OpKRun D Ev π ms k l := Iff.rfl

theorem mem_attain {a c : T} {W : List (OpPiece T K O) → Prop} {x : V} {m : List (OpPiece T K O) × K} :
    m ∈ attain D Ev π a c W x ↔
      W m.1 ∧ KChain a (m.1.map OpPiece.forget) c ∧ ∃ y : V, OpRealizes D Ev π m.1 x y ∧ π y = m.2 := Iff.rfl

theorem mem_answer {a c : T} {W : List (OpPiece T K O) → Prop} {k : K} {m : List (OpPiece T K O) × K} :
    m ∈ answer D Ev π a c W k ↔
      W m.1 ∧ KChain a (m.1.map OpPiece.forget) c ∧ OpKRun D Ev π m.1 k m.2 := Iff.rfl

/-! ## Fixed word: soundness, replay, equality -/

/-- **Soundness, no premise.**  A retained end reached from `x` is a retained end from the key of `x`. -/
theorem ends_subset_kEnds (ms : List (OpPiece T K O)) (x : V) :
    ends D Ev π ms x ⊆ kEnds D Ev π ms (π x) := by
  intro l h
  obtain ⟨y, hR, hy⟩ := h
  subst hy
  exact opRealizes_kRun ms x y hR

/-- **Replay.**  Under event inclusion, segment fitting and replay of the word's operations, a retained end from
the key is reached from every formed start with that key. -/
theorem kEnds_subset_ends (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) {x : V} (hx : D.Φ x) :
    kEnds D Ev π ms (π x) ⊆ ends D Ev π ms x :=
  fun l h => opKRun_lift hEv hs ms (π x) l x hw h hx rfl

/-- **Exact equality for a fixed word at a formed start.** -/
theorem ends_eq_kEnds (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) {x : V} (hx : D.Φ x) :
    ends D Ev π ms x = kEnds D Ev π ms (π x) :=
  Set.Subset.antisymm (ends_subset_kEnds ms x) (kEnds_subset_ends hEv hs hw hx)

/-! ## A class of words: soundness, exact membership -/

/-- **Soundness, no premise.**  An attained pair is in the answer at the key of the start. -/
theorem attain_subset_answer (a c : T) (W : List (OpPiece T K O) → Prop) (x : V) :
    attain D Ev π a c W x ⊆ answer D Ev π a c W (π x) := by
  intro m h
  obtain ⟨hW, hc, he⟩ := h
  exact mem_answer.2 ⟨hW, hc, ends_subset_kEnds m.1 x he⟩

/-- **Exact membership at every formed start.** -/
theorem mem_attain_iff_mem_answer (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) {x : V} (hx : D.Φ x)
    (m : List (OpPiece T K O) × K) :
    m ∈ attain D Ev π a c W x ↔ m ∈ answer D Ev π a c W (π x) := by
  constructor
  · exact fun h => attain_subset_answer a c W x h
  · intro h
    obtain ⟨hWm, hc, hk⟩ := h
    exact mem_attain.2 ⟨hWm, hc, kEnds_subset_ends hEv hs (hW m.1 hWm) hx hk⟩

/-- The same with the key supplied separately. -/
theorem mem_attain_iff_of_key (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) {x : V} (hx : D.Φ x) {k : K}
    (hk : π x = k) (m : List (OpPiece T K O) × K) :
    m ∈ attain D Ev π a c W x ↔ m ∈ answer D Ev π a c W k := by
  subst hk
  exact mem_attain_iff_mem_answer hEv hs hW a c hx m

/-- **The question equals the answer key at the record, at every formed start.** -/
theorem attain_eq_answer (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) {x : V} (hx : D.Φ x) :
    attain D Ev π a c W x = answer D Ev π a c W (π x) :=
  Set.ext (mem_attain_iff_mem_answer hEv hs hW a c hx)

/-- Two formed starts with one key have the same attainable retained futures. -/
theorem attain_eq_of_key (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) {x x' : V} (hx : D.Φ x)
    (hx' : D.Φ x') (h : π x = π x') : attain D Ev π a c W x = attain D Ev π a c W x' := by
  rw [attain_eq_answer hEv hs hW a c hx, attain_eq_answer hEv hs hW a c hx', h]

/-! ## The Cascade verdicts -/

section Family
variable {I : Type i} (ι : I → V)

/-- **Answer key.**  On any family of formed starts the retained start key has the answer key `answer` for the
attainable retained futures. -/
theorem attain_hasAnswerKey (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.AnswerKey.HasAnswerKey ι π (attain D Ev π a c W) :=
  ⟨answer D Ev π a c W, fun j => attain_eq_answer hEv hs hW a c (hι j)⟩

/-- **Determination.**  On any family of formed starts the retained start key determines the attainable retained
futures. -/
theorem attain_determines (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.Determination.Determines ι π (attain D Ev π a c W) :=
  Cascade.AnswerKey.determines_of_hasAnswerKey ι π _ (attain_hasAnswerKey ι hEv hs hW a c hι)

/-- Fixed word: the retained start key has the answer key `kEnds` for the retained ends. -/
theorem ends_hasAnswerKey (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.AnswerKey.HasAnswerKey ι π (ends D Ev π ms) :=
  ⟨kEnds D Ev π ms, fun j => ends_eq_kEnds hEv hs hw (hι j)⟩

/-- Fixed word: the retained start key determines the retained ends. -/
theorem ends_determines (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.Determination.Determines ι π (ends D Ev π ms) :=
  Cascade.AnswerKey.determines_of_hasAnswerKey ι π _ (ends_hasAnswerKey ι hEv hs hw hι)

end Family

/-- The verdicts on the full family of formed starts. -/
theorem attain_hasAnswerKey_formed (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) :
    Cascade.AnswerKey.HasAnswerKey (formedStarts D) π (attain D Ev π a c W) :=
  attain_hasAnswerKey _ hEv hs hW a c (fun j => j.2)

theorem attain_determines_formed (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) (a c : T) :
    Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a c W) :=
  attain_determines _ hEv hs hW a c (fun j => j.2)

/-! ## The fixed-word specialization of the question -/

/-- The one-word class fits when the word does. -/
theorem classFit_eq {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) :
    ClassFit D Ev π (fun w => w = ms) := by
  intro w h
  subst h
  exact hw

/-- With the one-word class the question is the set of retained ends of that word, tagged by the word, under the
word's own time chain. -/
theorem mem_attain_fixed {ms : List (OpPiece T K O)} {a c : T} {x : V} {m : List (OpPiece T K O) × K} :
    m ∈ attain D Ev π a c (fun w => w = ms) x ↔
      m.1 = ms ∧ KChain a (ms.map OpPiece.forget) c ∧ m.2 ∈ ends D Ev π ms x := by
  obtain ⟨w, l⟩ := m
  constructor
  · rintro ⟨h, hc, he⟩
    have h' : w = ms := h
    subst h'
    exact ⟨rfl, hc, he⟩
  · rintro ⟨h, hc, he⟩
    have h' : w = ms := h
    subst h'
    exact mem_attain.2 ⟨rfl, hc, he⟩

/-! ## A class that fixes the timed operations -/

/-- An event piece of a word contributes its time and operation to `opsOf`. -/
theorem mem_opsOf_of_mem :
    ∀ (ms : List (OpPiece T K O)) (a : T) (o : O) (k l : K), OpPiece.evt a o k l ∈ ms → (a, o) ∈ opsOf ms
  | [], _, _, _, _, h => by cases h
  | OpPiece.seg a' b q :: ms, a, o, k, l, h => by
    rcases List.mem_cons.1 h with e | h'
    · cases e
    · exact mem_opsOf_of_mem ms a o k l h'
  | OpPiece.evt a' o' k' l' :: ms, a, o, k, l, h => by
    rcases List.mem_cons.1 h with e | h'
    · cases e
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (mem_opsOf_of_mem ms a o k l h'))

/-- A word fits when the operations of its skeleton replay. -/
theorem wordFit_of_opsOf {ms : List (OpPiece T K O)}
    (h : ∀ (a : T) (o : O), (a, o) ∈ opsOf ms → OpFitAt D Ev π o) : WordFit D Ev π ms :=
  fun a o k l hm => h a o (mem_opsOf_of_mem ms a o k l hm)

/-- **The class of words with a fixed timed operation skeleton** `sk`: the event times and operations are fixed,
in order; segment profiles, event readouts, and the number and intervals of the segment pieces are free (`opsOf`
skips segment pieces; the time chain of the question constrains the intervals). -/
def opsClass (sk : List (T × O)) : List (OpPiece T K O) → Prop := fun ms => opsOf ms = sk

/-- For a fixed skeleton only the operations of the skeleton have to replay. -/
theorem classFit_opsClass {sk : List (T × O)} (h : ∀ (a : T) (o : O), (a, o) ∈ sk → OpFitAt D Ev π o) :
    ClassFit D Ev π (opsClass (K := K) sk) := by
  intro ms hms
  have e : opsOf ms = sk := hms
  refine wordFit_of_opsOf (fun a o hm => h a o ?_)
  rw [← e]
  exact hm

/-! ## Realization as a timed run -/

/-- **A member of the question is a timed run.**  The labelled realization is kept; the time chain makes it a
`Run D a c`. -/
theorem attain_run (hEv : ∀ o x y, Ev o x y → D.E x y) {a c : T} {W : List (OpPiece T K O) → Prop} {x : V}
    {m : List (OpPiece T K O) × K} (h : m ∈ attain D Ev π a c W x) :
    ∃ y : V, OpRealizes D Ev π m.1 x y ∧ π y = m.2 ∧ Run D a c x y := by
  obtain ⟨-, hc, y, hR, hy⟩ := h
  exact ⟨y, hR, hy, opRealizes_run hEv m.1 a c x y hc hR⟩

/-- **A member of the answer key is realized from every formed start with that key**, as a labelled realization
and a timed run. -/
theorem answer_realized (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) {a c : T} {x : V} (hx : D.Φ x)
    {m : List (OpPiece T K O) × K} (h : m ∈ answer D Ev π a c W (π x)) :
    ∃ y : V, OpRealizes D Ev π m.1 x y ∧ π y = m.2 ∧ Run D a c x y :=
  attain_run hEv ((mem_attain_iff_mem_answer hEv hs hW a c hx m).2 h)

/-- **Transfer within a key class.**  A typed retained future attained from `x` is realized, with the same word
and retained end and as a timed run, from every formed `x'` with the key of `x`.  The realizing presents are those
of `x'`; nothing says they are those of `x`. -/
theorem attain_transfer (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {W : List (OpPiece T K O) → Prop} (hW : ClassFit D Ev π W) {a c : T} {x x' : V} (hx' : D.Φ x')
    (hπ : π x' = π x) {m : List (OpPiece T K O) × K} (h : m ∈ attain D Ev π a c W x) :
    ∃ y' : V, OpRealizes D Ev π m.1 x' y' ∧ π y' = m.2 ∧ Run D a c x' y' := by
  have h' : m ∈ answer D Ev π a c W (π x) := attain_subset_answer a c W x h
  rw [← hπ] at h'
  exact answer_realized hEv hs hW hx' h'

/-! ## The domain of the answer key -/

/-- The start of a labelled realization is formed. -/
theorem opRealizes_start_formed (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y → D.Φ x
  | [], _, _, h => h.2
  | OpPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, hab, hp, hpa, -⟩ := h
    rw [← hpa]
    exact D.formed hp a (tle_refl a) hab
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, hE, -⟩ := h
    exact (D.ev_valid (hEv o x z hE)).1

/-- The end of a labelled realization is formed. -/
theorem opRealizes_end_formed :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y → D.Φ y
  | [], _, _, h => h.1 ▸ h.2
  | OpPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, -, -, -, -, hr⟩ := h
    exact opRealizes_end_formed ms (p b) y hr
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, -, -, -, hr⟩ := h
    exact opRealizes_end_formed ms z y hr

/-- **A supplied retained history starts at an occupied key**: some formed present has the retained start. -/
theorem opKRun_start_occupied (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ (ms : List (OpPiece T K O)) (k l : K), OpKRun D Ev π ms k l → ∃ x : V, D.Φ x ∧ π x = k
  | [], _, _, h => h.2
  | OpPiece.seg a b q :: ms, k, l, h => by
    obtain ⟨hab, ⟨p, hp, hag⟩, hqa, -⟩ := h
    exact ⟨p a, D.formed hp a (tle_refl a) hab, (hag a (tle_refl a) hab).trans hqa⟩
  | OpPiece.evt a o k₁ l₁ :: ms, k, l, h => by
    obtain ⟨hk, ⟨x, y, hE, hx, -⟩, -⟩ := h
    exact ⟨x, (D.ev_valid (hEv o x y hE)).1, hx.trans hk.symm⟩

/-- A supplied retained history ends at an occupied key. -/
theorem opKRun_end_occupied :
    ∀ (ms : List (OpPiece T K O)) (k l : K), OpKRun D Ev π ms k l → ∃ y : V, D.Φ y ∧ π y = l
  | [], _, _, h => by
    obtain ⟨hkl, x, hx, hπ⟩ := h
    exact ⟨x, hx, hπ.trans hkl⟩
  | OpPiece.seg a b q :: ms, k, l, h => by
    obtain ⟨-, -, -, hr⟩ := h
    exact opKRun_end_occupied ms (q b) l hr
  | OpPiece.evt a o k₁ l₁ :: ms, k, l, h => by
    obtain ⟨-, -, hr⟩ := h
    exact opKRun_end_occupied ms l₁ l hr

/-- **The answer key away from the cases.**  At a key that no formed present has, the fixed-word answer is the
empty set. -/
theorem kEnds_eq_empty (hEv : ∀ o x y, Ev o x y → D.E x y) {k : K} (hk : ¬ ∃ x : V, D.Φ x ∧ π x = k)
    (ms : List (OpPiece T K O)) : kEnds D Ev π ms k = ∅ :=
  Set.ext fun l => ⟨fun h => (hk (opKRun_start_occupied hEv ms k l h)).elim,
    fun h => ((Set.mem_empty_iff_false l).1 h).elim⟩

/-- At a key that no formed present has, the answer key returns the empty set.  This value is not an answer about
any case: `HasAnswerKey` constrains the key function only at the keys of cases, and at the key of a formed start
with `W []` and `a = c` the answer is never empty (`nil_mem_attain_iff` with `attain_subset_answer`). -/
theorem answer_eq_empty (hEv : ∀ o x y, Ev o x y → D.E x y) {k : K} (hk : ¬ ∃ x : V, D.Φ x ∧ π x = k)
    (a c : T) (W : List (OpPiece T K O) → Prop) : answer D Ev π a c W k = ∅ :=
  Set.ext fun m => ⟨fun h => (hk (opKRun_start_occupied hEv m.1 k m.2 h.2.2)).elim,
    fun h => ((Set.mem_empty_iff_false m).1 h).elim⟩

/-! ## The empty word and a one-event word -/

/-- **The empty word.**  It is attained exactly when it is in the class, the bounds coincide, the start is formed,
and the retained end is the key of the start. -/
theorem nil_mem_attain_iff {a c : T} {W : List (OpPiece T K O) → Prop} {x : V} {l : K} :
    (([] : List (OpPiece T K O)), l) ∈ attain D Ev π a c W x ↔ W [] ∧ a = c ∧ D.Φ x ∧ π x = l := by
  constructor
  · rintro ⟨hW, hc, y, ⟨hxy, hx⟩, hy⟩
    refine ⟨hW, hc, hx, ?_⟩
    rw [hxy]
    exact hy
  · rintro ⟨hW, hc, hx, hl⟩
    exact mem_attain.2 ⟨hW, hc, x, ⟨rfl, hx⟩, hl⟩

/-- The empty-word question at a formed start: the one pair `([], π x)` when the bounds coincide, nothing
otherwise. -/
theorem attain_nilClass_eq (a c : T) {x : V} (hx : D.Φ x) :
    attain D Ev π a c (fun w => w = []) x = {m | m.1 = [] ∧ a = c ∧ π x = m.2} := by
  refine Set.ext fun m => ?_
  obtain ⟨w, l⟩ := m
  constructor
  · rintro ⟨hw, hc, he⟩
    have hw' : w = [] := hw
    subst hw'
    obtain ⟨-, hac, -, hl⟩ := nil_mem_attain_iff.1 (mem_attain.2 ⟨hw, hc, he⟩)
    exact ⟨rfl, hac, hl⟩
  · rintro ⟨hw, hac, hl⟩
    have hw' : w = [] := hw
    subst hw'
    exact nil_mem_attain_iff.2 ⟨rfl, hac, hx, hl⟩

/-- **The empty-word question is determined** by the retained key on any family of formed starts, with no
fitting premise. -/
theorem attain_nilClass_determines {I : Type i} (ι : I → V) (a c : T) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.Determination.Determines ι π (attain D Ev π a c (fun w => w = [])) := by
  intro j j' e
  have e' : π (ι j) = π (ι j') := e
  show attain D Ev π a c (fun w => w = []) (ι j) = attain D Ev π a c (fun w => w = []) (ι j')
  rw [attain_nilClass_eq a c (hι j), attain_nilClass_eq a c (hι j'), e']

/-- **A one-event word.**  It is attained exactly when it is in the class, the event stamp and both bounds
coincide, and the start has an `o`-step with the supplied readouts to a formed present; the retained end is the
second readout.  No positive span is involved. -/
theorem evt_mem_attain_iff {a c : T} {W : List (OpPiece T K O) → Prop} {x : V} {a' : T} {o : O} {k l l' : K} :
    ([OpPiece.evt a' o k l], l') ∈ attain D Ev π a c W x ↔
      W [OpPiece.evt a' o k l] ∧ (a = a' ∧ a = c) ∧
        ∃ z : V, Ev o x z ∧ π x = k ∧ π z = l ∧ D.Φ z ∧ l = l' := by
  constructor
  · rintro ⟨hW, hc, y, ⟨z, hE, hk, hl, hzy, hz⟩, hy⟩
    refine ⟨hW, hc, z, hE, hk, hl, hz, ?_⟩
    have hy' : π y = l' := hy
    rw [← hl, hzy]
    exact hy'
  · rintro ⟨hW, hc, z, hE, hk, hl, hz, hll⟩
    exact mem_attain.2 ⟨hW, hc, z, ⟨z, hE, hk, hl, rfl, hz⟩, hl.trans hll⟩

/-- A one-event member is a zero-span timed run at the event stamp. -/
theorem evt_attain_run (hEv : ∀ o x y, Ev o x y → D.E x y) {a c : T} {W : List (OpPiece T K O) → Prop}
    {x : V} {a' : T} {o : O} {k l l' : K} (h : ([OpPiece.evt a' o k l], l') ∈ attain D Ev π a c W x) :
    a' = a ∧ c = a ∧ ∃ z : V, Ev o x z ∧ π z = l' ∧ Run D a a x z := by
  obtain ⟨-, ⟨h1, h2⟩, z, hE, -, hl, -, hll⟩ := evt_mem_attain_iff.1 h
  exact ⟨h1.symm, h2.symm, z, hE, hl.trans hll, Run.ev (hEv o x z hE)⟩

/-! ## A fixed word: its retained end, and its yes/no question -/

/-- **A nonempty word fixes its retained end.**  The retained value at the end of ANY realization of a nonempty
word, from ANY start, is the same: the last segment profile at its right end, or the last event's second readout.
(Adopted from the separated review of v1,
`REVIEW_DYN07_A` in the Dynamics07 return, probe `P02`.) -/
theorem end_key_unique :
    ∀ (ms : List (OpPiece T K O)) (x y x' y' : V), ms ≠ [] → OpRealizes D Ev π ms x y →
      OpRealizes D Ev π ms x' y' → π y = π y'
  | [], _, _, _, _, h, _, _ => (h rfl).elim
  | [OpPiece.seg a b q], x, y, x', y', _, h, h' => by
    obtain ⟨p, hab, -, -, hag, hpy, -⟩ := h
    obtain ⟨p', -, -, -, hag', hpy', -⟩ := h'
    rw [← hpy, ← hpy']
    exact (hag b hab (tle_refl b)).trans (hag' b hab (tle_refl b)).symm
  | [OpPiece.evt a o k l], x, y, x', y', _, h, h' => by
    obtain ⟨z, -, -, hl, hzy, -⟩ := h
    obtain ⟨z', -, -, hl', hzy', -⟩ := h'
    rw [← hzy, ← hzy', hl, hl']
  | OpPiece.seg a b q :: m :: ms, x, y, x', y', _, h, h' => by
    obtain ⟨p, -, -, -, -, hr⟩ := h
    obtain ⟨p', -, -, -, -, hr'⟩ := h'
    exact end_key_unique (m :: ms) (p b) y (p' b) y' (List.cons_ne_nil m ms) hr hr'
  | OpPiece.evt a o k l :: m :: ms, x, y, x', y', _, h, h' => by
    obtain ⟨z, -, -, -, hr⟩ := h
    obtain ⟨z', -, -, -, hr'⟩ := h'
    exact end_key_unique (m :: ms) z y z' y' (List.cons_ne_nil m ms) hr hr'

/-- The retained ends of a nonempty word have at most one element, whatever the starts. -/
theorem ends_subsingleton {ms : List (OpPiece T K O)} (hne : ms ≠ []) {x x' : V} {l l' : K}
    (h : l ∈ ends D Ev π ms x) (h' : l' ∈ ends D Ev π ms x') : l = l' := by
  obtain ⟨y, hR, hy⟩ := h
  obtain ⟨y', hR', hy'⟩ := h'
  rw [← hy, ← hy']
  exact end_key_unique ms x y x' y' hne hR hR'

/-- **In a member of the question the retained end is redundant for a nonempty word**: two members with the same
nonempty word, at any starts, classes and bounds, have the same retained end. -/
theorem attain_snd_of_fst {a c a' c' : T} {W W' : List (OpPiece T K O) → Prop} {x x' : V}
    {w : List (OpPiece T K O)} {l l' : K} (hne : w ≠ [])
    (h : (w, l) ∈ attain D Ev π a c W x) (h' : (w, l') ∈ attain D Ev π a' c' W' x') : l = l' := by
  obtain ⟨-, -, he⟩ := h
  obtain ⟨-, -, he'⟩ := h'
  exact ends_subsingleton hne he he'

/-- The word is realizable from the actual start.  Untimed, as `ends`. -/
def feasible (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (ms : List (OpPiece T K O)) (x : V) : Prop :=
  ∃ y : V, OpRealizes D Ev π ms x y

theorem feasible_iff_ends_nonempty {ms : List (OpPiece T K O)} {x : V} :
    feasible D Ev π ms x ↔ ∃ l : K, l ∈ ends D Ev π ms x :=
  ⟨fun ⟨y, h⟩ => ⟨π y, y, h, rfl⟩, fun ⟨_, y, h, _⟩ => ⟨y, h⟩⟩

/-- Determination of the retained ends of a word gives determination of its feasibility. -/
theorem feasible_determines_of_ends {I : Type i} (ι : I → V) {ms : List (OpPiece T K O)}
    (h : Cascade.Determination.Determines ι π (ends D Ev π ms)) :
    Cascade.Determination.Determines ι π (feasible D Ev π ms) := by
  intro j j' hjj'
  have e : ends D Ev π ms (ι j) = ends D Ev π ms (ι j') := h hjj'
  show feasible D Ev π ms (ι j) = feasible D Ev π ms (ι j')
  rw [propext feasible_iff_ends_nonempty, propext feasible_iff_ends_nonempty, e]

/-- One inclusion of the converse, for a nonempty word. -/
theorem ends_subset_of_feasible_eq {ms : List (OpPiece T K O)} (hne : ms ≠ []) {x x' : V}
    (hf : feasible D Ev π ms x = feasible D Ev π ms x') : ends D Ev π ms x ⊆ ends D Ev π ms x' := by
  rintro l ⟨y, hR, hy⟩
  have hf' : feasible D Ev π ms x' := by
    rw [← hf]
    exact ⟨y, hR⟩
  obtain ⟨y', hR'⟩ := hf'
  exact ⟨y', hR', (end_key_unique ms x' y' x y hne hR' hR).trans hy⟩

/-- The empty word: its retained ends at a formed start are the key of the start. -/
theorem ends_nil_eq {x : V} (hx : D.Φ x) : ends D Ev π ([] : List (OpPiece T K O)) x = {l | π x = l} := by
  refine Set.ext fun l => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hxy, -⟩, hy⟩
    have hy' : π y = l := hy
    show π x = l
    rw [hxy]
    exact hy'
  · intro hl
    exact ⟨x, ⟨rfl, hx⟩, hl⟩

/-- One inclusion of the converse, for the empty word: equal feasibility gives formation of the second start. -/
theorem ends_nil_subset_of_feasible_eq {x x' : V} (e : π x = π x')
    (hf : feasible D Ev π ([] : List (OpPiece T K O)) x = feasible D Ev π ([] : List (OpPiece T K O)) x') :
    ends D Ev π ([] : List (OpPiece T K O)) x ⊆ ends D Ev π ([] : List (OpPiece T K O)) x' := by
  rintro l ⟨y, ⟨hxy, hΦ⟩, hy⟩
  have hf' : feasible D Ev π ([] : List (OpPiece T K O)) x' := by
    rw [← hf]
    exact ⟨y, hxy, hΦ⟩
  obtain ⟨y', -, hΦ'⟩ := hf'
  have hy' : π y = l := hy
  refine ⟨x', ⟨rfl, hΦ'⟩, ?_⟩
  show π x' = l
  rw [← e, hxy]
  exact hy'

/-- **For a fixed word, feasibility determined gives retained ends determined**, on any family, with no fitting
and no formation premise: a nonempty word fixes its retained end, and the empty word ends at the key of its start.
(Adopted from the separated review, `REVIEW_DYN07_A` and its delta check in the Dynamics07 return, probes `P02`
and `Q02`.) -/
theorem ends_determines_of_feasible {I : Type i} (ι : I → V) (ms : List (OpPiece T K O))
    (h : Cascade.Determination.Determines ι π (feasible D Ev π ms)) :
    Cascade.Determination.Determines ι π (ends D Ev π ms) := by
  intro j j' e
  have e' : π (ι j) = π (ι j') := e
  have hf : feasible D Ev π ms (ι j) = feasible D Ev π ms (ι j') := h e
  show ends D Ev π ms (ι j) = ends D Ev π ms (ι j')
  by_cases hne : ms = []
  · subst hne
    exact Set.Subset.antisymm (ends_nil_subset_of_feasible_eq e' hf)
      (ends_nil_subset_of_feasible_eq e'.symm hf.symm)
  · exact Set.Subset.antisymm (ends_subset_of_feasible_eq hne hf) (ends_subset_of_feasible_eq hne hf.symm)

/-- **For a fixed word the two verdicts are equivalent**, on any family. -/
theorem feasible_determines_iff_ends {I : Type i} (ι : I → V) (ms : List (OpPiece T K O)) :
    Cascade.Determination.Determines ι π (feasible D Ev π ms) ↔
      Cascade.Determination.Determines ι π (ends D Ev π ms) :=
  ⟨ends_determines_of_feasible ι ms, feasible_determines_of_ends ι⟩

/-- **Feasibility of a word is determined** by the retained start key, under the premises of the bridge.  For a
fixed word this is equivalent to the determination of its retained ends (`feasible_determines_iff_ends`). -/
theorem feasible_determines {I : Type i} (ι : I → V) (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.Determination.Determines ι π (feasible D Ev π ms) :=
  feasible_determines_of_ends ι (ends_determines ι hEv hs hw hι)

end Query

end ASIMath.Dynamics.RecordBridge
