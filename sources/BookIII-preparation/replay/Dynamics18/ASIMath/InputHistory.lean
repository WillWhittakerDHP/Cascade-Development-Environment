import Cascade
import ASIMath.RMoore
import ASIMath.CoupledFormation

/-!
# ASIMath.InputHistory — finite input histories through shared intermediate states

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-14 construction.  The read-only `Cascade` 3.0.0 reference (which imports Mathlib); generic (no physics).

## The gap this file fills

`ASIMath.RMoore` has an input-indexed raw step relation, `Reach`, and `Sim`/`Back`/`Bisim`.
`ASIMath.CoupledFormation` shows that an admissible edge of `RMoore.couple` is exactly a valid present
(`valid_iff`) and that `Bisim` plus `Hits` gives Cascade's `RoutesLift` — but only for the *unlabelled*
admissible step relation `admRel`, which existentially erases inputs.  That theorem therefore cannot say
"from this chosen start, the declared input word is reproduced".  This file adds the small missing
indexed layer: a **finite history** that keeps the selected inputs *and* the actually matching
intermediate states.

## Objects (all discrete: a history is a finite word, not a duration)

* `Hist A s r` — `r : List (X × A.S)` lists, in order, the input consumed and the state reached at each
  step.  It holds when `s` is admissible and every consecutive pair is an admissible raw step
  (`hist_nil`, `hist_cons`).  A zero-step history at `s` is exactly "`s` is admissible"; it is **not** a
  formed response (see `zero_step_not_formed`).  `word r` is the declared input word, `visited s r` the
  states borne (start included), `endOf s r` the end state.
* Forgetting labels: `edge A` is the unlabelled admissible edge relation (for `couple A B R` it is
  `CoupledFormation.Edge`, `edge_couple`).  `route_of_hist` / `hist_of_route` prove that a history
  forgets to a route (`List.IsChain`) of `edge A`, and that every route from an admissible start is the
  state list of some history (inputs recovered existentially — the only information a route keeps).
  `isRoute_admRel_iff` is the exact bridge to `CoupledFormation.admRel` on admissible subtypes.

## Operations and algebra (extensional level)

* `hist_append_iff`: `Hist s (r₁ ++ r₂) ↔ Hist s r₁ ∧ Hist (endOf s r₁) r₂` — composition goes through
  ONE shared intermediate state, the end state of the first part (`hist_join`, with the matching state
  `m` an explicit hypothesis), and `hist_cut` / `hist_cut_word` cut at an input-prefix boundary, with the
  words `us`, `vs` of the pieces exactly the declared split.
* Unit and associativity hold as equalities of the *retained data* (`List` laws, `endOf_append`) and as
  `Iff`s of validity (`hist_unit_left`, `hist_unit_right`, `hist_append3_iff`).  No claim is made that
  two arbitrary hidden realizations of the same endpoints coincide: a history is its own witness.
* `hist_inv`, `hist_adm_visited`: admissibility, and any invariant preserved by admissible steps,
  holds at every visited state.
* `reach_iff_hist`: `RMoore.Reach` is exactly "the end of a history from an initial state".

## Projection and chosen-start lifting

* `sim_hist` (forward): a `Sim` carries a history to a history of the target along `simSteps f hx`,
  which records at each step the translated input `hx s x` *at the source state s* and the image state.
  `simSteps_cons` is the pointwise translation equality; `trWord` is the translated word.
  Readouts/questions: `sim_readouts`, `sim_question`, `sim_question_end` (at the actual mapped scope
  `g (A.out t) = B.out (f t)` of `Sim`).
* `back_hist` (ordinary lifting): `Back` lifts a supplied target history from the image of **every
  admissible source start** `s` to a source history from `s` with `simSteps f hx s r = r'`: right image
  and right translated inputs.  The **source inputs are chosen** during lifting (they are only required
  to translate to the target's); `bisim_hist_iff`, `bisim_question`, `bisim_route_lift`.
* **What ordinary `Back` does not give.**  It does not reproduce an independently prescribed source word.
  `LabelBack` is a sufficient labelwise condition: *for every source input `x`* (not just every target
  input), every admissible target step from the image on the translated label `hx s x` lifts to a
  source step **on that same `x`**.  Restricted to a state-independent translation `h : X → X'`,
  `labelBack_word` proves: for every prescribed source word `w` and target history whose word is
  `w.map h`, a source history over exactly `w` exists with the right image.  `back_of_labelBack` says
  `LabelBack` plus translation-surjectivity gives `Back`; `gate_bisim_not_fixed_word` is a finite
  `Bisim` for which the prescribed-word guarantee fails (and `labelBack_not_back` shows the converse
  direction needs the surjectivity premise).  With a state-dependent `hx` only the chosen-source
  statement `back_hist` (with `simSteps`) is claimed; no fixed-word statement is made for that case.
  The separation of `Back` from `LabelBack` comes only from a non-injective or non-surjective translation
  (in the gate, the source input is forgotten into `Unit`); both witnesses are one-state examples.

## Connection to coupled formation (namespace `CoupledFormation`)

`presents s r` retains, for each step, the formed present `present s x s'` (pre-state, input, response);
`hist_couple_iff`: a history of `RMoore.couple A B R` is exactly an admissible start together with a chain
of **valid** presents; consecutive presents are linked automatically (`presents_linked`: the second's
borne condition is the first's response — the `Succ` witness), `presents_inputs`/`presents_next`/
`presents_pre` read the retained input / response / pre-state back.  `exists_hist_of_chain` is the
converse (every chain of valid presents is the presents of a history).  `hist_one_iff_formed` ties one-step
histories to `PresentConfig.Formed`; `zero_step_not_formed` records that an admissible start with a
zero-step history can fail to have a one-step history **on a particular input** (the actual deadlock witness of
`RMoore`; other inputs at the same start may well have one).

## Interface with `ASIMath.Run` / `Trace` (not integrated here)

`Run.seq` composes through one intermediate present and `Run.cut` cuts at a time through a witness
present; `Trace.KRun`/`Realizes`/`krun_lift` and `Realization.driven_backAtTargets` keep *supplied timed
pieces* (segment profiles, event readouts) from a formed start under `SegFit`/`EvFit`.  `hist_append_iff`
/ `hist_cut` are the discrete input-word analogues of `Run.seq`/`Run.cut` (same shape: ONE shared
intermediate state; this is an analogy of shape, not a proved connection, and `hist_assoc`/`hist_unit_left`/
`hist_unit_right` are essentially `List` laws, so only `hist_append_iff`/`hist_append3_iff` carry content).  A finite input history carries no time and no interval profile; it is not an
event sequence of `Dyn`, and no adapter into `Dyn`/`Run` is claimed (encoding evolution as instantaneous
events merely to obtain one is exactly what is *not* done).  Elapsed duration, continuous input profiles
and a driver contract that consumes the retained inputs remain open.

## Not claimed

That a formed response exists at the end of a history; that `Back` reproduces a prescribed source word;
anything about duration, interval profiles, hybrid behaviour or schedulers; that the translation maps of an
interpretation are physical.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

namespace RMoore

/-! ## Generic list bookkeeping over steps `(input, state reached)` -/

section Generic
variable {X X' S T : Type}

/-- End state of a list of steps started at `s`. -/
def endOf : S → List (X × S) → S
  | s, [] => s
  | _, (_, s') :: r => endOf s' r

/-- The states borne by a history, start included. -/
def visited (s : S) (r : List (X × S)) : List S := s :: r.map Prod.snd

/-- The states borne *before* each step. -/
def pre : S → List (X × S) → List S
  | _, [] => []
  | s, (_, s') :: r => s :: pre s' r

/-- The declared input word of a list of steps. -/
def word (r : List (X × S)) : List X := r.map Prod.fst

theorem endOf_append (s : S) (r₁ r₂ : List (X × S)) :
    endOf s (r₁ ++ r₂) = endOf (endOf s r₁) r₂ := by
  induction r₁ generalizing s with
  | nil => rfl
  | cons c r₁ ih => obtain ⟨x, s'⟩ := c; exact ih s'

theorem word_append (r₁ r₂ : List (X × S)) : word (r₁ ++ r₂) = word r₁ ++ word r₂ := by
  simp [word]

/-- Translate each step's input *at the state it is consumed in*, and map the states reached. -/
def simSteps (f : S → T) (hx : S → X → X') : S → List (X × S) → List (X' × T)
  | _, [] => []
  | s, (x, s') :: r => (hx s x, f s') :: simSteps f hx s' r

/-- The translated word: the input `hx s x` at the *source* state `s` of each step. -/
def trWord (hx : S → X → X') : S → List (X × S) → List X'
  | _, [] => []
  | s, (x, s') :: r => hx s x :: trWord hx s' r

theorem simSteps_cons (f : S → T) (hx : S → X → X') (s : S) (x : X) (s' : S) (r : List (X × S)) :
    simSteps f hx s ((x, s') :: r) = (hx s x, f s') :: simSteps f hx s' r := rfl

theorem simSteps_length (f : S → T) (hx : S → X → X') :
    ∀ (r : List (X × S)) (s : S), (simSteps f hx s r).length = r.length
  | [], _ => rfl
  | (_, s') :: r, _ => by simp only [simSteps, List.length_cons, simSteps_length f hx r s']

theorem simSteps_word (f : S → T) (hx : S → X → X') :
    ∀ (r : List (X × S)) (s : S), word (simSteps f hx s r) = trWord hx s r
  | [], _ => rfl
  | (x, s') :: r, s => by
      simp only [simSteps, trWord, word, List.map_cons]
      exact congrArg (hx s x :: ·) (simSteps_word f hx r s')

theorem simSteps_snd (f : S → T) (hx : S → X → X') :
    ∀ (r : List (X × S)) (s : S), (simSteps f hx s r).map Prod.snd = (r.map Prod.snd).map f
  | [], _ => rfl
  | (x, s') :: r, s => by
      simp only [simSteps, List.map_cons]
      exact congrArg (f s' :: ·) (simSteps_snd f hx r s')

theorem simSteps_visited (f : S → T) (hx : S → X → X') (s : S) (r : List (X × S)) :
    visited (f s) (simSteps f hx s r) = (visited s r).map f := by
  simp [visited, simSteps_snd]

theorem simSteps_end (f : S → T) (hx : S → X → X') :
    ∀ (r : List (X × S)) (s : S), endOf (f s) (simSteps f hx s r) = f (endOf s r)
  | [], _ => rfl
  | (x, s') :: r, s => simSteps_end f hx r s'

theorem simSteps_append (f : S → T) (hx : S → X → X') :
    ∀ (r₁ r₂ : List (X × S)) (s : S),
      simSteps f hx s (r₁ ++ r₂) = simSteps f hx s r₁ ++ simSteps f hx (endOf s r₁) r₂
  | [], r₂, s => rfl
  | (x, s') :: r₁, r₂, s => by
      simp only [List.cons_append, simSteps, endOf]
      exact congrArg (_ :: ·) (simSteps_append f hx r₁ r₂ s')

end Generic

/-! ## Histories of an account -/

section Histories
variable {X X' Y Y' : Type}

/-- **A finite input history of `A` from `s`.**  The list gives, in order, the input consumed and the
state reached at each step; the start and every state reached are admissible and every consecutive pair
is a raw step of `A`.  The inputs and the matching intermediate states are retained. -/
def Hist (A : RMoore X Y) : A.S → List (X × A.S) → Prop
  | s, [] => A.adm s
  | s, (x, s') :: r => A.adm s ∧ A.step s x s' ∧ Hist A s' r

@[simp] theorem hist_nil (A : RMoore X Y) (s : A.S) : Hist A s [] ↔ A.adm s := Iff.rfl

@[simp] theorem hist_cons (A : RMoore X Y) (s : A.S) (x : X) (s' : A.S) (r : List (X × A.S)) :
    Hist A s ((x, s') :: r) ↔ A.adm s ∧ A.step s x s' ∧ Hist A s' r := Iff.rfl

theorem hist_adm_start {A : RMoore X Y} {s : A.S} {r : List (X × A.S)} (h : Hist A s r) :
    A.adm s := by
  cases r with
  | nil => exact h
  | cons c r =>
      obtain ⟨x, s'⟩ := c
      exact ((hist_cons A s x s' r).1 h).1

theorem hist_adm_end {A : RMoore X Y} :
    ∀ (r : List (X × A.S)) (s : A.S), Hist A s r → A.adm (endOf s r)
  | [], s, h => h
  | (x, s') :: r, s, h => hist_adm_end r s' ((hist_cons A s x s' r).1 h).2.2

/-- Every visited state is admissible. -/
theorem hist_adm_visited {A : RMoore X Y} :
    ∀ (r : List (X × A.S)) (s : A.S), Hist A s r → ∀ t ∈ visited s r, A.adm t
  | [], s, h, t, ht => by
      simp only [visited, List.map_nil, List.mem_singleton] at ht
      subst ht; exact h
  | (x, s') :: r, s, h, t, ht => by
      obtain ⟨hs, -, hr⟩ := (hist_cons A s x s' r).1 h
      simp only [visited, List.map_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hs
      · exact hist_adm_visited r s' hr t (by simpa [visited] using ht)

/-- **Composition through one shared intermediate state.** -/
theorem hist_append_iff (A : RMoore X Y) :
    ∀ (r₁ r₂ : List (X × A.S)) (s : A.S),
      Hist A s (r₁ ++ r₂) ↔ Hist A s r₁ ∧ Hist A (endOf s r₁) r₂
  | [], r₂, s => by
      simp only [List.nil_append, endOf]
      constructor
      · intro h; exact ⟨hist_adm_start h, h⟩
      · intro h; exact h.2
  | (x, s') :: r₁, r₂, s => by
      simp only [List.cons_append, hist_cons, endOf]
      rw [hist_append_iff A r₁ r₂ s']
      simp only [and_assoc]

/-- Join two histories at a genuinely shared intermediate state `m` (the end of the first and the start
of the second); the declared words concatenate (`word_append`). -/
theorem hist_join {A : RMoore X Y} {s m : A.S} {r₁ r₂ : List (X × A.S)}
    (h₁ : Hist A s r₁) (hm : endOf s r₁ = m) (h₂ : Hist A m r₂) : Hist A s (r₁ ++ r₂) :=
  (hist_append_iff A r₁ r₂ s).2 ⟨h₁, by rw [hm]; exact h₂⟩

/-- Cut a history after `n` steps through its witness intermediate state. -/
theorem hist_cut {A : RMoore X Y} (n : Nat) {s : A.S} {r : List (X × A.S)} (h : Hist A s r) :
    Hist A s (r.take n) ∧ Hist A (endOf s (r.take n)) (r.drop n) := by
  apply (hist_append_iff A (r.take n) (r.drop n) s).1
  rw [List.take_append_drop]; exact h

/-- Cut at an input-prefix boundary: if the declared word is `us ++ vs`, the pieces are histories with
words exactly `us` and `vs`. -/
theorem hist_cut_word {A : RMoore X Y} {s : A.S} {r : List (X × A.S)} {us vs : List X}
    (h : Hist A s r) (hw : word r = us ++ vs) :
    Hist A s (r.take us.length) ∧ word (r.take us.length) = us ∧
    Hist A (endOf s (r.take us.length)) (r.drop us.length) ∧ word (r.drop us.length) = vs := by
  obtain ⟨h1, h2⟩ := hist_cut us.length h
  have e1 : word (r.take us.length) = us := by
    have : (word r).take us.length = us := by rw [hw]; simp
    simpa [word, List.map_take] using this
  have e2 : word (r.drop us.length) = vs := by
    have : (word r).drop us.length = vs := by rw [hw]; simp
    simpa [word, List.map_drop] using this
  exact ⟨h1, e1, h2, e2⟩

/-- Empty histories are units on the left. -/
theorem hist_unit_left (A : RMoore X Y) (s : A.S) (r : List (X × A.S)) :
    Hist A s ([] ++ r) ↔ Hist A s r := by simp

/-- Empty histories are units on the right: the end state of a history carries the empty history that
joins to it without change. -/
theorem hist_unit_right {A : RMoore X Y} {s : A.S} {r : List (X × A.S)} (h : Hist A s r) :
    r ++ [] = r ∧ Hist A (endOf s r) [] :=
  ⟨List.append_nil r, hist_adm_end r s h⟩

/-- Associativity at the level of retained data and of validity: the three-fold join is valid exactly
when each piece is valid from the state the previous piece ended in. -/
theorem hist_append3_iff (A : RMoore X Y) (r₁ r₂ r₃ : List (X × A.S)) (s : A.S) :
    Hist A s (r₁ ++ r₂ ++ r₃) ↔
      Hist A s r₁ ∧ Hist A (endOf s r₁) r₂ ∧ Hist A (endOf (endOf s r₁) r₂) r₃ := by
  rw [hist_append_iff A (r₁ ++ r₂) r₃ s, hist_append_iff A r₁ r₂ s, endOf_append]
  simp only [and_assoc]

theorem hist_assoc (A : RMoore X Y) (s : A.S) (r₁ r₂ r₃ : List (X × A.S)) :
    Hist A s ((r₁ ++ r₂) ++ r₃) ↔ Hist A s (r₁ ++ (r₂ ++ r₃)) := by
  rw [List.append_assoc]

/-- Invariant propagation: an invariant preserved by admissible steps holds at every visited state of
a history that starts inside it. -/
theorem hist_inv {A : RMoore X Y} (Inv : A.S → Prop)
    (hstep : ∀ s x s', A.adm s → A.step s x s' → A.adm s' → Inv s → Inv s') :
    ∀ (r : List (X × A.S)) (s : A.S), Hist A s r → Inv s → ∀ t ∈ visited s r, Inv t
  | [], s, _, hi, t, ht => by
      simp only [visited, List.map_nil, List.mem_singleton] at ht
      subst ht; exact hi
  | (x, s') :: r, s, h, hi, t, ht => by
      obtain ⟨hs, hst, hr⟩ := (hist_cons A s x s' r).1 h
      simp only [visited, List.map_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hi
      · exact hist_inv Inv hstep r s' hr (hstep s x s' hs hst (hist_adm_start hr) hi) t
          (by simpa [visited] using ht)

/-- `Reach` extended along a history. -/
theorem reach_hist_extend {A : RMoore X Y} {I : A.S → Prop} :
    ∀ (r : List (X × A.S)) (s : A.S), Reach A I s → Hist A s r → Reach A I (endOf s r)
  | [], s, hs, _ => hs
  | (x, s') :: r, s, hs, h => by
      obtain ⟨-, hst, hr⟩ := (hist_cons A s x s' r).1 h
      exact reach_hist_extend r s' (Reach.step x hs hst (hist_adm_start hr)) hr

theorem reach_of_hist {A : RMoore X Y} {I : A.S → Prop} {s : A.S} {r : List (X × A.S)}
    (hi : I s) (h : Hist A s r) : Reach A I (endOf s r) :=
  reach_hist_extend r s (Reach.init hi (hist_adm_start h)) h

theorem hist_of_reach {A : RMoore X Y} {I : A.S → Prop} {t : A.S} (h : Reach A I t) :
    ∃ s r, I s ∧ Hist A s r ∧ endOf s r = t := by
  induction h with
  | init hi ha => exact ⟨_, [], hi, ha, rfl⟩
  | @step s s' x _ hst ha' ih =>
      obtain ⟨s₀, r, hi, hh, he⟩ := ih
      refine ⟨s₀, r ++ [(x, s')], hi, ?_, ?_⟩
      · have hs : A.adm s := he ▸ hist_adm_end r s₀ hh
        exact hist_join hh he ((hist_cons A s x s' []).2 ⟨hs, hst, ha'⟩)
      · rw [endOf_append, he]; rfl

/-- **`Reach` is the end of a history from an initial state.** -/
theorem reach_iff_hist (A : RMoore X Y) (I : A.S → Prop) (t : A.S) :
    Reach A I t ↔ ∃ s r, I s ∧ Hist A s r ∧ endOf s r = t :=
  ⟨hist_of_reach, fun ⟨s, r, hi, h, he⟩ => he ▸ reach_of_hist hi h⟩

/-! ## Forgetting labels: the unlabelled edge relation and Cascade routes -/

/-- The unlabelled admissible edge relation: some input steps between admissible states. -/
def edge (A : RMoore X Y) (s s' : A.S) : Prop :=
  A.adm s ∧ ∃ x, A.step s x s' ∧ A.adm s'

/-- A history forgets to a route (`List.IsChain`) of the edge relation (its list of visited states). -/
theorem route_of_hist {A : RMoore X Y} :
    ∀ (r : List (X × A.S)) (s : A.S), Hist A s r →
      List.IsChain (edge A) (visited s r)
  | [], s, _ => List.isChain_singleton s
  | (x, s') :: r, s, h => by
      obtain ⟨hs, hst, hr⟩ := (hist_cons A s x s' r).1 h
      have ih := route_of_hist r s' hr
      show List.IsChain (edge A) (s :: s' :: r.map Prod.snd)
      exact .cons_cons ⟨hs, x, hst, hist_adm_start hr⟩ ih

/-- **Route recovery.**  Every route of the edge relation from an admissible start is the list of
visited states of a history; the inputs are recovered existentially (a route keeps no labels). -/
theorem hist_of_route {A : RMoore X Y} :
    ∀ (ts : List A.S) (s : A.S), A.adm s → List.IsChain (edge A) (s :: ts) →
      ∃ r : List (X × A.S), Hist A s r ∧ r.map Prod.snd = ts
  | [], s, hs, _ => ⟨[], hs, rfl⟩
  | t :: ts, s, hs, hr => by
      simp only [List.isChain_cons_cons] at hr
      obtain ⟨⟨-, x, hst, hat⟩, hrest⟩ := hr
      obtain ⟨r, hr', hmap⟩ := hist_of_route ts t hat hrest
      refine ⟨(x, t) :: r, (hist_cons A s x t r).2 ⟨hs, hst, hr'⟩, ?_⟩
      simp [hmap]

/-- `CoupledFormation.admRel` on admissible subtypes is the edge relation. -/
theorem admRel_iff_edge (A : RMoore X Y) (a b : {s : A.S // A.adm s}) :
    CoupledFormation.admRel A a b ↔ edge A a.1 b.1 :=
  ⟨fun ⟨x, h⟩ => ⟨a.2, x, h, b.2⟩, fun ⟨_, x, h, _⟩ => ⟨x, h⟩⟩

/-- **Exact bridge to the existing route-lifting vocabulary.**  A list of admissible states is a Cascade
route (`List.IsChain`) of `CoupledFormation.admRel` iff the list of underlying states is a route of `edge`. -/
theorem isRoute_admRel_iff (A : RMoore X Y) :
    ∀ l : List {s : A.S // A.adm s},
      List.IsChain (CoupledFormation.admRel A) l ↔
        List.IsChain (edge A) (l.map Subtype.val)
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
      have ih := isRoute_admRel_iff A (b :: t)
      simp only [List.map_cons] at ih ⊢
      simp only [List.isChain_cons_cons]
      rw [ih, admRel_iff_edge]

/-! ## Projection (`Sim`) and chosen-start lifting (`Back`) along histories -/

/-- **Forward projection.**  A simulation carries a history to a history of the target, retaining at each
step the translated input `hx s x` at the source state `s`. -/
theorem sim_hist {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    {g : Y → Y'} (h : Sim A B f hx g) :
    ∀ (r : List (X × A.S)) (s : A.S), Hist A s r → Hist B (f s) (simSteps f hx s r)
  | [], s, hr => h.1 s hr
  | (x, s') :: r, s, hr => by
      obtain ⟨hs, hst, hr'⟩ := (hist_cons A s x s' r).1 hr
      rw [simSteps_cons, hist_cons]
      exact ⟨h.1 s hs, h.2.1 s x s' hs hst (hist_adm_start hr'), sim_hist h r s' hr'⟩

/-- **Chosen-start lifting along histories.**  Under `Back`, a supplied target history from the image of
ANY admissible source start `s` lifts to a source history from that same `s`, whose image (translated
inputs at the source states, and states reached) is exactly the supplied target history.  The source
inputs are *chosen*: they are only constrained to translate to the target's. -/
theorem back_hist {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    (hb : Back A B f hx) :
    ∀ (r' : List (X' × B.S)) (s : A.S), A.adm s → Hist B (f s) r' →
      ∃ r : List (X × A.S), Hist A s r ∧ simSteps f hx s r = r'
  | [], s, hs, _ => ⟨[], hs, rfl⟩
  | (y, t) :: r', s, hs, h => by
      obtain ⟨-, hst, hrest⟩ := (hist_cons B (f s) y t r').1 h
      obtain ⟨x, s'', hxy, hA, has'', hft⟩ := hb s hs y t hst (hist_adm_start hrest)
      subst hft
      obtain ⟨r, hr, hsim⟩ := back_hist hb r' s'' has'' hrest
      refine ⟨(x, s'') :: r, (hist_cons A s x s'' r).2 ⟨hs, hA, hr⟩, ?_⟩
      rw [simSteps_cons, hsim, hxy]

/-- A bisimulation: target histories from the image of an admissible source start are exactly the
images of source histories from that start. -/
theorem bisim_hist_iff {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    {g : Y → Y'} (hb : Bisim A B f hx g) {s : A.S} (hs : A.adm s) (r' : List (X' × B.S)) :
    Hist B (f s) r' ↔ ∃ r, Hist A s r ∧ simSteps f hx s r = r' :=
  ⟨back_hist hb.2 r' s hs, fun ⟨r, hr, e⟩ => e ▸ sim_hist hb.1 r s hr⟩

/-! ### Readouts and mapped questions -/

/-- The readouts along a history (start included). -/
def readouts (A : RMoore X Y) (s : A.S) (r : List (X × A.S)) : List Y :=
  (visited s r).map A.out

/-- Along the image history the target's readouts are the mapped source readouts. -/
theorem sim_readouts {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    {g : Y → Y'} (h : Sim A B f hx g) {s : A.S} {r : List (X × A.S)} (hr : Hist A s r) :
    (readouts A s r).map g = readouts B (f s) (simSteps f hx s r) := by
  unfold readouts
  rw [simSteps_visited, List.map_map, List.map_map]
  apply List.map_congr_left
  intro t ht
  exact h.2.2 t (hist_adm_visited r s hr t ht)

/-- **Stepwise question guarantee** (at the actual mapped scope of `Sim`): at every visited state a
question `q` on target readouts has the same answer on the mapped source readout as on the target
readout of the image state. -/
theorem sim_question {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    {g : Y → Y'} (h : Sim A B f hx g) (q : Y' → Prop) {s : A.S} {r : List (X × A.S)}
    (hr : Hist A s r) : ∀ t ∈ visited s r, (q (g (A.out t)) ↔ q (B.out (f t))) := by
  intro t ht
  rw [h.2.2 t (hist_adm_visited r s hr t ht)]

/-- The endpoint instance: the end of the image history is the image of the end. -/
theorem sim_question_end {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} {g : Y → Y'} (h : Sim A B f hx g) (q : Y' → Prop) {s : A.S}
    {r : List (X × A.S)} (hr : Hist A s r) :
    (q (g (A.out (endOf s r))) ↔ q (B.out (endOf (f s) (simSteps f hx s r)))) := by
  rw [simSteps_end, h.2.2 _ (hist_adm_end r s hr)]

/-- **Boolean guarantee along a bisimulation.**  For any Boolean question `q` on target readouts and any
target history from the image of an admissible source start, a source history from that start with the
same image exists, and the stepwise answers of `q` along the target history are the stepwise answers of
`q ∘ g` along the source history. -/
theorem bisim_question {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    {g : Y → Y'} (hb : Bisim A B f hx g) {s : A.S} (hs : A.adm s) {r' : List (X' × B.S)}
    (h' : Hist B (f s) r') (q : Y' → Bool) :
    ∃ r, Hist A s r ∧ simSteps f hx s r = r' ∧
      (readouts B (f s) r').map q = (readouts A s r).map (q ∘ g) := by
  obtain ⟨r, hr, e⟩ := back_hist hb.2 r' s hs h'
  refine ⟨r, hr, e, ?_⟩
  rw [← e, ← sim_readouts hb.1 hr, List.map_map]

/-- **Route lifting with the inputs retained.**  Under a bisimulation, every target history from the image
of an admissible source start lifts to a source history whose forgotten route is a route (`List.IsChain`) of the
source edge relation mapping onto the target's visited states.  The conclusion of `RoutesLift`, plus
the retained inputs (`simSteps f hx s r = r'`). -/
theorem bisim_route_lift {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} {hx : A.S → X → X'}
    {g : Y → Y'} (hb : Bisim A B f hx g) {s : A.S} (hs : A.adm s) {r' : List (X' × B.S)}
    (h' : Hist B (f s) r') :
    ∃ r, Hist A s r ∧ simSteps f hx s r = r' ∧
      List.IsChain (edge A) (visited s r) ∧
      (visited s r).map f = visited (f s) r' := by
  obtain ⟨r, hr, e⟩ := back_hist hb.2 r' s hs h'
  refine ⟨r, hr, e, route_of_hist r s hr, ?_⟩
  rw [← e, simSteps_visited]

/-! ### The labelwise backward condition and the prescribed-word guarantee -/

/-- **Labelwise backward condition.**  For *every source input* `x` at an admissible source state, every
admissible target step from the image on the translated label `hx s x` is the image of a source step on
that same `x`.  (Ordinary `Back` only asks that *some* source input translating to the target's exists.) -/
def LabelBack (A : RMoore X Y) (B : RMoore X' Y') (f : A.S → B.S) (hx : A.S → X → X') : Prop :=
  ∀ s, A.adm s → ∀ x t, B.step (f s) (hx s x) t → B.adm t →
    ∃ s', A.step s x s' ∧ A.adm s' ∧ f s' = t

/-- **Prescribed source word (restricted formulation: state-independent translation `h`).**  Under
`LabelBack`, for every admissible source start `s`, every source word `w`, and every target history from
`f s` whose word is `w.map h`, there is a source history from `s` over *exactly* `w` whose image is that
target history. -/
theorem labelBack_word {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S} (h : X → X')
    (hl : LabelBack A B f (fun _ => h)) :
    ∀ (w : List X) (s : A.S), A.adm s → ∀ r' : List (X' × B.S), Hist B (f s) r' →
      word r' = w.map h →
      ∃ r : List (X × A.S), Hist A s r ∧ word r = w ∧ simSteps f (fun _ => h) s r = r'
  | [], s, hs, r', _, hw => by
      have : r' = [] := by simpa [word] using hw
      subst this
      exact ⟨[], hs, rfl, rfl⟩
  | x :: w, s, hs, r', hr', hw => by
      cases r' with
      | nil => simp [word] at hw
      | cons c r'' =>
          obtain ⟨y, t⟩ := c
          obtain ⟨-, hst, hrest⟩ := (hist_cons B (f s) y t r'').1 hr'
          simp only [word, List.map_cons, List.cons.injEq] at hw
          obtain ⟨hy, hw'⟩ := hw
          subst hy
          obtain ⟨s', hA, has', hft⟩ := hl s hs x t hst (hist_adm_start hrest)
          subst hft
          obtain ⟨r, hr, hw2, hsim⟩ := labelBack_word h hl w s' has' r'' hrest hw'
          refine ⟨(x, s') :: r, (hist_cons A s x s' r).2 ⟨hs, hA, hr⟩, ?_, ?_⟩
          · simpa [word] using congrArg (x :: ·) hw2
          · rw [simSteps_cons, hsim]

/-- `LabelBack` plus translation-surjectivity on the target's admissible steps is ordinary `Back`. -/
theorem back_of_labelBack {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} (hl : LabelBack A B f hx)
    (hsurj : ∀ s, A.adm s → ∀ y t, B.step (f s) y t → B.adm t → ∃ x, hx s x = y) :
    Back A B f hx := by
  intro s hs y t hst ht
  obtain ⟨x, rfl⟩ := hsurj s hs y t hst ht
  obtain ⟨s', h1, h2, h3⟩ := hl s hs x t hst ht
  exact ⟨x, s', rfl, h1, h2, h3⟩

/-! ### A compact finite counterexample: `Bisim` does not reproduce a prescribed source word -/

/-- Source gate: a step is possible only on the input `true`. -/
abbrev gateA : RMoore Bool Unit where
  S := Unit
  adm := fun _ => True
  step := fun _ x _ => x = true
  out := fun _ => ()

/-- Target: one state, one input, always steps. -/
abbrev gateB : RMoore Unit Unit where
  S := Unit
  adm := fun _ => True
  step := fun _ _ _ => True
  out := fun _ => ()

/-- The gate is bisimilar to the trivial target (the input translation forgets the source input). -/
theorem gate_bisim :
    Bisim gateA gateB (fun _ => ()) (fun _ _ => ()) (fun _ => ()) := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ => rfl⟩, ?_⟩
  intro s _ y t _ _
  exact ⟨true, (), rfl, rfl, trivial, rfl⟩

/-- **Forgetting inputs / ordinary `Back` does not give the prescribed-word guarantee.**  The target
history on the translated word of `[false]` exists, and by `gate_bisim` it lifts to a source history
(over the chosen word `[true]`), but there is no source history over the prescribed word `[false]`.
Consequently `LabelBack` fails here, as it must. -/
theorem gate_bisim_not_fixed_word :
    Bisim gateA gateB (fun _ => ()) (fun _ _ => ()) (fun _ => ()) ∧
    (∃ r' : List (Unit × Unit), Hist gateB () r' ∧ word r' = [false].map (fun _ => ())) ∧
    (¬ ∃ r : List (Bool × Unit), Hist gateA () r ∧ word r = [false]) ∧
    ¬ LabelBack gateA gateB (fun _ => ()) (fun _ _ => ()) := by
  refine ⟨gate_bisim, ⟨[((), ())], (hist_cons gateB () () () []).2 ⟨trivial, trivial, trivial⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨r, hr, hw⟩
    cases r with
    | nil => simp [word] at hw
    | cons c r =>
        obtain ⟨x, s'⟩ := c
        have h1 : gateA.step () x s' := ((hist_cons gateA () x s' r).1 hr).2.1
        simp only [word, List.map_cons, List.cons.injEq] at hw
        have hx : x = false := hw.1
        have h2 : x = true := h1
        rw [hx] at h2
        exact absurd h2 (by decide)
  · intro hl
    obtain ⟨s', h1, -, -⟩ := hl () trivial false () trivial trivial
    have h2 : false = true := h1
    exact absurd h2 (by decide)

/-- Converse direction: `LabelBack` does not give `Back` without translation-surjectivity.  The target
has an input (`false`) outside the image of the translation. -/
abbrev oneA : RMoore Unit Unit where
  S := Unit
  adm := fun _ => True
  step := fun _ _ _ => True
  out := fun _ => ()

abbrev twoB : RMoore Bool Unit where
  S := Unit
  adm := fun _ => True
  step := fun _ _ _ => True
  out := fun _ => ()

theorem labelBack_not_back :
    LabelBack oneA twoB (fun _ => ()) (fun _ _ => true) ∧
    ¬ Back oneA twoB (fun _ => ()) (fun _ _ => true) := by
  constructor
  · intro s _ x t _ _
    exact ⟨(), trivial, trivial, rfl⟩
  · intro hb
    obtain ⟨x, s', hxy, -⟩ := hb () trivial false () trivial trivial
    have h2 : true = false := hxy
    exact absurd h2 (by decide)

end Histories

end RMoore

/-! ## Histories of a coupled account are chains of valid presents -/

namespace CoupledFormation

open ASIMath.RMoore

section Chains
variable {X₁ X₂ Y₁ Y₂ : Type} (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
  (R : A.S → B.S → Prop)

theorem edge_couple (s s' : A.S × B.S) :
    RMoore.edge (RMoore.couple A B R) s s' ↔ Edge A B R s s' := Iff.rfl

/-- The formed presents retained by a history of the coupled account: for each step, the present with
its pre-state, input and response. -/
def presents : A.S × B.S → List ((X₁ × X₂) × (A.S × B.S)) → List (OPres (whole A B R))
  | _, [] => []
  | s, (x, s') :: r => present A B R s x s' :: presents s' r

/-- Consecutive presents are linked: the second's borne condition is the first's response. -/
def Linked : List (OPres (whole A B R)) → Prop
  | p :: q :: l => q.a = p.r ∧ Linked (q :: l)
  | _ => True

/-- A chain of valid presents, linked through shared intermediate conditions. -/
def Chain (l : List (OPres (whole A B R))) : Prop :=
  (∀ p ∈ l, p.Valid) ∧ Linked A B R l

theorem presents_linked : ∀ (r : List ((X₁ × X₂) × (A.S × B.S))) (s : A.S × B.S),
    Linked A B R (presents A B R s r)
  | [], _ => trivial
  | (x, s') :: r, s => by
      cases r with
      | nil => trivial
      | cons c r' =>
          obtain ⟨y, s''⟩ := c
          exact And.intro rfl (presents_linked ((y, s'') :: r') s')

theorem presents_inputs : ∀ (r : List ((X₁ × X₂) × (A.S × B.S))) (s : A.S × B.S),
    (presents A B R s r).map OPres.x = word r
  | [], _ => rfl
  | (x, s') :: r, s => by
      simp only [presents, List.map_cons, word]
      exact congrArg (x :: ·) (presents_inputs r s')

theorem presents_next : ∀ (r : List ((X₁ × X₂) × (A.S × B.S))) (s : A.S × B.S),
    (presents A B R s r).map (OPres.next A B R) = r.map Prod.snd
  | [], _ => rfl
  | (x, s') :: r, s => by
      simp only [presents, List.map_cons]
      exact congrArg (s' :: ·) (presents_next r s')

theorem presents_pre : ∀ (r : List ((X₁ × X₂) × (A.S × B.S))) (s : A.S × B.S),
    (presents A B R s r).map (OPres.state A B R) = pre s r
  | [], _ => rfl
  | (x, s') :: r, s => by
      simp only [presents, List.map_cons, pre]
      exact congrArg (s :: ·) (presents_pre r s')

/-- **Histories of `RMoore.couple A B R` are exactly admissible starts with chains of valid presents.** -/
theorem hist_couple_iff :
    ∀ (r : List ((X₁ × X₂) × (A.S × B.S))) (s : A.S × B.S),
      Hist (RMoore.couple A B R) s r ↔
        (RMoore.couple A B R).adm s ∧ (∀ p ∈ presents A B R s r, p.Valid)
  | [], s => by
      constructor
      · intro h; exact ⟨h, by simp [presents]⟩
      · intro h; exact h.1
  | (x, s') :: r, s => by
      have ih := hist_couple_iff r s'
      have hv := valid_iff A B R s x s'
      simp only [presents, List.mem_cons, forall_eq_or_imp, hist_cons]
      constructor
      · rintro ⟨hs, hst, hr⟩
        have h2 := ih.1 hr
        exact ⟨hs, hv.2 ⟨hs, hst, h2.1⟩, h2.2⟩
      · rintro ⟨hs, hp, hr⟩
        obtain ⟨-, hst, hs'⟩ := hv.1 hp
        exact ⟨hs, hst, ih.2 ⟨hs', hr⟩⟩

/-- **The chain form.**  A history of the coupled account is an admissible start with a `Chain` of valid
presents (the linking is automatic by construction: `presents_linked`). -/
theorem hist_couple_chain (r : List ((X₁ × X₂) × (A.S × B.S))) (s : A.S × B.S) :
    Hist (RMoore.couple A B R) s r ↔
      (RMoore.couple A B R).adm s ∧ Chain A B R (presents A B R s r) := by
  rw [hist_couple_iff]
  exact ⟨fun ⟨h, hv⟩ => ⟨h, hv, presents_linked A B R r s⟩, fun ⟨h, hv, _⟩ => ⟨h, hv⟩⟩

/-- **Converse.**  Every nonempty chain of valid presents is the list of presents of a history of the
coupled account starting at the first present's borne condition, with the retained inputs. -/
theorem exists_hist_of_chain :
    ∀ (l : List (OPres (whole A B R))) (p : OPres (whole A B R)), Chain A B R (p :: l) →
      ∃ r, Hist (RMoore.couple A B R) (OPres.state A B R p) r ∧
        presents A B R (OPres.state A B R p) r = p :: l
  | [], p, hc => by
      have hv : p.Valid := hc.1 p (List.mem_singleton_self p)
      have hp := present_of_valid A B R p hv
      have hv' : (present A B R (OPres.state A B R p) p.x (OPres.next A B R p)).Valid := by
        rw [← hp]; exact hv
      obtain ⟨h1, h2, h3⟩ := (valid_iff A B R _ _ _).1 hv'
      refine ⟨[(p.x, OPres.next A B R p)], (hist_cons _ _ _ _ _).2 ⟨h1, h2, h3⟩, ?_⟩
      simp only [presents]
      rw [← hp]
  | q :: l', p, hc => by
      have hvall := hc.1
      obtain ⟨hlink, hrest⟩ := hc.2
      have hp : p.Valid := hvall p (List.mem_cons_self ..)
      have hq : (∀ z ∈ q :: l', z.Valid) :=
        fun z hz => hvall z (List.mem_cons_of_mem _ hz)
      obtain ⟨r', hr', hpres⟩ := exists_hist_of_chain l' q ⟨hq, hrest⟩
      have hpp := present_of_valid A B R p hp
      have hv' : (present A B R (OPres.state A B R p) p.x (OPres.next A B R p)).Valid := by
        rw [← hpp]; exact hp
      obtain ⟨h1, h2, h3⟩ := (valid_iff A B R _ _ _).1 hv'
      have hst : OPres.state A B R q = OPres.next A B R p := by
        simp [OPres.state, OPres.next, hlink]
      rw [hst] at hr' hpres
      refine ⟨(p.x, OPres.next A B R p) :: r', (hist_cons _ _ _ _ _).2 ⟨h1, h2, hr'⟩, ?_⟩
      simp only [presents]
      rw [hpres, ← hpp]

/-- **One-step histories are formation.**  A one-step history from `s` on input `x` exists iff a present is
formed at `x` over the borne states `s` (`PresentConfig.Formed`): a zero-step history (mere admissibility)
does not give it. -/
theorem hist_one_iff_formed (s : A.S × B.S) (x : X₁ × X₂) :
    (∃ s', Hist (RMoore.couple A B R) s [(x, s')]) ↔
      PresentConfig.Formed (W := whole A B R) x () (asg A B s) := by
  rw [formed_iff_hasSucc]
  constructor
  · rintro ⟨s', h⟩
    obtain ⟨hs, hst, hs'⟩ := (hist_cons _ s x s' []).1 h
    exact ⟨hs, s', hst, hs'⟩
  · rintro ⟨hs, s', hst, hs'⟩
    exact ⟨s', (hist_cons _ s x s' []).2 ⟨hs, hst, hs'⟩⟩

/-- **An admissible start with a zero-step history need not have any one-step history.**  The actual
deadlock witness of `RMoore` (`actA`, `inertB`, `forbidExt`): the zero-step history at `(false, ())` is
valid, and on the input `(true, ())` no one-step history exists, because no present is formed. -/
theorem zero_step_not_formed :
    Hist (RMoore.couple RMoore.actA RMoore.inertB RMoore.forbidExt) (false, ()) [] ∧
    ∀ s', ¬ Hist (RMoore.couple RMoore.actA RMoore.inertB RMoore.forbidExt) (false, ())
      [((true, ()), s')] := by
  obtain ⟨h0, h1⟩ := no_formed_present_of_deadlock
  refine ⟨h0, fun s' h => h1 s' ?_⟩
  obtain ⟨hs, hst, hs'⟩ := (hist_cons _ _ _ _ _).1 h
  exact (valid_iff _ _ _ _ _ _).2 ⟨hs, hst, hs'⟩

end Chains

end CoupledFormation

end ASIMath
