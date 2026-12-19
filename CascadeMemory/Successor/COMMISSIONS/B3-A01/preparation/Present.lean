import BookI.Families
import Cascade.Sufficiency
import Organization.Occurrence
import Pinned.BookIIIPreparation.BookIII.Furnace.Orders
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# BookIII.State.Present — from an organization to a present: the opening hypotheses, tested

The Owner's queue items 36 and 38–42 propose a layer of candidate states beside candidate bearers.  Nothing
here defines "state".  Each section tests one hypothesis with the current definitions and says what it needs.

1. **A degree of freedom beyond the organization (item 36).**  `FreeBeyond Γ org q`: two admissible presents
   with the same organization answer `q` differently.  It is exactly "`q` does not factor through the
   organization on the family" (`freeBeyond_iff_not_suffOn`) and "underdetermined on an organizational fibre"
   (`freeBeyond_iff_fibre`).  It is a property of the family and the question, not of every whole
   (`not_freeBeyond_of_injOn`); the weakest added variable for a question is that question's own value on each
   organizational fibre (`pair_suff_self`, `refines_of_pair_suff`).
2. **Two constructions of an operable link.**  A present as an organization at a time (its effective relation)
   against a present as a fixed organization with a mode.  They agree on every question about what is
   connected now (`route_question_factors`) and separate on what the arrangement equips
   (`equipped_not_recoverable`); same organization, different route (`same_org_different_route`).
3. **Recurrence (item 39).**  A return `A → B → A` in a time-indexed sequence is two occurrences
   (`return_is_two_occurrences`); it forces repetition only under a stationary deterministic law on full
   presents (`periodic_of_return`), not under a relation (`return_without_repetition`) and not for a return of
   an observation class (`class_return_without_repetition`).
4. **Candidate bearers and candidate states are jointly restricted (items 38, 42).**
   `bearer_state_not_product`: a family supporting (A, wet) and (B, dry) supports neither crossed pairing.
5. **Ordered observations (item 41).**  `ordered_records_do_not_give_change`: "adjacent, then connected" leaves
   "did it change" open; `change_of_exclusion`: it is settled once the first record excludes connection.
6. **Occurrences without order.**  `Furnace.same_occurrences_different_order`: two step sequences with
   isomorphic occurrence structures over their endpoints (Book II §5's complete invariant) and a different
   first step.
7. **A whole description and its part states.**  `aggregate_leaves_parts_open`, `aggregate_with_law_determines`,
   `aggregate_unrealized`: an aggregate can have several compatible realizations, one under a further law, or
   none; membership supplies none of this.
-/

set_option autoImplicit false

namespace Cascade.State

open Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## 1. A degree of freedom beyond the organization -/

section Freedom
variable {M Org A : Type}

/-- **A degree of freedom beyond the organization**, for the question `q` on the family `Γ`: two admissible
presents with the same organization and different answers. -/
def FreeBeyond (Γ : Set M) (org : M → Org) (q : M → A) : Prop :=
  ∃ m ∈ Γ, ∃ m' ∈ Γ, org m = org m' ∧ q m ≠ q m'

/-- It is underdetermination on an organizational fibre. -/
theorem freeBeyond_iff_fibre {Γ : Set M} {org : M → Org} {q : M → A} :
    FreeBeyond Γ org q ↔ ∃ o, Field.Underdetermined (restrict Γ fun m => org m = o) q :=
  ⟨fun ⟨m, hm, m', hm', e, hne⟩ => ⟨org m, m, ⟨hm, rfl⟩, m', ⟨hm', e.symm⟩, hne⟩,
    fun ⟨_, m, hm, m', hm', hne⟩ => ⟨m, hm.1, m', hm'.1, hm.2.trans hm'.2.symm, hne⟩⟩

/-- **It is exactly the failure of the organization to answer the question** on the family. -/
theorem freeBeyond_iff_not_suffOn [Nonempty A] {Γ : Set M} {org : M → Org} {q : M → A} :
    FreeBeyond Γ org q ↔ ¬ ∃ q' : Org → A, SuffOn Γ q org q' := by
  classical
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩ ⟨q', hq⟩
    exact hne ((hq m hm).trans ((congrArg q' e).trans (hq m' hm').symm))
  · intro h
    by_contra hn
    refine h ⟨fun o => if ho : ∃ m ∈ Γ, org m = o then q ho.choose else Classical.arbitrary A, fun m hm => ?_⟩
    have ho : ∃ m' ∈ Γ, org m' = org m := ⟨m, hm, rfl⟩
    simp only [dif_pos ho]
    by_contra hne
    exact hn ⟨m, hm, ho.choose, ho.choose_spec.1, ho.choose_spec.2.symm, hne⟩

/-- **Not every whole has one.**  Where the organization separates the admissible presents, no question has a
degree of freedom beyond it. -/
theorem not_freeBeyond_of_injOn {Γ : Set M} {org : M → Org} (hinj : ∀ m ∈ Γ, ∀ m' ∈ Γ, org m = org m' → m = m')
    (q : M → A) : ¬ FreeBeyond Γ org q := fun ⟨m, hm, m', hm', e, hne⟩ => hne (congrArg q (hinj m hm m' hm' e))

/-- The organization together with the question's own value answers the question ... -/
theorem pair_suff_self (Γ : Set M) (org : M → Org) (q : M → A) :
    SuffOn Γ q (fun m => (org m, q m)) Prod.snd := fun _ _ => rfl

/-- ... **and it is the weakest such addition**: any variable `s` that, with the organization, answers `q`
separates presents of one organization at least as finely as `q` does. -/
theorem refines_of_pair_suff {S : Type} {Γ : Set M} {org : M → Org} {q : M → A} (s : M → S) (q' : Org × S → A)
    (h : SuffOn Γ q (fun m => (org m, s m)) q') {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ) (eo : org m = org m')
    (es : s m = s m') : q m = q m' := by
  rw [h m hm, h m' hm']
  show q' (org m, s m) = q' (org m', s m')
  rw [eo, es]

end Freedom

/-! ## 2. Two constructions of an operable link -/

section Operable
variable {N : Type}

/-- What an arrangement equips: the links that can carry. -/
structure Equipped (N : Type) where
  link : N → N → Prop

/-- A present on the second construction: a fixed arrangement and which of its links are exercised. -/
structure Present (N : Type) where
  org : Equipped N
  mode : N → N → Bool

/-- The first construction's present: the relation in effect, an organization at a time. -/
def effective (p : Present N) : N → N → Prop := fun a b => p.org.link a b ∧ p.mode a b = true

/-- A question about what is connected now. -/
def connected (R : N → N → Prop) (a b : N) : Prop := Relation.ReflTransGen R a b

/-- **The two constructions agree on what is connected now**: any such question is read off the effective
relation, on every family of presents. -/
theorem route_question_factors (Γ : Set (Present N)) (a b : N) :
    Field Γ (fun p => connected (effective p) a b) = Field (effective '' Γ) (fun R => connected R a b) :=
  field_view (α := effective) (q' := fun R => connected R a b) fun _ _ => rfl

/-- A closed valve between `0` and `1`. -/
def closedValve : Present (Fin 2) := ⟨⟨fun a b => a = 0 ∧ b = 1⟩, fun _ _ => false⟩
/-- The same valve, open. -/
def openValve : Present (Fin 2) := ⟨⟨fun a b => a = 0 ∧ b = 1⟩, fun _ _ => true⟩
/-- No link at all. -/
def noLink : Present (Fin 2) := ⟨⟨fun _ _ => False⟩, fun _ _ => true⟩

/-- **Same organization, different route.**  The closed and the open valve have the same equipped links, and
"`0` is connected to `1`" holds of one and not of the other: a degree of freedom beyond the organization. -/
theorem same_org_different_route :
    closedValve.org = openValve.org ∧ connected (effective openValve) 0 1 ∧
      ¬ connected (effective closedValve) 0 1 := by
  refine ⟨rfl, Relation.ReflTransGen.single ⟨⟨rfl, rfl⟩, rfl⟩, fun h => ?_⟩
  rcases Relation.ReflTransGen.cases_head h with e | ⟨c, hc, -⟩
  · exact absurd e (by decide)
  · exact Bool.noConfusion hc.2

theorem valve_freeBeyond :
    FreeBeyond (Set.univ : Set (Present (Fin 2))) (fun p => p.org) (fun p => connected (effective p) 0 1) :=
  ⟨openValve, trivial, closedValve, trivial, rfl, fun e =>
    same_org_different_route.2.2
      ((show connected (effective openValve) 0 1 = connected (effective closedValve) 0 1 from e) ▸
        same_org_different_route.2.1)⟩

/-- **What the arrangement equips is not recoverable from the relation in effect.**  A closed valve and no
link at all have the same effective relation; one is equipped to connect and the other is not.  So the first
construction answers "what is connected now" and cannot answer "what could be operated". -/
theorem equipped_not_recoverable :
    effective closedValve = effective noLink ∧ closedValve.org.link 0 1 ∧ ¬ noLink.org.link 0 1 := by
  refine ⟨?_, ⟨rfl, rfl⟩, fun h => h⟩
  funext a b
  exact propext ⟨fun h => Bool.noConfusion h.2, fun h => h.1.elim⟩

end Operable

/-! ## 3. Recurrence -/

section Recurrence
variable {S : Type}

/-- A return to a present is two occurrences: the stages stay distinct. -/
theorem return_is_two_occurrences (σ : Nat → S) (_ : σ 0 = σ 2) : ((0 : Nat), σ 0) ≠ (2, σ 2) :=
  fun e => absurd (Prod.mk.inj e).1 (by decide)

/-- **Under a stationary deterministic law on full presents, one return forces repetition.** -/
theorem periodic_of_return (next : S → S) (σ : Nat → S) (hσ : ∀ n, σ (n + 1) = next (σ n)) {k p : Nat}
    (hret : σ (k + p) = σ k) : ∀ n, σ (k + n + p) = σ (k + n) := by
  intro n
  induction n with
  | zero => exact hret
  | succ n ih =>
    have e : k + (n + 1) + p = (k + n + p) + 1 := by omega
    rw [e, hσ, ih, ← hσ]
    rfl

/-- Without determinism a return forces nothing: `A → B → A → C` obeys the relation "any step". -/
theorem return_without_repetition :
    ∃ σ : Nat → Fin 3, σ 0 = σ 2 ∧ σ 1 ≠ σ 3 :=
  ⟨fun n => if n = 1 then 1 else if n = 3 then 2 else 0, rfl, by decide⟩

/-- **A return of an observation class is not a return of the present**, and forces nothing even under a
deterministic law: the counter `0, 1, 2, 3, …` read modulo `2` returns at once and never repeats. -/
theorem class_return_without_repetition :
    ∃ (next : Nat → Nat) (σ : Nat → Nat) (obs : Nat → Bool),
      (∀ n, σ (n + 1) = next (σ n)) ∧ obs (σ 0) = obs (σ 2) ∧ ∀ n m, σ n = σ m → n = m :=
  ⟨Nat.succ, id, fun n => n % 2 == 0, fun _ => rfl, rfl, fun _ _ e => e⟩

end Recurrence

/-! ## 4. Candidate bearers and candidate states -/

/-- Two candidate bearers. -/
inductive Bearer | A | B
  deriving DecidableEq

/-- Two candidate states. -/
inductive Wet | wet | dry
  deriving DecidableEq

/-- A record supporting (A, wet) and (B, dry). -/
def supported : Set (Bearer × Wet) := {(Bearer.A, Wet.wet), (Bearer.B, Wet.dry)}

/-- **Candidate bearers and candidate states are not two independent candidate sets.**  The family supports
both bearers and both states, and neither crossed pairing: the candidate layer is a joint relation. -/
theorem bearer_state_not_product :
    Field supported Prod.fst = Set.univ ∧ Field supported Prod.snd = Set.univ ∧
      (Bearer.A, Wet.dry) ∉ Field supported id ∧ (Bearer.B, Wet.wet) ∉ Field supported id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext b
    simp only [Set.mem_univ, iff_true]
    cases b
    · exact ⟨(Bearer.A, Wet.wet), Or.inl rfl, rfl⟩
    · exact ⟨(Bearer.B, Wet.dry), Or.inr rfl, rfl⟩
  · ext w
    simp only [Set.mem_univ, iff_true]
    cases w
    · exact ⟨(Bearer.A, Wet.wet), Or.inl rfl, rfl⟩
    · exact ⟨(Bearer.B, Wet.dry), Or.inr rfl, rfl⟩
  · rintro ⟨p, hp, e⟩
    rcases hp with rfl | rfl <;> cases e
  · rintro ⟨p, hp, e⟩
    rcases hp with rfl | rfl <;> cases e

/-! ## 5. Ordered observations -/

/-- Two stages of one operable link: whether it is exercised at the earlier and at the later observation. -/
abbrev TwoStages := Bool × Bool

/-- The ordered records "adjacent at the first observation, connected at the second": adjacency is the
equipped link, which both stages have, so the records constrain only the later stage. -/
def adjacentThenConnected : Set TwoStages := {s | s.2 = true}

/-- Did the relational fact change between the observations? -/
def changed (s : TwoStages) : Bool := s.1 != s.2

/-- **Ordering two records does not establish a change.**  "Adjacent, then connected" is compatible with a link
that was connected all along and with one that became connected. -/
theorem ordered_records_do_not_give_change : Field adjacentThenConnected changed = {true, false} := by
  ext b
  constructor
  · intro _; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨(false, true), rfl, rfl⟩
    · exact ⟨(true, true), rfl, rfl⟩

/-- **It is settled once the first record excludes connection.** -/
theorem change_of_exclusion :
    Field (restrict adjacentThenConnected fun s => s.1 = false) changed = {true} := by
  refine Field.determined_iff.1 ⟨⟨(false, true), rfl, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨hb, ha⟩
  simp only at ha hb
  subst ha
  subst hb
  rfl

/-! ## 7. A whole description and its part states -/

/-- Presents of a two-leg junction: the flow in each leg, `0`, `1` or `2`. -/
abbrev TwoLegs := Fin 3 × Fin 3

/-- The whole-level description: the aggregate flow. -/
def aggregate (p : TwoLegs) : Nat := p.1.val + p.2.val

/-- **A whole description with several compatible realizations.**  Membership and connections are the same in
every present of the junction; the aggregate `2` is realized by three of the nine pairs of leg states, and the
first leg's state is not determined by it. -/
theorem aggregate_leaves_parts_open :
    Field (restrict (Set.univ : Set TwoLegs) fun p => aggregate p = 2) Prod.fst = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  fin_cases a
  · exact ⟨(0, 2), ⟨trivial, rfl⟩, rfl⟩
  · exact ⟨(1, 1), ⟨trivial, rfl⟩, rfl⟩
  · exact ⟨(2, 0), ⟨trivial, rfl⟩, rfl⟩

/-- **A formation law on the whole can determine the parts**: with the legs required equal, the aggregate `2`
has one realization. -/
theorem aggregate_with_law_determines :
    Field (restrict (restrict (Set.univ : Set TwoLegs) fun p => aggregate p = 2) fun p => p.1 = p.2) Prod.fst =
      {1} := by
  refine Field.determined_iff.1 ⟨⟨(1, 1), ⟨trivial, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨-, hagg⟩, heq⟩
  have heq' : a = b := heq
  subst heq'
  revert hagg
  fin_cases a <;> simp [aggregate]

/-- **Membership does not make a whole state**: a whole description can have no compatible realization at
all — no pair of leg states has aggregate `5`. -/
theorem aggregate_unrealized : restrict (Set.univ : Set TwoLegs) (fun p => aggregate p = 5) = ∅ := by
  ext ⟨a, b⟩
  simp only [restrict, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
  fin_cases a <;> fin_cases b <;> simp [aggregate]

/-! ## 6. Occurrences without order -/

namespace Furnace

open ASIInterp.Dynamics.Furnace Cascade.History.Furnace Organization.Occurrence

/-- `s0` with the blower off. -/
def sB : Pres := { s0 with blower := false }

/-- Release and restore the call, then switch the blower off and on. -/
def callFirst : List Op := [Op.callOff, Op.callOn, Op.blowerOff, Op.blowerOn]
/-- Switch the blower off and on, then release and restore the call. -/
def blowerFirst : List Op := [Op.blowerOff, Op.blowerOn, Op.callOff, Op.callOn]

/-- The occurrences of the first sequence from `s0`, by position, with their endpoints. -/
def endsCall : Fin 4 → Pres × Pres
  | 0 => (s0, ASIInterp.Dynamics14.Furnace.sQ)
  | 1 => (ASIInterp.Dynamics14.Furnace.sQ, s0)
  | 2 => (s0, sB)
  | 3 => (sB, s0)
/-- The occurrences of the second. -/
def endsBlower : Fin 4 → Pres × Pres
  | 0 => (s0, sB)
  | 1 => (sB, s0)
  | 2 => (s0, ASIInterp.Dynamics14.Furnace.sQ)
  | 3 => (ASIInterp.Dynamics14.Furnace.sQ, s0)

/-- **The same occurrences, a different order.**  Both sequences are lawful from `s0` and return to it; their
occurrence structures over endpoints are isomorphic (the same four steps between the same presents); and the
first step releases the call in one and not in the other.  An occurrence structure with endpoints does not
carry the order of its occurrences: that is an additional datum. -/
theorem same_occurrences_different_order :
    run callFirst s0 = some s0 ∧ run blowerFirst s0 = some s0 ∧ IsoOver endsCall endsBlower ∧
      (endsCall 0).2.call = false ∧ (endsBlower 0).2.call = true := by
  refine ⟨by decide, by decide,
    ⟨⟨fun i => i + 2, fun i => i + 2, fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩, ?_⟩,
    rfl, rfl⟩
  intro o
  fin_cases o <;> rfl

end Furnace

end Cascade.State
