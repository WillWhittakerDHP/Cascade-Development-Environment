import CascadeMemory.Family.Expansion.ConsequentialRefinement
import CascadeMemory.Observation.Necessity.NecessaryObservations
import Cascade.Support

/-!
# Menus of observations as premises, also where the menu leaves the question open

A menu of observations is a premise catalogue over the pairs of situations left confused: a set of observations excludes
them all exactly when it completes the reading (`completes_iff_excludes`).

Whatever the menu `C` leaves open about `q`, it settles two derived questions: which answers it leaves
(`answersLeft`), and which answer it settles, if any (`answerSettled`).  A subset of `C` settles the first exactly when
it leaves the same answers everywhere (`resolves_answersLeft_iff`), and the second exactly when it settles `q` at the
same situations (`resolves_answerSettled_iff`).  Settling the first settles the second
(`resolves_answerSettled_of_answersLeft`), and the two can make different observations relevant
(`Examples.DerivedQuestions.relevance_differs`).  Where the menu settles `q` both amount to `q`
(`answersLeft_of_resolves`).  When no set of observations settles `q`, the empty set can settle both
(`Examples.DerivedQuestions.unsettled`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Family Observation.Necessity
open Cascade.Family.Expansion.Refinement (Confused)

variable {M ι α A B : Type} {Γ : Set M} {obs : ι → M → α} {C J : Set ι} {q : M → A} {x : M}

theorem completes_iff_excludes {s : M → B} :
    Excludes {p : M × M | Confused Γ s q p.1 p.2} (fun i p => obs i p.1 = obs i p.2) (fun _ => ()) Set.univ J ↔
      Observation.Resolves Γ (fun m => (s m, viewOn obs J m)) q := by
  rw [Expansion.Refinement.resolves_pair_iff]
  exact ⟨fun h x y hc e => h (x, y) ⟨hc, fun i hi => congrFun e (⟨i, hi⟩ : J)⟩ trivial,
    fun h p hp _ => h p.1 p.2 hp.1 (funext fun i => hp.2 i i.2)⟩

theorem resolvesBy_iff_excludes : ResolvesBy Γ obs J q ↔ Excludes {p : M × M | Confused Γ (fun _ => ()) q p.1 p.2}
    (fun i p => obs i p.1 = obs i p.2) (fun _ => ()) Set.univ J := by
  rw [completes_iff_excludes]
  simp [ResolvesBy, Observation.Resolves]

/-- The answers left at `x` once the observations in `C` are read. -/
def answersLeft (Γ : Set M) (obs : ι → M → α) (C : Set ι) (q : M → A) (x : M) : Set A :=
  Answer.Field (restrict Γ fun y => ∀ i ∈ C, obs i y = obs i x) q

/-- The answer that the observations in `C` settle at `x`, as a singleton; empty when they settle none. -/
def answerSettled (Γ : Set M) (obs : ι → M → α) (C : Set ι) (q : M → A) (x : M) : Set A :=
  {a | answersLeft Γ obs C q x = {a}}

theorem mem_answersLeft (hx : x ∈ Γ) : q x ∈ answersLeft Γ obs C q x := ⟨x, ⟨hx, fun _ _ => rfl⟩, rfl⟩

theorem answersLeft_anti (h : J ⊆ C) : answersLeft Γ obs C q x ⊆ answersLeft Γ obs J q x :=
  Set.image_mono fun _ hy => ⟨hy.1, fun i hi => hy.2 i (h hi)⟩

theorem answersLeft_congr {y : M} (h : ∀ i ∈ C, obs i x = obs i y) :
    answersLeft Γ obs C q x = answersLeft Γ obs C q y := by
  unfold answersLeft
  congr 2
  exact funext fun z => propext (forall₂_congr fun i hi => by rw [h i hi])

theorem answersLeft_of_resolves (h : ResolvesBy Γ obs C q) (hx : x ∈ Γ) :
    answersLeft Γ obs C q x = {q x} ∧ answerSettled Γ obs C q x = {q x} := by
  have e : answersLeft Γ obs C q x = {q x} := Set.eq_singleton_iff_unique_mem.2 ⟨mem_answersLeft hx, by
    rintro _ ⟨y, hy, rfl⟩
    exact resolvesBy_iff.1 h y hy.1 x hx hy.2⟩
  exact ⟨e, by ext a; simp [answerSettled, e, eq_comm]⟩

theorem resolves_answersLeft_iff (hJ : J ⊆ C) : ResolvesBy Γ obs J (answersLeft Γ obs C q) ↔
    ∀ x ∈ Γ, answersLeft Γ obs J q x = answersLeft Γ obs C q x := by
  rw [resolvesBy_iff]
  refine ⟨fun h x hx => (answersLeft_anti hJ).antisymm' ?_, fun h x hx y hy e => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h y hy.1 x hx hy.2 ▸ mem_answersLeft hy.1
  · rw [← h x hx, ← h y hy, answersLeft_congr e]

theorem resolves_answerSettled_iff (hJ : J ⊆ C) : ResolvesBy Γ obs J (answerSettled Γ obs C q) ↔
    ∀ x ∈ Γ, (answerSettled Γ obs J q x).Nonempty ↔ (answerSettled Γ obs C q x).Nonempty := by
  have key {K : Set ι} {x : M} (hx : x ∈ Γ) {a : A} (h : answersLeft Γ obs K q x = {a}) : a = q x :=
    ((h ▸ mem_answersLeft hx : q x ∈ ({a} : Set A))).symm
  have down {x : M} (hx : x ∈ Γ) {a : A} (h : answersLeft Γ obs J q x = {a}) : answersLeft Γ obs C q x = {a} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨key hx h ▸ mem_answersLeft hx, fun b hb => by
      simpa [h] using answersLeft_anti hJ hb⟩
  rw [resolvesBy_iff]
  constructor
  · refine fun h x hx => ⟨fun ⟨a, ha⟩ => ⟨a, down hx ha⟩, fun ⟨a, ha⟩ => ⟨a, ?_⟩⟩
    refine Set.eq_singleton_iff_unique_mem.2 ⟨key hx ha ▸ mem_answersLeft hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (key hy.1 (show a ∈ answerSettled Γ obs C q y from h y hy.1 x hx hy.2 ▸ ha)).symm
  · have sub {x y : M} (h : ∀ x ∈ Γ, (answerSettled Γ obs J q x).Nonempty ↔ (answerSettled Γ obs C q x).Nonempty)
        (hx : x ∈ Γ) (hy : y ∈ Γ) (e : ∀ i ∈ J, obs i x = obs i y) :
        answerSettled Γ obs C q x ⊆ answerSettled Γ obs C q y := fun a ha => by
      obtain ⟨b, hb⟩ := (h x hx).2 ⟨a, ha⟩
      rw [key hx ha, ← key hx hb]
      exact down hy (answersLeft_congr e ▸ hb)
    exact fun h x hx y hy e => (sub h hx hy e).antisymm (sub h hy hx fun i hi => (e i hi).symm)

theorem resolves_answerSettled_of_answersLeft (h : ResolvesBy Γ obs J (answersLeft Γ obs C q)) :
    ResolvesBy Γ obs J (answerSettled Γ obs C q) :=
  fun x hx y hy e => by unfold answerSettled; rw [h x hx y hy e]

namespace Examples.DerivedQuestions

theorem unsettled : (∀ J, ¬ ResolvesBy Set.univ (fun (_ : Unit) (_ : Bool) => ()) J id) ∧
    ResolvesBy Set.univ (fun (_ : Unit) (_ : Bool) => ()) ∅
      (answersLeft Set.univ (fun (_ : Unit) (_ : Bool) => ()) Set.univ id) := by
  refine ⟨fun J h => absurd (h true trivial false trivial rfl) (by decide), ?_⟩
  exact resolvesBy_iff.2 fun x _ y _ _ => by simp [answersLeft]

/-- One observation splits four situations into two halves, with answers `0, 1` in one and `0, 2` in the other. -/
def half (_ : Unit) (m : Fin 4) : Bool := decide (m < 2)

def answer : Fin 4 → Fin 3 := ![0, 1, 0, 2]

theorem relevance_differs : ResolvesBy Set.univ half ∅ (answerSettled Set.univ half Set.univ answer) ∧
    ¬ ResolvesBy Set.univ half ∅ (answersLeft Set.univ half Set.univ answer) := by
  have h (x a) : a ∈ answersLeft Set.univ half Set.univ answer x ↔ ∃ y, half () y = half () x ∧ answer y = a := by
    simp [answersLeft, Answer.Field, restrict, Unique.forall_iff]
  constructor
  · have h0 (x) : answerSettled Set.univ half Set.univ answer x = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun a ha => ?_
      have hm (b) : (∃ y, half () y = half () x ∧ answer y = b) ↔ b = a := (h x b).symm.trans (by rw [ha]; rfl)
      clear ha h; revert x a; decide
    exact resolvesBy_iff.2 fun x _ y _ _ => (h0 x).trans (h0 y).symm
  · intro hr
    have e := resolvesBy_iff.1 hr 0 trivial 2 trivial (by simp)
    exact absurd ((h 2 1).1 (e ▸ (h 0 1).2 (by decide))) (by decide)

end Examples.DerivedQuestions

end Cascade.Support.Relevance
