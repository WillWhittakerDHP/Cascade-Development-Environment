import Mathlib
import CascadeMemory.Language.PatternSummaries.Retention

/-!
# Descriptions that separate the pattern invariants, and pair relations as covers by rectangles

* `one` and `twoPQP` agree on every positive conjunctive existential and differ in support.
* `sitA` and `sitB` agree on the count of each property, so on marginals, and differ on the co-occurrence of `P` and
  `Q`.
* `sitB` and `sitC` agree on every positive conjunctive existential, and differ on "some constituent has no property"
  and on "two constituents have `P`".
* `one` and `sitC` have the same support and differ on "two constituents have `P`".
* `pairs` and `pairsTriple` agree on co-occurrences of at most two properties and differ on that of three.
* A relation is realized by `k` constituents iff it is a union of at most `k` rectangles (`realizable_iff_rectCover`),
  and, if each constituent has at most one element of either side, iff it has at most `k` pairs
  (`exclusive_realizable_iff`).  In a family containing the empty set, some `k` members, repetitions
  allowed, have a given union iff some set of at most `k` indices has it (`exists_fin_biUnion_iff`).
* A relation is realized by `k` constituents iff its 0/1 matrix is a Boolean product of an `A × k` and a `k × B` matrix
  (`realizable_iff_boolean_product`).  So the least such `k`, the rectangle cover number, is the Boolean (Schein) rank
  of the matrix.
-/

namespace Cascade.Language.PatternSummaries

open Finset

/-! ## Separations.  The properties are `P = 0`, `Q = 1` and `R = 2`. -/

namespace Separations

/-- One constituent `{P,Q}`. -/
def one : Fin 1 → Finset (Fin 2) := ![{0, 1}]
/-- Two constituents `{P,Q}`, `{P}`. -/
def twoPQP : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0}]

theorem one_twoPQP_conj :
    ∀ S : Finset (Fin 2), (∃ x, S ⊆ one x) ↔ (∃ y, S ⊆ twoPQP y) := by decide

theorem one_twoPQP_supp : supp one ≠ supp twoPQP := by decide

/-- The constituents `{P},{Q}`. -/
def sitA : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
/-- The constituents `{P,Q},{}`. -/
def sitB : Fin 2 → Finset (Fin 2) := ![{0, 1}, ∅]
/-- The constituents `{P,Q},{P,Q}`. -/
def sitC : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0, 1}]

theorem AB_counts : ∀ f, (univ.filter fun x => f ∈ sitA x).card =
    (univ.filter fun y => f ∈ sitB y).card := by decide

theorem AB_conj_differ :
    ¬ ((∃ x, ({0, 1} : Finset (Fin 2)) ⊆ sitA x) ↔ (∃ y, ({0, 1} : Finset (Fin 2)) ⊆ sitB y)) := by
  decide

theorem BC_conj : ∀ S : Finset (Fin 2), (∃ x, S ⊆ sitB x) ↔ (∃ y, S ⊆ sitC y) := by decide

theorem BC_bool_differ : ¬ ((∃ x, sitB x = ∅) ↔ (∃ y, sitC y = ∅)) := by decide

theorem BC_count2_differ :
    ¬ (2 ≤ (univ.filter fun x => (0 : Fin 2) ∈ sitB x).card ↔
       2 ≤ (univ.filter fun y => (0 : Fin 2) ∈ sitC y).card) := by decide

theorem oneC_supp : supp one = supp sitC := by decide

theorem oneC_count2_differ :
    ¬ (2 ≤ (univ.filter fun x => (0 : Fin 2) ∈ one x).card ↔
       2 ≤ (univ.filter fun y => (0 : Fin 2) ∈ sitC y).card) := by decide

/-- The pairs `{P,Q},{P,R},{Q,R}`. -/
def pairs : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]
/-- The pairs and `{P,Q,R}`. -/
def pairsTriple : Fin 4 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

theorem pairs_agree : ∀ S : Finset (Fin 3), S.card ≤ 2 →
    ((∃ x, S ⊆ pairs x) ↔ (∃ y, S ⊆ pairsTriple y)) := by decide

theorem triple_differs :
    ¬ ((∃ x, (univ : Finset (Fin 3)) ⊆ pairs x) ↔ (∃ y, (univ : Finset (Fin 3)) ⊆ pairsTriple y)) := by
  decide

end Separations

/-! ## Realized pair relations as covers by rectangles -/

section Rect

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The pair relation realized by a family of `k` constituents, constituent `i` carrying
`a i ⊆ A` and `b i ⊆ B`: `⋃ᵢ a i ×ˢ b i`. -/
def realized {k : ℕ} (a : Fin k → Finset A) (b : Fin k → Finset B) : Finset (A × B) :=
  univ.biUnion fun i => a i ×ˢ b i

theorem exists_fin_biUnion_iff {α Z : Type*} [DecidableEq α] [DecidableEq Z] (f : α → Finset Z) (o : α)
    (ho : f o = ∅) (k : ℕ) (R : Finset Z) :
    (∃ a : Fin k → α, univ.biUnion (fun i => f (a i)) = R) ↔ ∃ C : Finset α, C.card ≤ k ∧ C.biUnion f = R := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨univ.image a, card_image_le.trans (by simp), image_biUnion⟩
  · rintro ⟨C, hk, rfl⟩
    refine ⟨fun i => if h : (i : ℕ) < C.card then (C.equivFin.symm ⟨i, h⟩).1 else o, ?_⟩
    ext z
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · exact ⟨_, (C.equivFin.symm ⟨i, h⟩).2, hi⟩
      · simp [ho] at hi
    · rintro ⟨x, hx, hz⟩
      exact ⟨⟨C.equivFin ⟨x, hx⟩, (C.equivFin ⟨x, hx⟩).2.trans_le hk⟩, by simpa using hz⟩

theorem realizable_iff_rectCover (k : ℕ) (R : Finset (A × B)) :
    (∃ (a : Fin k → Finset A) (b : Fin k → Finset B), realized a b = R) ↔
      ∃ rects : Finset (Finset A × Finset B), rects.card ≤ k ∧ rects.biUnion (fun p => p.1 ×ˢ p.2) = R := by
  rw [← exists_fin_biUnion_iff (fun p : Finset A × Finset B => p.1 ×ˢ p.2) (∅, ∅) (by simp)]
  exact ⟨fun ⟨a, b, h⟩ => ⟨fun i => (a i, b i), h⟩, fun ⟨a, h⟩ => ⟨fun i => (a i).1, fun i => (a i).2, h⟩⟩

theorem exclusive_realizable_iff (k : ℕ) (R : Finset (A × B)) :
    (∃ (a : Fin k → Finset A) (b : Fin k → Finset B),
        (∀ i, (a i).card ≤ 1 ∧ (b i).card ≤ 1) ∧ realized a b = R) ↔ R.card ≤ k := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    calc (realized a b).card ≤ ∑ i, (a i ×ˢ b i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := by
          refine sum_le_sum fun i _ => ?_
          rw [card_product]
          exact (Nat.mul_le_mul (hab i).1 (hab i).2)
      _ = k := by simp
  · intro hk
    obtain ⟨g, hg⟩ := (exists_fin_biUnion_iff (fun p : Option (A × B) => p.elim ∅ ({·})) none rfl k R).2
      ⟨R.image some, card_image_le.trans hk, by simp [image_biUnion]⟩
    have key (o : Option (A × B)) : ((o.elim ∅ fun p => {p.1} : Finset A).card ≤ 1 ∧
        (o.elim ∅ fun p => {p.2} : Finset B).card ≤ 1) ∧ (o.elim ∅ fun p => {p.1} : Finset A) ×ˢ
        (o.elim ∅ fun p => {p.2} : Finset B) = o.elim ∅ ({·}) := by rcases o with _ | p <;> simp
    exact ⟨fun i => (g i).elim ∅ fun p => {p.1}, fun i => (g i).elim ∅ fun p => {p.2},
      fun i => (key (g i)).1, (biUnion_congr rfl fun i _ => (key (g i)).2).trans hg⟩

theorem realizable_iff_boolean_product (k : ℕ) (R : Finset (A × B)) :
    (∃ (a : Fin k → Finset A) (b : Fin k → Finset B), realized a b = R) ↔
      ∃ (U : A → Fin k → Prop) (V : Fin k → B → Prop), ∀ x y, (x, y) ∈ R ↔ ∃ i, U x i ∧ V i y := by
  classical
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun x i => x ∈ a i, fun i y => y ∈ b i, fun x y => by simp [realized]⟩
  · rintro ⟨U, V, h⟩
    refine ⟨fun i => (R.image Prod.fst).filter (U · i), fun i => (R.image Prod.snd).filter (V i ·),
      ext fun ⟨x, y⟩ => ?_⟩
    simp only [realized, mem_biUnion, mem_univ, true_and, mem_product, mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hx⟩, _, hy⟩
      exact (h x y).2 ⟨i, hx, hy⟩
    · intro hR
      obtain ⟨i, hx, hy⟩ := (h x y).1 hR
      exact ⟨i, ⟨mem_image_of_mem _ hR, hx⟩, mem_image_of_mem _ hR, hy⟩

end Rect

end Cascade.Language.PatternSummaries
