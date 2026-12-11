import Mathlib
import Research.PatternLadder

/-!
# Pattern ladder: concrete separations (F) and witness capacity as rectangle cover (G)
-/

namespace Research.PatternLadder

open Finset

/-! ## F. Separations. Properties `P = 0`, `Q = 1` (and `R = 2` in part (ii)). -/

namespace Sep

/-- Witness that support is strictly finer than language B: one constituent `{P,Q}`. -/
def one : Fin 1 → Finset (Fin 2) := ![{0, 1}]
/-- Two constituents `{P,Q}`, `{P}`. -/
def twoPQP : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0}]

/-- `{P,Q}` and `{P,Q},{P}` agree on every positive conjunctive existential. -/
theorem one_twoPQP_conj :
    ∀ S : Finset (Fin 2), (∃ x, S ⊆ one x) ↔ (∃ y, S ⊆ twoPQP y) := by decide

/-- ... but their supports differ. -/
theorem one_twoPQP_supp : supp one ≠ supp twoPQP := by decide

/-- Situation A = `{P},{Q}`. -/
def sitA : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
/-- Situation B = `{P,Q},{}`. -/
def sitB : Fin 2 → Finset (Fin 2) := ![{0, 1}, ∅]
/-- Situation C = `{P,Q},{P,Q}`. -/
def sitC : Fin 2 → Finset (Fin 2) := ![{0, 1}, {0, 1}]

/-- A and B agree on marginals. -/
theorem AB_marginal : ∀ f, (∃ x, f ∈ sitA x) ↔ (∃ y, f ∈ sitB y) := by decide

/-- A and B agree on every separate per-property count. -/
theorem AB_counts : ∀ f, (univ.filter fun x => f ∈ sitA x).card =
    (univ.filter fun y => f ∈ sitB y).card := by decide

/-- A and B differ on language B (the co-occurrence of `P` and `Q`). -/
theorem AB_conj_differ :
    ¬ ((∃ x, ({0, 1} : Finset (Fin 2)) ⊆ sitA x) ↔ (∃ y, ({0, 1} : Finset (Fin 2)) ⊆ sitB y)) := by
  decide

/-- B and C agree on language B. -/
theorem BC_conj : ∀ S : Finset (Fin 2), (∃ x, S ⊆ sitB x) ↔ (∃ y, S ⊆ sitC y) := by decide

/-- B and C do **not** agree on language C: the Boolean test "a constituent with neither `P`
nor `Q`" separates them (B has an empty-pattern constituent, C does not). -/
theorem BC_bool_differ : ¬ ((∃ x, sitB x = ∅) ↔ (∃ y, sitC y = ∅)) := by decide

theorem BC_supp_differ : supp sitB ≠ supp sitC := by decide

/-- B and C differ at threshold 2 on "has `P`". -/
theorem BC_count2_differ :
    ¬ (2 ≤ (univ.filter fun x => (0 : Fin 2) ∈ sitB x).card ↔
       2 ≤ (univ.filter fun y => (0 : Fin 2) ∈ sitC y).card) := by decide

/-- One `{P,Q}` and C = two `{P,Q}` agree on language C (same support) ... -/
theorem oneC_supp : supp one = supp sitC := by decide

/-- ... and differ on language D at `r = 2` ("two distinct constituents have `P`"). -/
theorem oneC_count2_differ :
    ¬ (2 ≤ (univ.filter fun x => (0 : Fin 2) ∈ one x).card ↔
       2 ≤ (univ.filter fun y => (0 : Fin 2) ∈ sitC y).card) := by decide

/-- (ii) Pairs `{P,Q},{P,R},{Q,R}`. -/
def pairs : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]
/-- Pairs plus a triple constituent `{P,Q,R}`. -/
def pairsTriple : Fin 4 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

/-- All co-occurrence questions of size at most 2 agree. -/
theorem pairs_agree : ∀ S : Finset (Fin 3), S.card ≤ 2 →
    ((∃ x, S ⊆ pairs x) ↔ (∃ y, S ⊆ pairsTriple y)) := by decide

/-- The triple co-occurrence differs. -/
theorem triple_differs :
    ¬ ((∃ x, (univ : Finset (Fin 3)) ⊆ pairs x) ↔ (∃ y, (univ : Finset (Fin 3)) ⊆ pairsTriple y)) := by
  decide

end Sep

/-! ## G. Witness capacity as rectangle cover -/

section Rect

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The pair relation realized by a family of `k` constituents, constituent `i` carrying
`a i ⊆ A` and `b i ⊆ B`: `⋃ᵢ a i ×ˢ b i`. -/
def realized {k : ℕ} (a : Fin k → Finset A) (b : Fin k → Finset B) : Finset (A × B) :=
  univ.biUnion fun i => a i ×ˢ b i

/-- The union of a finite family of rectangles. -/
def rectUnion (rects : Finset (Finset A × Finset B)) : Finset (A × B) :=
  rects.biUnion fun p => p.1 ×ˢ p.2

/-- Enumerate a finset of size at most `k` by `Fin k`, padding with `none`. -/
lemma exists_fin_enum {α : Type} (s : Finset α) {k : ℕ} (hk : s.card ≤ k) :
    ∃ g : Fin k → Option α, ∀ z, z ∈ s ↔ ∃ i, g i = some z := by
  classical
  refine ⟨fun i => if h : (i : ℕ) < s.card then some (s.equivFin.symm ⟨i, h⟩).1 else none,
    fun z => ⟨fun hz => ?_, ?_⟩⟩
  · refine ⟨⟨s.equivFin ⟨z, hz⟩, lt_of_lt_of_le (s.equivFin ⟨z, hz⟩).2 hk⟩, ?_⟩
    simp
  · rintro ⟨i, hi⟩
    simp only at hi
    split_ifs at hi with h
    · cases hi
      exact (s.equivFin.symm ⟨i, h⟩).2

/-- **G.** An exact pair relation `R` is realized by some family of `k` constituents iff `R` is
the union of at most `k` rectangles, each contained in `R` (rectangle cover number `≤ k`). -/
theorem realizable_iff_rectCover (k : ℕ) (R : Finset (A × B)) :
    (∃ (a : Fin k → Finset A) (b : Fin k → Finset B), realized a b = R) ↔
      ∃ rects : Finset (Finset A × Finset B),
        rects.card ≤ k ∧ (∀ p ∈ rects, p.1 ×ˢ p.2 ⊆ R) ∧ rectUnion rects = R := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨univ.image fun i => (a i, b i), ?_, ?_, ?_⟩
    · exact (card_image_le).trans (by simp)
    · intro p hp
      obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact subset_biUnion_of_mem (fun i => a i ×ˢ b i) (mem_univ i)
    · ext p
      simp [rectUnion, realized, mem_biUnion]
  · rintro ⟨rects, hk, -, rfl⟩
    obtain ⟨g, hg⟩ := exists_fin_enum rects hk
    refine ⟨fun i => (g i).elim ∅ Prod.fst, fun i => (g i).elim ∅ Prod.snd, ?_⟩
    ext ⟨x, y⟩
    simp only [realized, rectUnion, mem_biUnion, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨i, hx, hy⟩
      cases hgi : g i with
      | none => simp [hgi] at hx
      | some p =>
        simp only [hgi, Option.elim_some] at hx hy
        exact ⟨p, (hg p).2 ⟨i, hgi⟩, hx, hy⟩
    · rintro ⟨p, hp, hx, hy⟩
      obtain ⟨i, hi⟩ := (hg p).1 hp
      exact ⟨i, by simpa [hi] using hx, by simpa [hi] using hy⟩

/-- **G, exclusive case.** With each constituent carrying at most one element of `A` and at most
one of `B`, `R` is realized by `k` constituents iff `card R ≤ k`. -/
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
    obtain ⟨g, hg⟩ := exists_fin_enum R hk
    refine ⟨fun i => (g i).elim ∅ fun p => {p.1}, fun i => (g i).elim ∅ fun p => {p.2},
      fun i => ?_, ?_⟩
    · cases hgi : g i <;> simp [hgi]
    · ext ⟨x, y⟩
      simp only [realized, mem_biUnion, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨i, hx, hy⟩
        cases hgi : g i with
        | none => simp [hgi] at hx
        | some p =>
          simp only [hgi, Option.elim_some, mem_singleton] at hx hy
          have : (x, y) = p := Prod.ext hx hy
          exact this ▸ (hg p).2 ⟨i, hgi⟩
      · intro hp
        obtain ⟨i, hi⟩ := (hg _).1 hp
        exact ⟨i, by simp [hi], by simp [hi]⟩

end Rect

end Research.PatternLadder
