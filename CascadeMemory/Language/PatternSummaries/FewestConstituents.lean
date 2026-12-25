import CascadeMemory.Language.PatternSummaries.Separations

/-!
# The fewest constituents with given co-occurrences

The least number of constituents with the co-occurrences of a description is the number of its maximal patterns
(`isLeast_card_of_conj`).  A least description has each maximal pattern exactly once, so it is unique up to renaming its
constituents (`least_conj_unique`).

A relation on one inventory is realized by `k` constituents iff it is a union of at most `k` squares `T ×ˢ T`
(`realizable_iff_squareCover`), and by some number of them iff it is symmetric with a loop at each member of a pair
(`exists_realized_self_iff`).  Rectangles, as for two inventories (`realizable_iff_rectCover`), cover more relations
(`Separations.rectangles_not_squares`), and where both covers exist fewer rectangles than squares can suffice: five
against six for the complete bipartite graph on three and two vertices, with a loop at each
(`Separations.fewer_rectangles_than_squares`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries

open Finset

theorem isLeast_card_of_conj {F X : Type} [Fintype F] [DecidableEq F] [Fintype X] (t : X → Finset F) :
    IsLeast {k | ∃ u : Fin k → Finset F, ∀ S, (∃ x, S ⊆ t x) ↔ ∃ y, S ⊆ u y} (maxPat (supp t)).card := by
  constructor
  · refine ⟨fun i => ((maxPat (supp t)).equivFin.symm i).1, (conj_iff_down _ _).2 ?_⟩
    rw [← down_maxPat (supp t)]
    congr 1
    ext T
    rw [mem_supp]
    exact ⟨fun h => ⟨(maxPat (supp t)).equivFin ⟨T, h⟩, by simp⟩, fun ⟨i, h⟩ => h ▸ Subtype.prop _⟩
  · rintro k ⟨u, hu⟩
    rw [(conj_iff_maxPat t u).1 hu]
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

theorem least_conj_unique {F X : Type} [Fintype F] [DecidableEq F] [Fintype X] (t : X → Finset F)
    (u : Fin (maxPat (supp t)).card → Finset F) (hu : ∀ S, (∃ x, S ⊆ t x) ↔ ∃ y, S ⊆ u y) :
    Function.Injective u ∧ univ.image u = maxPat (supp t) := by
  have hs : maxPat (supp t) ⊆ univ.image u := ((conj_iff_maxPat t u).1 hu).subset.trans (filter_subset _ _)
  have hc : (univ.image u).card = (maxPat (supp t)).card :=
    le_antisymm (card_image_le.trans (by simp)) (card_le_card hs)
  exact ⟨fun a b h => (card_image_iff.1 (hc.trans (by simp))) (by simp) (by simp) h,
    (eq_of_subset_of_card_le hs hc.le).symm⟩

variable {F : Type} [DecidableEq F]

theorem realizable_iff_squareCover (k : ℕ) (R : Finset (F × F)) :
    (∃ t : Fin k → Finset F, realized t t = R) ↔
      ∃ C : Finset (Finset F), C.card ≤ k ∧ C.biUnion (fun T => T ×ˢ T) = R :=
  exists_fin_biUnion_iff (fun T : Finset F => T ×ˢ T) ∅ (by simp) k R

theorem exists_realized_self_iff (R : Finset (F × F)) :
    (∃ (k : ℕ) (t : Fin k → Finset F), realized t t = R) ↔ ∀ p q, (p, q) ∈ R → (q, p) ∈ R ∧ (p, p) ∈ R := by
  constructor
  · rintro ⟨k, t, rfl⟩ p q
    simp only [realized, mem_biUnion, mem_univ, true_and, mem_product]
    exact fun ⟨i, h, h'⟩ => ⟨⟨i, h', h⟩, i, h, h⟩
  · intro h
    refine ⟨_, (realizable_iff_squareCover _ R).2 ⟨R.image fun z => {z.1, z.2}, le_rfl, ?_⟩⟩
    ext ⟨x, y⟩
    simp only [mem_biUnion, mem_image, Prod.exists, mem_product]
    constructor
    · rintro ⟨_, ⟨p, q, hpq, rfl⟩, hx, hy⟩
      obtain ⟨hqp, hpp⟩ := h p q hpq
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | assumption | exact (h _ _ hqp).2
    · exact fun hxy => ⟨_, ⟨x, y, hxy, rfl⟩, by simp, by simp⟩

theorem Separations.diagonal_needs_two : realized sitA sitA = {(0, 0), (1, 1)} ∧
    (∀ a b : Fin 1 → Finset (Fin 2), realized a b ≠ {(0, 0), (1, 1)}) ∧
    realized (fun i => sitA i ∩ {0}) (fun i => sitA i ∩ {1}) = ∅ := by decide

theorem Separations.rectangles_not_squares :
    (∃ a b : Fin 2 → Finset (Fin 2), realized a b = {(0, 1), (1, 0)}) ∧
      ¬ ∃ (k : ℕ) (t : Fin k → Finset (Fin 2)), realized t t = {(0, 1), (1, 0)} :=
  ⟨⟨![{0}, {1}], ![{1}, {0}], by decide⟩, fun h => by simpa using (exists_realized_self_iff _).1 h 0 1 (by simp)⟩

/-- The complete bipartite graph between `{0, 1, 2}` and `{3, 4}`, with a loop at each vertex. -/
def Separations.loopedBipartite : Finset (Fin 5 × Fin 5) := univ.filter fun z => z.1 = z.2 ∨ (z.1 < 3 ↔ ¬ z.2 < 3)

theorem Separations.fewer_rectangles_than_squares :
    (∃ a b : Fin 5 → Finset (Fin 5), realized a b = loopedBipartite) ∧
      IsLeast {k | ∃ t : Fin k → Finset (Fin 5), realized t t = loopedBipartite} 6 := by
  refine ⟨⟨![{0}, {0, 1, 2}, {1, 3}, {2, 4}, {3, 4}], ![{0, 3, 4}, {3, 4}, {1, 3}, {2, 4}, {0, 1, 2}], by decide⟩,
    ⟨![{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}], by decide⟩, ?_⟩
  rintro k ⟨t, h⟩
  let e : Fin 3 × Fin 2 → Fin 5 × Fin 5 := fun p => (p.1.castLE (by omega), p.2.natAdd 3)
  have key : ∀ p, ∃ i, (e p).1 ∈ t i ∧ (e p).2 ∈ t i := fun p => by
    have : e p ∈ realized t t := h ▸ (by revert p; decide)
    simpa [realized] using this
  choose i hi using key
  have hs : ∀ j x y, x ∈ t j → y ∈ t j → (x, y) ∈ loopedBipartite := fun j x y hx hy =>
    h ▸ by simp only [realized, mem_biUnion, mem_univ, true_and, mem_product]; exact ⟨j, hx, hy⟩
  have inj : Function.Injective i := fun p q hpq => by
    have h1 := hs _ _ _ (hi p).1 (hpq ▸ (hi q).1)
    have h2 := hs _ _ _ (hi p).2 (hpq ▸ (hi q).2)
    revert h1 h2; clear hpq hs hi; revert p q; decide
  simpa using Fintype.card_le_of_injective i inj

end Cascade.Language.PatternSummaries
