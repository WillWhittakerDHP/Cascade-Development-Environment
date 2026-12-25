import CascadeMemory.Contact.Tilings.Contact

/-!
# Density and gap patterns in the contact of tilings

1. Density is needed in `IsTiling.meets_iff_adj` and `Sorted.adj_of_meets`.  In `ℤ`, with the clauses of `Sorted`
   written out:
   * `int_covers_not_meets`: `[0,1]`, `[2,3]` are nondegenerate, sorted, with disjoint open
     interiors, their union is `[0,3]`, yet they do not meet;
   * `int_meets_nonadjacent`: `[0,2]`, `[1,3]`, `[2,4]` are likewise nondegenerate, sorted and with disjoint
     open interiors, yet intervals 0 and 2 meet (`Sorted.adj_of_meets` fails).
2. `leftOrder_const_on_sorted`: on the sorted families the left-endpoint order is the index
   order, so it is constant there.
3. `contact_iff_gapPattern`: on the sorted families contact is determined by the gap pattern (which consecutive
   pairs share an endpoint).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Contact.Tilings.Density

open Set Cascade.Observation Tilings

/-! ## 1. Density is needed -/

/-- `[0,1]`, `[2,3]` in `ℤ`. -/
def ia : Fin 2 → ℤ := ![0, 2]
def ib : Fin 2 → ℤ := ![1, 3]

theorem int_covers_not_meets :
    (∀ i, ia i < ib i) ∧ Monotone ia ∧
    (∀ i j, i ≠ j → Disjoint (Ioo (ia i) (ib i)) (Ioo (ia j) (ib j))) ∧
    (⋃ i, Icc (ia i) (ib i)) = Icc (ia 0) (ib (Fin.last 1)) ∧
    ¬ ∃ x, x ∈ Icc (ia 0) (ib 0) ∧ x ∈ Icc (ia 1) (ib 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [ia, ib]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ia, ib]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ia, ib] <;>
      (rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; omega)
  · ext x
    simp only [mem_iUnion, mem_Icc, Fin.exists_fin_two, ia, ib]
    simp
    omega
  · rintro ⟨x, h1, h2⟩
    simp [ia, ib] at h1 h2
    omega

/-- `[0,2]`, `[1,3]`, `[2,4]` in `ℤ`. -/
def ja : Fin 3 → ℤ := ![0, 1, 2]
def jb : Fin 3 → ℤ := ![2, 3, 4]

theorem int_meets_nonadjacent :
    (∀ i, ja i < jb i) ∧ Monotone ja ∧
    (∀ i j, i ≠ j → Disjoint (Ioo (ja i) (jb i)) (Ioo (ja j) (jb j))) ∧
    ∃ x, x ∈ Icc (ja 0) (jb 0) ∧ x ∈ Icc (ja 2) (jb 2) := by
  refine ⟨?_, ?_, ?_, ⟨2, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [ja, jb]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ja, jb, Fin.le_def]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ja, jb] <;>
      (rw [Set.disjoint_left]; intro x h1 h2; simp at h1 h2; omega)
  · simp [ja, jb]
  · simp [ja, jb]

/-! ## 2 and 3. The left-endpoint order is constant; contact factors through the gap pattern -/

section General

variable {α : Type} [LinearOrder α] [DenselyOrdered α] {n : ℕ}

theorem leftOrder_const_on_sorted :
    ∀ c ∈ GammaSorted α n, leftOrder c = fun i j => i ≤ j := by
  intro c hc
  funext i j
  apply propext
  constructor
  · intro h
    by_contra hji
    push Not at hji
    exact absurd h (not_le.mpr (lt_of_lt_of_le (hc.nondeg j) (hc.b_le_a hji)))
  · intro h; exact hc.mono h

/-- The gap pattern: which consecutive pairs share their endpoint. -/
def gapPattern (c : Config α n) : Fin (n + 1) → Fin (n + 1) → Prop :=
  fun i j => i.val + 1 = j.val ∧ c.2 i = c.1 j

theorem contact_iff_gapPattern (c : Config α n) (hc : c ∈ GammaSorted α n) (i j : Fin (n + 1)) :
    Meets c.1 c.2 i j ↔ i = j ∨ gapPattern c i j ∨ gapPattern c j i := by
  constructor
  · intro hm
    rcases Sorted.adj_of_meets hc hm with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, (Sorted.consecutive_meets_iff hc h).mp hm⟩)
    · exact Or.inr (Or.inr ⟨h, (Sorted.consecutive_meets_iff hc h).mp (meets_symm hm)⟩)
  · rintro (rfl | ⟨h, e⟩ | ⟨h, e⟩)
    · exact ⟨c.1 i, ⟨le_rfl, (hc.nondeg i).le⟩, ⟨le_rfl, (hc.nondeg i).le⟩⟩
    · exact (Sorted.consecutive_meets_iff hc h).mpr e
    · exact meets_symm ((Sorted.consecutive_meets_iff hc h).mpr e)

end General

end Cascade.Contact.Tilings.Density
