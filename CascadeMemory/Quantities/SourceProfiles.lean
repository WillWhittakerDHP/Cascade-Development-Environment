import CascadeMemory.Quantities.MeasuredQuantities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A bearer tied to exactly one source

With all sources positive and at least two of them, some shared-path profile has the same total as a given profile tied
to exactly one source (`TiedTo.exists_sharedPath_sum_eq`), although no profile is of both kinds (`profile_separates`).
`OneSource` in place of `TiedTo` would not do: a bearer carrying every source whole has a larger total than any
shared-path profile (`SharedPath.sum_lt`).
-/

set_option autoImplicit false

namespace Cascade.Quantities

variable {K : Type} [Field K] {n : ℕ} {T r : Fin n → K}

/-- The bearer carries all of one source and nothing of the others. `OneSource` also allows several sources to be
carried whole, or none. -/
def TiedTo (T r : Fin n → K) : Prop := ∃ j, r = Pi.single j (T j)

theorem TiedTo.oneSource (h : TiedTo T r) : OneSource T r := by
  obtain ⟨j, rfl⟩ := h
  intro i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

theorem TiedTo.exists_sharedPath_sum_eq [LinearOrder K] [IsStrictOrderedRing K] [Nontrivial (Fin n)]
    (hT : ∀ i, 0 < T i) (h : TiedTo T r) : ∃ r', SharedPath T r' ∧ ∑ i, r' i = ∑ i, r i := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨i, hi⟩ := exists_ne j
  have hlt : T j < ∑ k, T k :=
    Finset.single_lt_sum hi (Finset.mem_univ j) (Finset.mem_univ i) (hT i) fun k _ _ => (hT k).le
  have hs := (hT j).trans hlt
  refine ⟨fun k => T j / (∑ k, T k) * T k, ⟨_, div_pos (hT j) hs, (div_lt_one hs).2 hlt, fun _ => rfl⟩, ?_⟩
  rw [← Finset.mul_sum, div_mul_cancel₀ _ hs.ne', Finset.sum_pi_single']
  simp

theorem SharedPath.sum_lt [LinearOrder K] [IsStrictOrderedRing K] [Nonempty (Fin n)] (hT : ∀ i, 0 < T i)
    (h : SharedPath T r) : ∑ i, r i < ∑ i, T i := by
  obtain ⟨ρ, -, h1, hr⟩ := h
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hr i ▸ mul_lt_of_lt_one_left (hT i) h1

end Cascade.Quantities
