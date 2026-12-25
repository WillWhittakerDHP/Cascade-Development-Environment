import Mathlib

/-!
# Sums of independently chosen values

Values are chosen independently, one per position.  If the increments available at each position form an interval,
the attainable totals form the interval between the summed endpoints.  Boolean increments give the interval lemma for
counts, `Cascade.DescriptionCount.choice_count_interval`.
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount

open Set
open scoped Pointwise

theorem image_sum_eq_Icc {ι M : Type*} [Fintype ι] [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
    [AddLeftReflectLE M] [ExistsAddOfLE M] {β : ι → Type*} {C : ∀ i, Set (β i)} {w : ∀ i, β i → M} {a b : ι → M}
    (hab : ∀ i, a i ≤ b i) (h : ∀ i, w i '' C i = Icc (a i) (b i)) :
    (fun ρ : ∀ i, β i => ∑ i, w i (ρ i)) '' univ.pi C = Icc (∑ i, a i) (∑ i, b i) := by
  have sum_Icc : ∀ s : Finset ι, ∑ i ∈ s, Icc (a i) (b i) = Icc (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Icc_self]; rfl
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj, ih, Icc_add_Icc (hab j) (Finset.sum_le_sum fun i _ => hab i)]
  rw [← sum_Icc, ← image_fintype_sum_pi]
  simp only [← h, ← piMap_image_univ_pi, image_image, Pi.map_apply]

end Cascade.DescriptionCount
