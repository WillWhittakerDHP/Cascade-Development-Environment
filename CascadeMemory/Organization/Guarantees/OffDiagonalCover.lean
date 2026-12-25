import CascadeMemory.Organization.Guarantees.Diagnosis
import CascadeMemory.Combinatorics.RectangleCover.SpernerNumber

/-!
# Securing, describing and judging on the off-diagonal table

The exact cover number of the table `r ≠ c` is the rectangle cover number computed in `Combinatorics`
(`coverNum_gapTable`).  With `gapTable_gap`, for `n ≥ 2` the three counts are `2`, that number and `n`, and they
are all different iff `n ≥ 5` (`gapTable_separates_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees
open Combinatorics.RectangleCover.OffDiagonal

theorem coverNum_gapTable (n : ℕ) : coverNum (gapTable n) = coverNumber n := by
  classical
  apply le_antisymm
  · obtain ⟨S⟩ : Nonempty (Cover n (coverNumber n)) := by
      unfold coverNumber; exact Nat.find_spec (p := fun k => Nonempty (Cover n k)) _
    refine (coverNum_le _ (K := Finset.univ.image fun t => (S.R t, S.C t)) fun r c => ?_).trans
      (Finset.card_image_le.trans (by simp))
    simp only [gapTable, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    exact ⟨S.cov r c, fun ⟨t, hr, hc⟩ e => Finset.disjoint_left.1 (S.disj t) hr (e ▸ hc)⟩
  · obtain ⟨K, hK, h⟩ := coverNum_spec (gapTable n)
    let e := K.equivFin.symm
    have hS : Nonempty (Cover n K.card) := ⟨⟨fun t => (e t).1.1, fun t => (e t).1.2, fun t =>
      Finset.disjoint_left.2 fun r hr hc => by simpa [gapTable] using (h r r).2 ⟨_, (e t).2, hr, hc⟩,
      fun r c hrc => by
        obtain ⟨k, hk, hr, hc⟩ := (h r c).1 (by simpa [gapTable] using hrc)
        exact ⟨e.symm ⟨k, hk⟩, by simpa using hr, by simpa using hc⟩⟩⟩
    rw [← hK]
    exact coverNumber_le_iff.2 ((antichainOf_iff _ _).1 ((hasCover_iff_antichain _ _).1 hS))

theorem gapTable_separates_iff (n : ℕ) :
    2 < coverNum (gapTable n) ∧ coverNum (gapTable n) < n ↔ 5 ≤ n := by
  rw [coverNum_gapTable, ← not_le, coverNumber_le_iff]
  constructor
  · rintro ⟨h, hn⟩
    by_contra h5
    have h3 : 3 ≤ n := by simp at h; omega
    have := coverNumber_le_iff.1 (Nat.le_sub_one_of_lt hn)
    interval_cases n <;> simp at this
  · intro h5
    refine ⟨by simp; omega, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Nat.lt_succ_of_le (coverNumber_le_iff.2 (le_trans ?_ (Nat.choose_le_middle 2 m)))
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
    simp only [Nat.add_succ_sub_one]
    nlinarith

end Cascade.Organization.Guarantees
