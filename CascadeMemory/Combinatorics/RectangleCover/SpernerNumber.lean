import CascadeMemory.Combinatorics.RectangleCover.OffDiagonal
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The rectangle cover number of the off-diagonal table, for every size

By Sperner's theorem `k` rectangles cover the `n × n` off-diagonal table iff `n ≤ C(k, ⌊k/2⌋)` (`coverNumber_le_iff`;
the identity is de Caen, Gregory and Pullman's).  For `n = 2, …, 6` the values are `2, 3, 4, 4, 4`
(`coverNumber_small`).  Hence for `n ≥ 2` the number `c` satisfies `n ≤ 2 ^ c ≤ 2 c n`: it is `log₂ n` up to a term of
order `log₂ c` (`coverNumber_log_bounds`).
-/

set_option autoImplicit false

namespace Cascade.Combinatorics.RectangleCover.OffDiagonal

theorem antichainOf_iff (n k : ℕ) : AntichainOf n k ↔ n ≤ k.choose (k / 2) := by
  constructor
  · rintro ⟨f, hf⟩
    have hinj : Function.Injective f := fun r c h => by_contra fun hrc => hf r c hrc h.subset
    have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (Finset.univ.image f)) := by
      intro s hs t ht hst
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ht
      exact hf r c fun e => hst (e ▸ rfl)
    simpa [Finset.card_image_of_injective _ hinj] using hanti.sperner
  · intro h
    obtain ⟨g⟩ : Nonempty (Fin n ↪ (Finset.univ : Finset (Fin k)).powersetCard (k / 2)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h)
    refine ⟨fun i => (g i).1, fun r c hrc hsub => hrc (g.injective (Subtype.ext ?_))⟩
    have hr := (Finset.mem_powersetCard.1 (g r).2).2
    have hc := (Finset.mem_powersetCard.1 (g c).2).2
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

theorem coverNumber_le_iff {n k : ℕ} : coverNumber n ≤ k ↔ n ≤ k.choose (k / 2) := by
  classical
  rw [← antichainOf_iff, coverNumber, Nat.find_le_iff]
  exact ⟨fun ⟨m, hm, h⟩ => antichain_mono_k hm ((hasCover_iff_antichain n m).1 h),
    fun h => ⟨k, le_rfl, (hasCover_iff_antichain n k).2 h⟩⟩

theorem coverNumber_eq_iff {n k : ℕ} :
    coverNumber n = k + 1 ↔ n ≤ (k + 1).choose ((k + 1) / 2) ∧ k.choose (k / 2) < n := by
  rw [← coverNumber_le_iff, ← not_le, ← coverNumber_le_iff]; omega

theorem coverNumber_small : coverNumber 2 = 2 ∧ coverNumber 3 = 3 ∧ coverNumber 4 = 4 ∧ coverNumber 5 = 4 ∧
    coverNumber 6 = 4 := by
  simp only [coverNumber_eq_iff (k := 1), coverNumber_eq_iff (k := 2), coverNumber_eq_iff (k := 3)]; decide

theorem coverNumber_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 ^ coverNumber n ∧ 2 ^ coverNumber n ≤ 2 * coverNumber n * n := by
  refine ⟨(coverNumber_le_iff.1 le_rfl).trans (Nat.choose_le_two_pow _ _), ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, coverNumber n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := coverNumber_le_iff.1 h.le
    simp at this; omega
  have hlt : m.choose (m / 2) < n := not_le.1 fun h => by have := coverNumber_le_iff.2 h; omega
  have hsum : 2 ^ m ≤ (m + 1) * m.choose (m / 2) := by
    rw [← Nat.sum_range_choose]
    simpa using Finset.sum_le_card_nsmul (Finset.range (m + 1)) _ _ fun r _ => Nat.choose_le_middle r m
  rw [hm, pow_succ]
  nlinarith

end Cascade.Combinatorics.RectangleCover.OffDiagonal
