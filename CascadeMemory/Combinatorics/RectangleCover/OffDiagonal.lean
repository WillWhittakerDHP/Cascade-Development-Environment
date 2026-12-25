import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Rectangle (biclique) cover number of the n × n off-diagonal table

The table is `M r c := r ≠ c` on `Fin n × Fin n`.  A rectangle inside its 1-entries is a pair
`R × C` of row and column sets with `R ∩ C = ∅`.  A cover by `k` rectangles covers every
off-diagonal cell.  `coverNumber n` is the least such `k`.

* `hasCover_iff_antichain`: a cover by `k` rectangles exists iff there are `n` pairwise
  ⊆-incomparable subsets of `Fin k` (row `r` ↦ the rectangles using `r` as a row).
* For every `n` the cover number is the least `k` with `n ≤ C(k, ⌊k/2⌋)` (de Caen, Gregory and Pullman,
  via Sperner's theorem): `coverNumber_le_iff` in `SpernerNumber.lean`.
-/

namespace Cascade.Combinatorics.RectangleCover.OffDiagonal

/-- A cover of the off-diagonal `n × n` table by `k` rectangles. -/
structure Cover (n k : ℕ) where
  R : Fin k → Finset (Fin n)
  C : Fin k → Finset (Fin n)
  disj : ∀ t, Disjoint (R t) (C t)
  cov : ∀ r c : Fin n, r ≠ c → ∃ t, r ∈ R t ∧ c ∈ C t

/-- `n` pairwise ⊆-incomparable subsets of `Fin k` (indexed, so distinct indices). -/
def AntichainOf (n k : ℕ) : Prop := ∃ f : Fin n → Finset (Fin k), ∀ r c, r ≠ c → ¬ f r ⊆ f c

theorem hasCover_iff_antichain (n k : ℕ) : Nonempty (Cover n k) ↔ AntichainOf n k := by
  constructor
  · rintro ⟨S⟩
    refine ⟨fun r => Finset.univ.filter (fun t => r ∈ S.R t), fun r c hrc hsub => ?_⟩
    obtain ⟨t, hr, hc⟩ := S.cov r c hrc
    have : t ∈ Finset.univ.filter (fun t => c ∈ S.R t) := hsub (by simp [hr])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Finset.disjoint_left.1 (S.disj t) this hc
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun t => Finset.univ.filter (fun i => t ∈ f i),
      fun t => Finset.univ.filter (fun i => t ∉ f i), ?_, ?_⟩⟩
    · intro t
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact hi' hi
    · intro r c hrc
      obtain ⟨t, ht, ht'⟩ := Finset.not_subset.1 (hf r c hrc)
      exact ⟨t, by simp [ht], by simp [ht']⟩

theorem antichain_mono_k {n k k' : ℕ} (h : k ≤ k') : AntichainOf n k → AntichainOf n k' := by
  rintro ⟨f, hf⟩
  refine ⟨fun r => (f r).map (Fin.castLEEmb h), fun r c hrc hsub => hf r c hrc ?_⟩
  exact (Finset.map_subset_map).1 hsub

theorem antichain_self (n : ℕ) : AntichainOf n n :=
  ⟨fun i => {i}, fun _ _ hrc h => hrc (Finset.singleton_subset_singleton.1 h)⟩

open Classical in
/-- The rectangle (biclique) cover number of the `n × n` off-diagonal table. -/
noncomputable def coverNumber (n : ℕ) : ℕ :=
  Nat.find (⟨n, (hasCover_iff_antichain n n).2 (antichain_self n)⟩ : ∃ k, Nonempty (Cover n k))

end Cascade.Combinatorics.RectangleCover.OffDiagonal
