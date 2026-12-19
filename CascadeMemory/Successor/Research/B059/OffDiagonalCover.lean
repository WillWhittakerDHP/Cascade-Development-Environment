import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Rectangle (biclique) cover number of the n × n off-diagonal table (B059)

The table is `M r c := r ≠ c` on `Fin n × Fin n`.  A rectangle inside its 1-entries is a pair
`R × C` of row and column sets with `R ∩ C = ∅`.  A cover by `k` rectangles covers every
off-diagonal cell.  `coverNumber n` is the least such `k`.

* `hasCover_iff_antichain`: a cover by `k` rectangles exists iff there are `n` pairwise
  ⊆-incomparable subsets of `Fin k` (the standard reduction: row `r` ↦ the rectangles using `r`
  as a row).
* `coverNumber_two` … `coverNumber_six`: the values 2, 3, 4, 4, 4 for n = 2..6, decided.
* `coverNumber_eq_sperner_small`: for n = 2..6 these equal the least `k` with
  `n ≤ C(k, ⌊k/2⌋)`.  Only these five cases are proved; the general identity (de Caen, Gregory
  and Pullman, via Sperner's theorem) is not formalized here.
-/

namespace B059.OffDiagonalCover

/-- A cover of the off-diagonal `n × n` table by `k` rectangles. -/
structure Cover (n k : ℕ) where
  R : Fin k → Finset (Fin n)
  C : Fin k → Finset (Fin n)
  disj : ∀ t, Disjoint (R t) (C t)
  cov : ∀ r c : Fin n, r ≠ c → ∃ t, r ∈ R t ∧ c ∈ C t

/-- `n` pairwise ⊆-incomparable subsets of `Fin k` (indexed, so distinct indices). -/
def AntichainOf (n k : ℕ) : Prop := ∃ f : Fin n → Finset (Fin k), ∀ r c, r ≠ c → ¬ f r ⊆ f c

/-- A cover by `k` rectangles exists iff there are `n` pairwise ⊆-incomparable subsets of `Fin k`. -/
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

/-- Fewer rows: restrict a cover. -/
theorem antichain_mono_n {m n k : ℕ} (h : m ≤ n) : AntichainOf n k → AntichainOf m k := by
  rintro ⟨f, hf⟩
  refine ⟨fun r => f (Fin.castLE h r), fun r c hrc => hf _ _ ?_⟩
  intro e; exact hrc (Fin.castLE_injective h e)

/-- More rectangles: an unused rectangle may be added. -/
theorem antichain_mono_k {n k k' : ℕ} (h : k ≤ k') : AntichainOf n k → AntichainOf n k' := by
  rintro ⟨f, hf⟩
  refine ⟨fun r => (f r).map (Fin.castLEEmb h), fun r c hrc hsub => hf r c hrc ?_⟩
  exact (Finset.map_subset_map).1 hsub

/-- `n` singletons form an antichain: the table always has a cover by `n` rectangles. -/
theorem antichain_self (n : ℕ) : AntichainOf n n :=
  ⟨fun i => {i}, fun _ _ hrc h => hrc (Finset.singleton_subset_singleton.1 h)⟩

open Classical in
/-- The rectangle (biclique) cover number of the `n × n` off-diagonal table. -/
noncomputable def coverNumber (n : ℕ) : ℕ :=
  Nat.find (⟨n, (hasCover_iff_antichain n n).2 (antichain_self n)⟩ : ∃ k, Nonempty (Cover n k))

theorem coverNumber_eq {n k : ℕ} (h1 : AntichainOf n k) (h0 : ¬ AntichainOf n (k - 1))
    (hk : 0 < k) : coverNumber n = k := by
  classical
  unfold coverNumber
  rw [Nat.find_eq_iff]
  refine ⟨(hasCover_iff_antichain n k).2 h1, fun j hj hc => h0 ?_⟩
  exact antichain_mono_k (by omega) ((hasCover_iff_antichain n j).1 hc)

/-! ## Finite facts, decided -/

/-- The six 2-subsets of `Fin 4`. -/
def sixPairs : Fin 6 → Finset (Fin 4) :=
  ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

theorem antichain_6_4 : AntichainOf 6 4 := ⟨sixPairs, by decide +kernel⟩

theorem not_antichain_2_1 : ¬ AntichainOf 2 1 := by unfold AntichainOf; decide

theorem not_antichain_3_2 : ¬ AntichainOf 3 2 := by unfold AntichainOf; decide

set_option maxRecDepth 100000 in
/-- No four pairwise incomparable subsets of a 3-set (4096 assignments checked by the
kernel). -/
theorem not_antichain_4_3 : ¬ AntichainOf 4 3 := by unfold AntichainOf; decide +kernel

theorem coverNumber_two : coverNumber 2 = 2 :=
  coverNumber_eq (antichain_self 2) not_antichain_2_1 (by decide)

theorem coverNumber_three : coverNumber 3 = 3 :=
  coverNumber_eq (antichain_self 3) not_antichain_3_2 (by decide)

theorem coverNumber_four : coverNumber 4 = 4 :=
  coverNumber_eq (antichain_self 4) not_antichain_4_3 (by decide)

theorem coverNumber_five : coverNumber 5 = 4 :=
  coverNumber_eq (antichain_mono_n (by decide) antichain_6_4)
    (fun h => not_antichain_4_3 (antichain_mono_n (by decide) h)) (by decide)

theorem coverNumber_six : coverNumber 6 = 4 :=
  coverNumber_eq antichain_6_4
    (fun h => not_antichain_4_3 (antichain_mono_n (by decide) h)) (by decide)

/-- For n = 2..6 the cover number is the least `k` with `n ≤ C(k, ⌊k/2⌋)`: stated as
`n ≤ C(c, ⌊c/2⌋)` and `C(j, ⌊j/2⌋) < n` for every `j < c`, where `c = coverNumber n`. -/
theorem coverNumber_eq_sperner_small :
    ∀ n ∈ ({2, 3, 4, 5, 6} : Finset ℕ),
      n ≤ Nat.choose (coverNumber n) (coverNumber n / 2) ∧
        ∀ j < coverNumber n, Nat.choose j (j / 2) < n := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rw [coverNumber_two]; decide
  · rw [coverNumber_three]; decide
  · rw [coverNumber_four]; decide
  · rw [coverNumber_five]; decide
  · rw [coverNumber_six]; decide

end B059.OffDiagonalCover
