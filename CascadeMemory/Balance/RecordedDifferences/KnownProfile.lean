import CascadeMemory.Balance.RecordedDifferences.WindowFeasibility
import CascadeMemory.Balance.RecordedDifferences.RepeatedContributors

/-!
# Contributors throughout a set of intervals when the omitted outflow of each is known

In interval `i` of `I` the `k` branches share a known outflow `h i`, each passing between `0` and `c i`. With
`0 < c i` and `0 ≤ h i ≤ k * c i`, the least number of branches contributing in every interval of `I` is
`∑ i ∈ I, ⌈h i / c i⌉₊ - (#I - 1) * k`, or `0` if that is negative (`isLeast_contributors_of_profile`). At least that
many contribute even if some shares are negative (`le_card_contributors`). The outflows need not fix which branches
contribute or how many: two branches of cap `1` can pass `1` with any nonempty set of contributors
(`exists_shares_contributors_iff`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

section

variable {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F] {k : ℕ} {I : Finset ι}
  {c h : ι → F}

theorem le_card_contributors (hc : ∀ i ∈ I, 0 < c i) {x : ι → Fin k → F} (b : ∀ i ∈ I, ∀ j, x i j ≤ c i)
    (s : ∀ i ∈ I, ∑ j, x i j = h i) : ∑ i ∈ I, ⌈h i / c i⌉₊ + k - #I * k ≤ #{j | ∀ i ∈ I, 0 < x i j} := by
  classical
  have h1 := sum_le_sum fun i hi => ceil_le_card (hc i hi) (b i hi) (s i hi)
  have h2 := card_inf_ge I fun i => ({j | 0 < x i j} : Finset (Fin k))
  rw [show (I.inf fun i => ({j | 0 < x i j} : Finset (Fin k))) = ({j | ∀ i ∈ I, 0 < x i j} : Finset (Fin k)) by
    ext j; simp [mem_inf], sub_mul, one_mul] at h2
  zify at h1
  rw [Nat.sub_le_iff_le_add]
  exact_mod_cast (by linarith : (∑ i ∈ I, (⌈h i / c i⌉₊ : ℤ)) + k ≤ #{j | ∀ i ∈ I, 0 < x i j} + #I * k)

theorem isLeast_contributors_of_profile (hc : ∀ i ∈ I, 0 < c i) (hh : ∀ i ∈ I, 0 ≤ h i ∧ h i ≤ k * c i) :
    IsLeast {t | ∃ x : ι → Fin k → F, (∀ i ∈ I, x i ∈ Shares k (c i) (h i)) ∧ #{j | ∀ i ∈ I, 0 < x i j} = t}
      (∑ i ∈ I, ⌈h i / c i⌉₊ + k - #I * k) := by
  classical
  have lower : ∀ x : ι → Fin k → F, (∀ i ∈ I, x i ∈ Shares k (c i) (h i)) → _ := fun x hx =>
    le_card_contributors hc (fun i hi j => ((hx i hi).1 j).2) fun i hi => (hx i hi).2
  refine ⟨?_, fun t ⟨x, hx, e⟩ => e ▸ lower x hx⟩
  obtain ⟨B, hB, e⟩ := exists_sharp_inter (k := k) I (fun i => ⌈h i / c i⌉₊) fun i hi =>
    Nat.ceil_le.2 ((div_le_iff₀ (hc i hi)).2 (hh i hi).2)
  have ex : ∀ i, ∃ x : Fin k → F, i ∈ I → x ∈ Shares k (c i) (h i) ∧ ∀ j, 0 < x j → j ∈ B i := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨x, hx, -, h'⟩ := equal_shares (a := 0) (S := B i) (hc i hi).le (hh i hi).1
        (by simpa using (hh i hi).1) (by rw [hB i hi, ← div_le_iff₀ (hc i hi)]; exact Nat.le_ceil _)
      exact ⟨x, fun _ => ⟨hx, fun j hj => ((h' j).1 hj).1⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using ex
  refine ⟨x, fun i hi => (hx i hi).1, le_antisymm ?_ (lower x fun i hi => (hx i hi).1)⟩
  exact e ▸ card_le_card fun j hj => mem_inf.2 fun i hi => (hx i hi).2 j ((mem_filter.1 hj).2 i hi)

end

theorem exists_shares_contributors_iff (S : Finset (Fin 2)) :
    (∃ x ∈ Shares 2 (1 : ℚ) 1, ({j | 0 < x j} : Finset (Fin 2)) = S) ↔ S.Nonempty := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra h
    have := (card_contributors_bounds (a := 0) hx fun _ h => h.le).2
    rw [not_nonempty_iff_eq_empty.1 h] at this
    norm_num at this
  · intro h
    have h1 : (1 : ℚ) ≤ #S := by exact_mod_cast h.card_pos
    obtain ⟨x, hx, -, h'⟩ := equal_shares (a := 0) (S := S) zero_le_one (zero_le_one' ℚ) (by simp) (by simpa using h1)
    exact ⟨x, hx, by ext j; simp [h']⟩

end Cascade.Balance.RecordedDifferences
