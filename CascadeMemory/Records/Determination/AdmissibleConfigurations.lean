import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# Which records determine `P(Q)` on admissible configurations

The records on the `R j` determine `P(Q)` over nonnegative laws vanishing off `G` iff `1_Q` agrees on `G` with a sum
`∑ j, f j` where each `f j` depends only on the coordinates in `R j` (`recordsDetermineOn_iff`).  Determination over
signed weights vanishing off `G` is the same condition (`recordsDetermineOn_iff_signed`).  With `G` everything it is a
global decomposition (`recordsDetermine_iff_decomp`), equivalent to the coefficient condition of `recordsDetermine_iff`
(`covered_iff_decomp`).
-/

namespace Cascade.Records.Determination

open Finset
open Reliability (P)

section Admissible

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

theorem recordsDetermineOn_iff [Fintype κ] (G : Set (ι → Bool)) (R : κ → Finset ι)
    (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn G R Q ↔
      ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (f j) (R j)) ∧
        ∀ ω ∈ G, qv Q ω = ∑ j, f j ω := by
  classical
  refine ⟨fun h => ?_, fun ⟨f, hf, hQ⟩ _ _ _ _ hμ hν => P_eq_of_decomp G R Q f hf hQ hμ hν⟩
  obtain ⟨g, hg⟩ := (reading_determines_iff G (LinearMap.pi fun j => recordLaw (res (R j))) (qv Q)).1
    fun μ ν a b c d e => by
      rw [dotProduct, dotProduct, ← P_eq_sum_mul, ← P_eq_sum_mul]; exact h μ ν a b c d fun j => congrFun e j
  refine ⟨fun j ω => g (Pi.single j (record (Pi.single ω 1) (R j))), fun j ω ω' h => ?_, fun ω hω => ?_⟩
  · have e : res (R j) ω = res (R j) ω' := funext fun i => h i i.2
    have : record (Pi.single ω 1) (R j) = record (Pi.single ω' 1) (R j) := by
      funext v
      have k : ∀ ω, record (Pi.single ω 1) (R j) v = if res (R j) ω = v then 1 else 0 := fun ω => by
        rw [record_apply, sum_eq_single ω (fun _ _ h => by simp [h]) (by simp), Pi.single_eq_same]
      rw [k, k, e]
    simp only [this]
  · rw [hg ω hω, ← map_sum, univ_sum_single]; rfl

theorem recordsDetermineOn_iff_signed (G : Set (ι → Bool)) (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn G R Q ↔
      ∀ μ ν : (ι → Bool) → ℚ, (∀ ω, ω ∉ G → μ ω = 0) → (∀ ω, ω ∉ G → ν ω = 0) →
        SameRecords R μ ν → P μ Q = P ν Q := by
  refine ⟨fun h μ ν hμ hν hr => ?_, fun h μ ν _ _ => h μ ν⟩
  -- adding `|μ| + |ν|` to both makes them nonnegative
  have key := h (μ + (|μ| + |ν|)) (ν + (|μ| + |ν|)) (fun ω => ?_) (fun ω => ?_) (fun ω hω => ?_) (fun ω hω => ?_)
    fun j => ?_
  · simpa only [P_eq_sum_mul, Pi.add_apply, add_mul, sum_add_distrib, add_left_inj] using key
  · simp only [Pi.add_apply, Pi.abs_apply]; linarith [neg_abs_le (μ ω), abs_nonneg (ν ω)]
  · simp only [Pi.add_apply, Pi.abs_apply]; linarith [neg_abs_le (ν ω), abs_nonneg (μ ω)]
  · simp [hμ ω hω, hν ω hω]
  · simp [hμ ω hω, hν ω hω]
  · have := hr j
    simp only [record, map_add] at this ⊢
    rw [this]

theorem recordsDetermine_iff_decomp [Fintype κ] (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    RecordsDetermineOn Set.univ R Q ↔
      ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (f j) (R j)) ∧ ∀ ω, qv Q ω = ∑ j, f j ω := by
  rw [recordsDetermineOn_iff]
  simp

theorem covered_iff_decomp [Fintype κ] (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    (∀ T, coeff Q T ≠ 0 → ∃ j, T ⊆ R j) ↔
      ∃ f : κ → (ι → Bool) → ℚ, (∀ j, DependsOn (f j) (R j)) ∧ ∀ ω, qv Q ω = ∑ j, f j ω := by
  rw [← recordsDetermine_iff, recordsDetermine_iff_decomp]

end Admissible

end Cascade.Records.Determination
