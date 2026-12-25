import CascadeMemory.Records.Determination.AdmissibleConfigurations
import CascadeMemory.Records.Determination.LinearReadings
import CascadeMemory.Records.Determination.NormalizedLaws

/-!
# Records at a fixed value, normalized laws, and the laws the records cannot tell apart

At one value of the records, they fix `P(Q)` iff they determine it on the support that value leaves possible
(`fixed_records_determine_iff`); if some law with those records is positive everywhere, this is the coefficient
condition of `recordsDetermine_iff` (`fixed_records_determine_iff_of_pos`).  For normalized laws only the empty set
drops out of the coefficient condition (`recordsDetermine_normalized_iff`).  The signed weights invisible to the records
are spanned by parity measures (`records_eq_zero_iff_mem_span_parity`).  Two weights have the same records on every set
that misses one part iff they differ by a multiple of the parity measure on all the parts (`sameRecords_erase_iff`);
adding `t` times the parity measure on `T` adds `t * coeff Q T` to `P(Q)` (`P_add_smul_parity`).  The single numbers
`P(all of T work)` for listed `T` fix `P(Q)` iff every `T` with nonzero coefficient is listed
(`joint_work_probabilities_determine_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset
open Reliability (P)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

/-- All the records of a weight, as one linear reading. -/
def recordMap (R : κ → Finset ι) :
    ((ι → Bool) → ℚ) →ₗ[ℚ] (∀ j, ((R j → Bool) → ℚ)) :=
  LinearMap.pi fun j => recordLaw (res (R j))

lemma recordMap_eq_iff (R : κ → Finset ι) (μ ν : (ι → Bool) → ℚ) :
    recordMap R μ = recordMap R ν ↔ SameRecords R μ ν :=
  funext_iff

lemma P_eq_dotProduct (w : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) : P w Q = w ⬝ᵥ qv Q :=
  P_eq_sum_mul w Q

theorem fixed_records_determine_iff (R : κ → Finset ι) (Q : (ι → Bool) → Bool)
    (μ₀ : (ι → Bool) → ℚ) (h₀ : ∀ ω, 0 ≤ μ₀ ω) :
    (∀ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ ν ω) → SameRecords R ν μ₀ → P ν Q = P μ₀ Q) ↔
      RecordsDetermineOn (possibleSupport (recordMap R) μ₀) R Q := by
  simp only [RecordsDetermineOn, P_eq_dotProduct, ← recordMap_eq_iff]
  rw [reading_determines_at_iff (recordMap R) (qv Q) μ₀ h₀, ← reading_determines_iff]

theorem fixed_records_determine_iff_of_pos (R : κ → Finset ι) (Q : (ι → Bool) → Bool)
    (μ₀ : (ι → Bool) → ℚ) (h₀ : ∀ ω, 0 < μ₀ ω) :
    (∀ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ ν ω) → SameRecords R ν μ₀ → P ν Q = P μ₀ Q) ↔
      ∀ T, coeff Q T ≠ 0 → ∃ j, T ⊆ R j := by
  rw [fixed_records_determine_iff R Q μ₀ fun ω => (h₀ ω).le, ← recordsDetermine_iff,
    show possibleSupport (recordMap R) μ₀ = Set.univ from
      Set.eq_univ_of_forall fun ω => ⟨μ₀, fun ω => (h₀ ω).le, rfl, (h₀ ω).ne'⟩]

theorem recordsDetermine_normalized_iff (R : κ → Finset ι) (Q : (ι → Bool) → Bool) :
    (∀ μ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → ∑ ω, μ ω = 1 → ∑ ω, ν ω = 1 →
        SameRecords R μ ν → P μ Q = P ν Q) ↔
      ∀ T, T ≠ ∅ → coeff Q T ≠ 0 → ∃ j, T ⊆ R j := by
  -- for normalized laws the record on the empty set is no information
  have h1 : (∀ μ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) → ∑ ω, μ ω = 1 →
      ∑ ω, ν ω = 1 → SameRecords R μ ν → P μ Q = P ν Q) ↔
      RecordsDetermineOn Set.univ (fun o : Option κ => o.elim ∅ R) Q := by
    rw [recordsDetermineOn_iff_normalized]
    refine ⟨fun h μ hμ ν hν _ _ hr => h μ ν hμ.1 hν.1 hμ.2 hν.2 fun j => hr (some j),
      fun h μ ν hμ hν h1 h2 hr => h μ ⟨hμ, h1⟩ ν ⟨hν, h2⟩ (by simp) (by simp) fun o => ?_⟩
    cases o with
    | none =>
      have hmass : ∀ (w : (ι → Bool) → ℚ) (v : (∅ : Finset ι) → Bool), record w ∅ v = ∑ ω, w ω :=
        fun w v => (record_apply _ _ _).trans <| sum_congr rfl fun ω _ => if_pos (Subsingleton.elim _ _)
      funext v; exact (hmass μ v).trans ((h1.trans h2.symm).trans (hmass ν v).symm)
    | some j => exact hr j
  rw [h1, recordsDetermine_iff]
  refine forall_congr' fun T => ⟨fun h hT hc => ?_, fun h hc => ?_⟩
  · obtain ⟨o, ho⟩ := h hc
    cases o with
    | none => exact absurd (subset_empty.1 ho) hT
    | some j => exact ⟨j, ho⟩
  · by_cases hT : T = ∅
    · exact ⟨none, by simp [hT]⟩
    · obtain ⟨j, hj⟩ := h hT hc; exact ⟨some j, hj⟩

theorem weight_eq_sum_parity (d : (ι → Bool) → ℚ) :
    d = ∑ T : Finset ι, P d (allWork T) • parity T := by
  funext ω
  have h1 : d ω = P d fun ω' => decide (ω' = ω) := by simp [P]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, P_expansion]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_comm, ← P_parity]
  congr 1
  simp [P]

theorem records_eq_zero_iff_mem_span_parity (R : κ → Finset ι) (d : (ι → Bool) → ℚ) :
    (∀ j, record d (R j) = 0) ↔ d ∈ Submodule.span ℚ (parity '' {T | ∀ j, ¬ T ⊆ R j}) := by
  constructor
  · intro h
    rw [weight_eq_sum_parity d]
    refine Submodule.sum_mem _ fun T _ => ?_
    by_cases hT : ∃ j, T ⊆ R j
    · obtain ⟨j, hj⟩ := hT
      have : P d (allWork T) = 0 := by
        rw [P_eq_sum_mul, sum_of_dependsOn d (R j) _ (allWork_dependsOn hj), h j]; simp
      rw [this, zero_smul]; exact Submodule.zero_mem _
    · push Not at hT
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)
  · intro h
    have hle : Submodule.span ℚ (parity '' {T | ∀ j, ¬ T ⊆ R j}) ≤
        LinearMap.ker (recordMap R) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨T, hT, rfl⟩
      refine (recordMap_eq_iff R _ 0).2 (fun j => ?_) |>.trans (map_zero _)
      rw [record_parity_eq_zero (hT j)]
      funext v; simp [record]
    intro j
    have := (recordMap_eq_iff R d 0).1 ((LinearMap.mem_ker.1 (hle h)).trans (map_zero _).symm) j
    rw [this]; funext v; simp [record]

theorem sameRecords_erase_iff (μ ν : (ι → Bool) → ℚ) :
    SameRecords (fun i : ι => univ.erase i) ν μ ↔ ∃ t : ℚ, ν = μ + t • parity univ := by
  have hT : {T : Finset ι | ∀ i, ¬ T ⊆ univ.erase i} = {univ} := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, subset_erase, subset_univ, true_and, not_not,
      eq_univ_iff_forall]
  have h := records_eq_zero_iff_mem_span_parity (fun i : ι => univ.erase i) (ν - μ)
  rw [hT, Set.image_singleton, Submodule.mem_span_singleton] at h
  simp only [record, map_sub, sub_eq_zero] at h
  exact h.trans (exists_congr fun t => by rw [eq_comm, sub_eq_iff_eq_add'])

theorem P_add_smul_parity (μ : (ι → Bool) → ℚ) (t : ℚ) (T : Finset ι) (Q : (ι → Bool) → Bool) :
    P (μ + t • parity T) Q = P μ Q + t * coeff Q T := by
  rw [← P_parity, P_eq_dotProduct, P_eq_dotProduct, P_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem joint_work_probabilities_determine_iff (L : Finset (Finset ι)) (Q : (ι → Bool) → Bool) :
    (∀ μ ν : (ι → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) → (∀ ω, 0 ≤ ν ω) →
        (∀ T ∈ L, P μ (allWork T) = P ν (allWork T)) → P μ Q = P ν Q) ↔
      ∀ T, coeff Q T ≠ 0 → T ∈ L := by
  constructor
  · intro h T hT
    let A : ((ι → Bool) → ℚ) →ₗ[ℚ] (L → ℚ) :=
      { toFun := fun μ T => P μ (allWork T)
        map_add' := fun μ ν => by funext T; simp [P_eq_dotProduct, add_dotProduct]
        map_smul' := fun c μ => by funext T; simp [P_eq_dotProduct, smul_dotProduct] }
    obtain ⟨g, hg⟩ := (reading_determines_iff Set.univ A (qv Q)).1 fun μ ν hμ hν _ _ hA => by
      rw [← P_eq_dotProduct, ← P_eq_dotProduct]
      exact h μ ν hμ hν fun T hT => congrFun hA ⟨T, hT⟩
    have := coeff_of_repr Q L (fun T => if hT : T ∈ L then g (Pi.single ⟨T, hT⟩ 1) else 0)
      (fun ω => by
        rw [hg ω trivial, LinearMap.pi_apply_eq_sum_univ g, ← sum_coe_sort L]
        refine sum_congr rfl fun T _ => ?_
        rw [dif_pos T.2, smul_eq_mul, mul_comm]
        congr 1
        · congr 1; funext T'; simp [Pi.single_apply, eq_comm]
        · simp [A, P_eq_dotProduct]) T
    by_contra hn
    exact hT (by rw [this, if_neg hn])
  · intro h μ ν _ _ hr
    rw [P_expansion, P_expansion]
    refine sum_congr rfl fun T _ => ?_
    by_cases hc : coeff Q T = 0
    · simp [hc]
    · rw [hr T (h T hc)]

end Cascade.Records.Determination
