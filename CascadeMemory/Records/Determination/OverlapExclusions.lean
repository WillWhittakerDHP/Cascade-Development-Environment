import CascadeMemory.Records.Determination.FixedRecordValues

/-!
# Two routes seen by two overlapping records: exclusions and improvements

`Q0 = AB ∨ CD` is fixed by the records on `ABC` and `BCD` exactly when, with `B` and `C` both working, one of
the four states of `(A, D)` is excluded (`Q0_determinedOn_iff`).  Records in which `B` and `C` never work together also
fix it (`Q0_determined_at_disjoint_overlap`).

When the improved installation is determined, the gain is determined iff the original is
(`improvement_determined_iff`).  The gain from `Q0` to `Q1` has coefficient 1 on all four parts, so no records on
proper subsets fix it (`crossover_gain_not_determined`), although two of them fix `Q1` (`Q1_determined_R2`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset
open Reliability (P)

theorem Q0_determinedOn_iff (G : Set (Fin 4 → Bool)) :
    RecordsDetermineOn G R2 Q0 ↔ ∃ a d, ![a, true, true, d] ∉ G := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨f, hf, hQ⟩ := (recordsDetermineOn_iff G R2 Q0).1 h
    have h0 : ∀ a d d', f 0 ![a, true, true, d] = f 0 ![a, true, true, d'] := fun a d d' =>
      hf 0 (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide))
    have h1 : ∀ a a' d, f 1 ![a, true, true, d] = f 1 ![a', true, true, d] := fun a a' d =>
      hf 1 (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide))
    have e := fun a d => hQ _ (hn a d)
    simp only [Fin.sum_univ_two, qv, Q0] at e
    have a1 := e false false
    have a2 := e false true
    have a3 := e true false
    have a4 := e true true
    simp at a1 a2 a3 a4
    linarith [h0 false false true, h0 true false true, h1 false true false, h1 false true true]
  · rintro ⟨a, d, hG⟩
    -- the product `[A][D]` splits into a function of `A` and a function of `D` off the excluded pair
    let b : Bool → ℚ := fun x => if x then 1 else 0
    refine (recordsDetermineOn_iff G R2 Q0).2 ⟨
      ![fun ω => b (ω 0) * b (ω 1) - b (ω 1) * b (ω 2) * (b (ω 0) * b (!d) - b (!a) * b (!d)),
        fun ω => b (ω 2) * b (ω 3) - b (ω 1) * b (ω 2) * (b (ω 3) * b (!a))], ?_, ?_⟩
    · intro j ω ω' h
      fin_cases j
      · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); simp_all
      · have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide); simp_all
    · intro ω hω
      have hne : ω ≠ ![a, true, true, d] := fun e => hG (e ▸ hω)
      have e : ω = ![ω 0, ω 1, ω 2, ω 3] := by funext i; fin_cases i <;> rfl
      rw [e] at hne ⊢
      revert hne
      generalize ω 0 = x; generalize ω 1 = y; generalize ω 2 = z; generalize ω 3 = t
      simp only [Fin.sum_univ_two, qv, Q0, b]
      cases a <;> cases d <;> cases x <;> cases y <;> cases z <;> cases t <;> simp

theorem Q0_determined_at_disjoint_overlap (μ ν : (Fin 4 → Bool) → ℚ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (hr : SameRecords R2 μ ν) (h0 : P μ (allWork {1, 2}) = 0) :
    P μ Q0 = P ν Q0 := by
  have h0' : P ν (allWork {1, 2}) = 0 := by
    rw [← h0, P_eq_sum_mul, P_eq_sum_mul,
      sum_of_dependsOn _ (R2 0) _ (allWork_dependsOn (by decide)),
      sum_of_dependsOn _ (R2 0) _ (allWork_dependsOn (by decide)), hr 0]
  have hz : ∀ w : (Fin 4 → Bool) → ℚ, (∀ ω, 0 ≤ w ω) → P w (allWork {1, 2}) = 0 →
      ∀ ω, ω ∉ {ω : Fin 4 → Bool | ¬ (ω 1 = true ∧ ω 2 = true)} → w ω = 0 := by
    intro w hw h ω hω
    have := (sum_eq_zero_iff_of_nonneg fun ω _ => by split_ifs <;> simp [hw]).1 h ω (mem_univ ω)
    simpa [allWork_pair, show ω 1 = true ∧ ω 2 = true by simpa using hω] using this
  exact (Q0_determinedOn_iff _).2 ⟨true, true, by simp⟩ μ ν hμ hν (hz μ hμ h0) (hz ν hν h0') hr

section Improvement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P_improvement (w : (ι → Bool) → ℚ) {Q Q' : (ι → Bool) → Bool}
    (h : ∀ ω, Q ω = true → Q' ω = true) : P w (fun ω => Q' ω && !Q ω) = P w Q' - P w Q := by
  unfold P
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have := h ω
  cases hQ : Q ω <;> cases hQ' : Q' ω <;> simp_all

theorem improvement_determined_iff {κ : Type*} (G : Set (ι → Bool)) (R : κ → Finset ι)
    {Q Q' : (ι → Bool) → Bool} (h : ∀ ω, Q ω = true → Q' ω = true)
    (hQ' : RecordsDetermineOn G R Q') :
    RecordsDetermineOn G R (fun ω => Q' ω && !Q ω) ↔ RecordsDetermineOn G R Q := by
  refine forall_congr' fun μ => forall_congr' fun ν => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => forall_congr' fun e => ?_
  rw [P_improvement μ h, P_improvement ν h, hQ' μ ν a b c d e, sub_right_inj]

end Improvement

theorem crossover_gain_not_determined {κ : Type*} (R : κ → Finset (Fin 4)) (hR : ∀ j, R j ≠ univ) :
    ¬ RecordsDetermineOn Set.univ R fun ω => Q1 ω && !Q0 ω := by
  refine not_determined_of_coeff_univ ?_ R hR
  rw [← P_parity, P_improvement _ (by unfold Q0 Q1; decide), P_parity, P_parity, coeff_Q0_univ,
    coeff_of_repr Q1 _ _ Q1_repr, if_neg (by decide)]
  norm_num

end Cascade.Records.Determination
