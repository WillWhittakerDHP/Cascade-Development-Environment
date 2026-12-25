import CascadeMemory.RankedRuns.Field.Basic

/-!
# Which explanations some positive report weights make best under a graded law

Each explanation `h` has a fixed law cost `l h` and violates the reports `V h`; only the report weights vary.
An explanation of finite law cost is best for some positive natural weights iff every explanation that violates a subset
of its reports costs the law at least one more for each report saved (`exists_mem_best_gradedRank_iff`). It is best for
some positive rational weights iff it is Pareto-minimal in violated reports and law cost
(`exists_mem_best_rational_iff`, where the weights are written `w j / N` and the law cost is multiplied by `N` instead).
Pareto-minimality is not enough for natural weights (`pareto_not_best_natural`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.Parsimony

open Set

variable {H J : Type*} [DecidableEq J]

/-- Law cost plus the weights of the violated reports. -/
def gradedRank (l : H → ℕ∞) (V : H → Finset J) (w : J → ℕ) (h : H) : ℕ∞ :=
  l h + (∑ j ∈ V h, w j : ℕ)

theorem exists_mem_best_gradedRank_iff (l : H → ℕ∞) (V : H → Finset J) (h : H) :
    (∃ w : J → ℕ, (∀ j, 0 < w j) ∧ h ∈ Best (gradedRank l V w)) ↔
      l h < ⊤ ∧ ∀ h', V h' ⊆ V h → l h + (V h \ V h').card ≤ l h' := by
  constructor
  · rintro ⟨w, hw, hf, hb⟩
    refine ⟨le_self_add.trans_lt hf, fun h' hs => ?_⟩
    have hle := hb h'
    have hc : (V h \ V h').card ≤ ∑ j ∈ V h \ V h', w j := by
      simpa using Finset.card_nsmul_le_sum _ w 1 fun j _ => hw j
    simp only [gradedRank] at hle
    rw [← Finset.sum_sdiff hs, Nat.cast_add, ← add_assoc] at hle
    exact (by gcongr : _ ≤ _).trans ((ENat.add_le_add_iff_right (ENat.coe_ne_top _)).1 hle)
  · rintro ⟨hf, hm⟩
    lift l h to ℕ using hf.ne with n hn
    refine ⟨fun j => if j ∈ V h then 1 else n + (V h).card + 1, fun j => by dsimp; split_ifs <;> omega, ?_⟩
    have hs : ∑ j ∈ V h, (if j ∈ V h then 1 else n + (V h).card + 1) = (V h).card := by
      rw [Finset.sum_congr rfl fun j hj => if_pos hj]; simp
    refine ⟨?_, fun h' => ?_⟩ <;> simp only [Feasible, gradedRank, mem_ofPred_eq, hs, ← hn]
    · exact_mod_cast ENat.coe_lt_top _
    by_cases hsub : V h' ⊆ V h
    · rw [Finset.sum_congr rfl fun j hj => if_pos (hsub hj), Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_sdiff_add_card_eq_card hsub, Nat.cast_add, ← add_assoc]
      gcongr
      exact hm h' hsub
    · obtain ⟨j, hj', hj⟩ := Finset.not_subset.1 hsub
      have := Finset.single_le_sum (f := fun j => if j ∈ V h then 1 else n + (V h).card + 1)
        (fun _ _ => Nat.zero_le _) hj'
      simp only [if_neg hj] at this
      exact le_add_left (by exact_mod_cast (by omega : n + (V h).card ≤ _))

theorem exists_mem_best_rational_iff (l : H → ℕ∞) (V : H → Finset J) (h : H) :
    (∃ (N : ℕ) (w : J → ℕ), 0 < N ∧ (∀ j, 0 < w j) ∧ h ∈ Best (gradedRank (fun h => N * l h) V w)) ↔
      l h < ⊤ ∧ ∀ h', V h' ⊆ V h → l h' ≤ l h → V h' = V h ∧ l h' = l h := by
  constructor
  · rintro ⟨N, w, hN, hw, hb⟩
    have hN' : (N : ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
    obtain ⟨hf, hm⟩ := (exists_mem_best_gradedRank_iff _ V h).1 ⟨w, hw, hb⟩
    have hl : l h < ⊤ := lt_top_iff_ne_top.2 fun ht => by simp [ht, ENat.mul_top hN'] at hf
    refine ⟨hl, fun h' hs hle => ?_⟩
    have h1 := hm h' hs
    have h2 : (N : ℕ∞) * l h' ≤ N * l h := by gcongr
    have h3 : (V h \ V h').card = 0 := by
      have := (ENat.add_le_add_iff_left hf.ne).1 ((h1.trans h2).trans (add_zero _).ge)
      exact_mod_cast nonpos_iff_eq_zero.1 this
    refine ⟨hs.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h3)), hle.antisymm ?_⟩
    rw [h3, Nat.cast_zero, add_zero] at h1
    exact (ENat.mul_le_mul_left_iff hN' (ENat.coe_ne_top N)).1 h1
  · rintro ⟨hf, hm⟩
    refine ⟨(V h).card + 1, (exists_mem_best_gradedRank_iff _ V h).2 ⟨?_, fun h' hs => ?_⟩ |>.imp
      fun w hw => ⟨Nat.succ_pos _, hw⟩⟩
    · exact WithTop.mul_lt_top (ENat.coe_lt_top _) hf
    rcases le_or_gt (l h') (l h) with hle | hlt
    · simp [hm h' hs hle]
    · calc ((V h).card + 1 : ℕ) * l h + ((V h \ V h').card : ℕ∞)
          ≤ ((V h).card + 1 : ℕ) * l h + ((V h).card + 1 : ℕ) := by
            gcongr; exact (Finset.card_le_card Finset.sdiff_subset).trans (Nat.le_succ _)
        _ = ((V h).card + 1 : ℕ) * (l h + 1) := by rw [mul_add, mul_one]
        _ ≤ _ := by gcongr; exact Order.add_one_le_of_lt hlt

theorem pareto_not_best_natural :
    let l : Bool → ℕ∞ := fun b => if b then 0 else 1
    let V : Bool → Finset (Fin 2) := fun b => if b then Finset.univ else ∅
    (l true < ⊤ ∧ ∀ h', V h' ⊆ V true → l h' ≤ l true → V h' = V true ∧ l h' = l true) ∧
      ¬ ∃ w : Fin 2 → ℕ, (∀ j, 0 < w j) ∧ true ∈ Best (gradedRank l V w) := by
  refine ⟨by simp, fun h => ?_⟩
  simpa using ((exists_mem_best_gradedRank_iff _ _ _).1 h).2 false (by simp)

end Cascade.RankedRuns.Field.Parsimony
