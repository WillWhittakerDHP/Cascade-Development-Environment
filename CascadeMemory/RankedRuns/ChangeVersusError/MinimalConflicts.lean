import CascadeMemory.RankedRuns.ChangeVersusError.Diagnosis
import CascadeMemory.RankedRuns.ChangeVersusError.GeneralPlausibility
import CascadeMemory.Withdrawal.Exclusion

/-!
# Conflicts among reports and steps, and which kind of diagnosis is least

Read each component as a description of a run: "report `j` holds" or "the subject does not change at step `i`". The
weak diagnoses are the sets of descriptions that meet every minimal set of descriptions no run satisfies together
(`isWeakDiagnosis_iff_meets_supports`). Under a change-only law, some most plausible run has its abnormal set in a class
`D` iff some diagnosis in `D` weighs no more than any diagnosis outside `D` (`exists_mostPlausible_abnormal_mem_iff`).
The most plausible runs can differ in the step at which the subject changes (`change_date_open`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Diagnosis

open Support

theorem isWeakDiagnosis_iff_meets_supports {W J : Type} [Fintype J] {n : ℕ} (r : J → Report W n)
    (Δ : Finset (J ⊕ Fin n)) :
    IsWeakDiagnosis r Δ ↔ ∀ S, IsSupport Set.univ (fun x (h : Run W n) => x ∉ abnormal r h) id Set.univ Set.univ S →
      (S ∩ ↑Δ).Nonempty := by
  classical
  have key := Withdrawal.exclusion_dies_iff (base := Set.univ) (prem := fun x (h : Run W n) => x ∉ abnormal r h)
    (q := id) (X := Set.univ) (Withdrawal.minComplete_of_finite _ Set.finite_univ) ↑Δ
  rw [← key]
  simp only [Excludes, fam, IsWeakDiagnosis, Finset.subset_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_sdiff, Finset.mem_coe, not_true, imp_false, not_forall, not_not]
  exact exists_congr fun h => by push Not; exact forall_congr' fun x => not_imp_not.symm

variable {W J : Type*} [Fintype J] {n : ℕ} {c : Law W n} {s : Fin n → ℕ∞} {r : J → Report W n}

theorem exists_mostPlausible_abnormal_mem_iff (hc : ChangeOnly c s) (D : Set (Finset (J ⊕ Fin n))) :
    (∃ h F, MostPlausible c r h F ∧ abnormal r h ∈ D) ↔
      ∃ Δ ∈ D, IsDiagnosis r Δ ∧ ∀ Δ' ∉ D, IsDiagnosis r Δ' → weight r s Δ ≤ weight r s Δ' := by
  have h := exists_least_mem_iff (rank c r) (abnormal r ⁻¹' D)
  simp only [rank_eq_weight hc, Set.mem_preimage] at h
  constructor
  · rintro ⟨h, F, hm, hD⟩
    exact ⟨_, hD, ⟨h, rfl⟩, fun Δ' _ => ((mostPlausible_iff_minDiagnosis hc h F).1 hm).2.2 Δ'⟩
  · rintro ⟨_, hD, ⟨x, rfl⟩, hle⟩
    obtain ⟨y, hy, hm⟩ := h.2 ⟨⟨x, hD⟩, fun y hy => ⟨x, hD, hle _ hy ⟨y, rfl⟩⟩⟩
    exact ⟨y, _, mostPlausible_iff.2 ⟨rfl, fun z => by simpa only [rank_eq_weight hc] using hm z⟩, hy⟩

theorem change_date_open :
    best (fun _ a b => if a = b then 0 else 1 : Law Bool 2)
      (fun b : Bool => if b then ⟨2, {false}, 2⟩ else ⟨0, {true}, 2⟩) =
      {![true, false, false], ![true, true, false]} := by
  ext h
  simp only [best, rank, stepCost, pen, Fintype.sum_bool, Fin.sum_univ_two, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_insert_iff, if_true, Bool.false_eq_true, if_false]
  revert h; decide

end Cascade.RankedRuns.Diagnosis
