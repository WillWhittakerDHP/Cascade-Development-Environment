import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# When an explanation declaring a given set of reports false is most plausible

For any family of dated reports, any number of times and any law, group the runs by the reports they
falsify. Rejecting exactly `F` costs the prices of `F` plus the cheapest run falsifying exactly `F`, and the
comparison of these sums over the sets `F` decides which rejections are most plausible (`exists_mostPlausible_iff`).
At `F = ∅` this decides whether some most plausible explanation rejects no report.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} {n : ℕ}

/-- Least step cost of a run that falsifies exactly the reports in `F` (`⊤` if there is none). -/
noncomputable def leastStepCost (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) (F : Finset J) : ℕ∞ :=
  ⨅ h : {h // Consistent r h F}, stepCost c h.1

variable {c : RankedRuns.Law W n} {r : J → RankedRuns.Report W n}

theorem exists_mostPlausible_iff (F : Finset J) :
    (∃ h, MostPlausible c r h F) ↔ (∃ h, Consistent r h F) ∧
      ∀ F', errCost r F + leastStepCost c r F ≤ errCost r F' + leastStepCost c r F' := by
  constructor
  · rintro ⟨h, hF, hb⟩
    refine ⟨⟨h, hF⟩, fun F' => ?_⟩
    have h1 : errCost r F + leastStepCost c r F ≤ cost c r h F := by
      rw [cost, add_comm]; gcongr; exact iInf_le (fun h : {h // Consistent r h F} => stepCost c h.1) ⟨h, hF⟩
    rw [leastStepCost.eq_def c r F', ENat.add_iInf]
    exact le_iInf fun h' => h1.trans ((hb h' F' h'.2).trans (add_comm _ _).le)
  · rintro ⟨⟨h₀, h₀F⟩, hb⟩
    have : Nonempty {h // Consistent r h F} := ⟨⟨h₀, h₀F⟩⟩
    obtain ⟨h, hh⟩ := ciInf_mem fun h : {h // Consistent r h F} => stepCost c h.1
    refine ⟨h, h.2, fun h' F' hF' => ?_⟩
    calc cost c r h F = errCost r F + leastStepCost c r F := by rw [cost, add_comm, leastStepCost, ← hh]
      _ ≤ _ := hb F'
      _ ≤ cost c r h' F' := by
        rw [cost, add_comm (stepCost c h')]; gcongr
        exact iInf_le (fun h : {h // Consistent r h F'} => stepCost c h.1) ⟨h', hF'⟩

theorem rank_lt_top_iff [Fintype J] {h : Run W n} :
    rank c r h < ⊤ ↔ (∀ i, c i (h i.castSucc) (h i.succ) < ⊤) ∧ ∀ j, h (r j).t ∈ (r j).φ ∨ (r j).e < ⊤ := by
  rw [rank, stepCost, ENat.add_lt_top, ENat.sum_lt_top, ENat.sum_lt_top]
  simp only [Finset.mem_univ, true_imp_iff]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  by_cases hj : h (r j).t ∈ (r j).φ <;> simp [pen, hj]

end Cascade.RankedRuns
