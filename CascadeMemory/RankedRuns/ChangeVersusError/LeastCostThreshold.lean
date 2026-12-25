import CascadeMemory.RankedRuns.ChangeVersusError.ShortestPath

/-!
# Change against error for any number of reports, without listing the reports rejected

For any law and any finite family of dated reports, if some run makes every report true, two shortest-path computations
decide whether a most plausible explanation rejects no report: one with the given error costs and one with every report
infallible (`exists_mostPlausible_empty_iff`). The first of them and the cheapest constant run decide whether every most
plausible run changes (`forall_best_changes_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W J : Type*} [Fintype J] {n : ℕ} {c : Law W n} {r : J → Report W n}

/-- The least rank of a run, computed one time after another. -/
noncomputable def leastRank (c : Law W n) (r : J → Report W n) : ℕ∞ :=
  ⨅ w, leastArrival (penaltyAt r 0) (fun i w w' => c i w w' + penaltyAt r i.succ w') w

theorem leastRank_eq (c : Law W n) (r : J → Report W n) : leastRank c r = ⨅ h, rank c r h := by
  simp only [leastRank, ← iInf_rank_eq_leastArrival]
  rw [iInf_comm]; simp

theorem exists_mostPlausible_empty_iff :
    (∃ h, MostPlausible c r h ∅) ↔
      (∃ h : Run W n, ∀ j, h (r j).t ∈ (r j).φ) ∧ leastRank c (fun j => { r j with e := ⊤ }) ≤ leastRank c r := by
  have hr {h : Run W n} (hh : ∀ j, h (r j).t ∈ (r j).φ) (e : J → ℕ∞) :
      rank c (fun j => { r j with e := e j }) h = stepCost c h := by simp [rank, pen, hh]
  simp only [mostPlausible_iff, leastRank_eq, @eq_comm _ ∅, violated_eq_empty_iff]
  constructor
  · rintro ⟨h, hh, hb⟩
    exact ⟨⟨h, hh⟩, (iInf_le _ h).trans (((hr hh _).trans (hr hh fun j => (r j).e).symm).le.trans (le_iInf hb))⟩
  · rintro ⟨⟨h₀, h₀h⟩, hle⟩
    obtain ⟨h, hh, hmin⟩ := (InvImage.wf (stepCost c) wellFounded_lt).has_min
      {h : Run W n | ∀ j, h (r j).t ∈ (r j).φ} ⟨h₀, h₀h⟩
    refine ⟨h, hh, fun h' => ?_⟩
    refine ((hr hh fun j => (r j).e).le.trans (le_iInf fun y => ?_)).trans (hle.trans (iInf_le _ h'))
    by_cases hy : ∀ j, y (r j).t ∈ (r j).φ
    · exact (not_lt.1 (hmin y hy)).trans (hr hy _).ge
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      refine le_top.trans_eq (Eq.symm ?_)
      rw [rank, ENat.sum_eq_top.2 ⟨j, Finset.mem_univ j, if_neg hj⟩, add_top]

theorem forall_best_changes_iff [Nonempty W] :
    (∀ h ∈ best c r, ∃ i : Fin n, h i.castSucc ≠ h i.succ) ↔ leastRank c r < ⨅ w, rank c r fun _ => w := by
  rw [leastRank_eq]
  constructor
  · intro H
    obtain ⟨w, hw⟩ := ciInf_mem fun w => rank c r fun _ => w
    by_contra hn
    obtain ⟨i, hi⟩ := H (fun _ => w) fun h' => hw.le.trans ((not_lt.1 hn).trans (iInf_le _ h'))
    exact hi rfl
  · intro H h hb
    by_contra! hn
    have hc : h = fun _ => h 0 := funext fun i => Fin.induction rfl (fun i ih => (hn i).symm.trans ih) i
    exact (H.trans_le (iInf_le _ (h 0))).not_ge (le_iInf (hc ▸ hb))

end Cascade.RankedRuns
