import Research.RankedRuns.Diagnosis

/-!
# A011 critic-2 · The change-only form is exact

`changeOnly_iff_stepCost_eq`: the step cost of every run is the `s`-weight of its changed steps iff
`ChangeOnly c s`.  Converse to `A011.RankedRuns.Diagnosis.stepCost_eq`; it upgrades the single
witness `not_changeOnly_witness` to an exact characterisation of when the diagnosis weighting
represents the change cost.
-/

set_option autoImplicit false

namespace A011.RankedRuns.Diagnosis

open A011.RankedRuns Finset

variable {W : Type*} {n : ℕ}

/-- The run that is `w` up to time `i` and `w'` from time `i+1` on. -/
def jump (i : Fin n) (w w' : W) : Run W n := fun k => if k ≤ i.castSucc then w else w'

theorem jump_castSucc (i k : Fin n) (w w' : W) :
    jump i w w' k.castSucc = if k ≤ i then w else w' := by
  simp only [jump, Fin.castSucc_le_castSucc_iff]

theorem jump_succ (i k : Fin n) (w w' : W) :
    jump i w w' k.succ = if k < i then w else w' := by
  simp only [jump, Fin.succ_le_castSucc_iff]

theorem jump_step_of_lt {i k : Fin n} (hk : k < i) (w w' : W) :
    jump i w w' k.castSucc = w ∧ jump i w w' k.succ = w := by
  rw [jump_castSucc, jump_succ]; exact ⟨if_pos hk.le, if_pos hk⟩

theorem jump_step_of_gt {i k : Fin n} (hk : i < k) (w w' : W) :
    jump i w w' k.castSucc = w' ∧ jump i w w' k.succ = w' := by
  rw [jump_castSucc, jump_succ]
  exact ⟨if_neg (not_le.mpr hk), if_neg (not_lt.mpr hk.le)⟩

theorem jump_step_self (i : Fin n) (w w' : W) :
    jump i w w' i.castSucc = w ∧ jump i w w' i.succ = w' := by
  rw [jump_castSucc, jump_succ]
  exact ⟨if_pos le_rfl, if_neg (lt_irrefl i)⟩

theorem mem_changedSteps {h : Run W n} {k : Fin n} :
    k ∈ changedSteps h ↔ h k.castSucc ≠ h k.succ := by
  classical
  unfold changedSteps
  rw [Finset.mem_filter]
  exact ⟨fun hh => hh.2, fun hh => ⟨Finset.mem_univ _, hh⟩⟩

theorem mem_changedSteps_jump {i k : Fin n} {w w' : W} :
    k ∈ changedSteps (jump i w w') ↔ (k = i ∧ w ≠ w') := by
  rw [mem_changedSteps]
  rcases lt_trichotomy k i with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ := jump_step_of_lt hlt w w'
    rw [h1, h2]
    exact ⟨fun hh => absurd rfl hh, fun hh => absurd hh.1 (ne_of_lt hlt)⟩
  · subst heq
    obtain ⟨h1, h2⟩ := jump_step_self k w w'
    rw [h1, h2]
    exact ⟨fun hh => ⟨rfl, hh⟩, fun hh => hh.2⟩
  · obtain ⟨h1, h2⟩ := jump_step_of_gt hgt w w'
    rw [h1, h2]
    exact ⟨fun hh => absurd rfl hh, fun hh => absurd hh.1 (ne_of_gt hgt)⟩

variable {c : Law W n} {s : Fin n → ℕ∞}

theorem stay_free_of_stepCost_eq (H : ∀ h : Run W n, stepCost c h = ∑ i ∈ changedSteps h, s i)
    (k : Fin n) (v : W) : c k v v = 0 := by
  have hcs : changedSteps (fun _ : Fin (n + 1) => v) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i hi => (mem_changedSteps.mp hi) rfl
  have h0 := H (fun _ => v)
  rw [hcs, Finset.sum_empty, stepCost, Finset.sum_eq_zero_iff] at h0
  exact h0 k (Finset.mem_univ _)

theorem stepCost_jump (H : ∀ h : Run W n, stepCost c h = ∑ i ∈ changedSteps h, s i)
    (i : Fin n) (w w' : W) : stepCost c (jump i w w') = c i w w' := by
  rw [stepCost, Finset.sum_eq_single i]
  · obtain ⟨h1, h2⟩ := jump_step_self i w w'
    rw [h1, h2]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · obtain ⟨h1, h2⟩ := jump_step_of_lt hlt w w'
      rw [h1, h2]; exact stay_free_of_stepCost_eq H _ _
    · obtain ⟨h1, h2⟩ := jump_step_of_gt hgt w w'
      rw [h1, h2]; exact stay_free_of_stepCost_eq H _ _
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Exactness**: the step cost is the weight of the changed steps for every run iff the law is
change-only with step weights `s`. -/
theorem changeOnly_iff_stepCost_eq :
    (∀ h : Run W n, stepCost c h = ∑ i ∈ changedSteps h, s i) ↔ ChangeOnly c s := by
  classical
  refine ⟨fun H => ?_, fun hc h => stepCost_eq hc h⟩
  intro i w w'
  have hH := H (jump i w w')
  rw [stepCost_jump H] at hH
  rw [hH]
  by_cases e : w = w'
  · have h0 : changedSteps (jump i w w') = ∅ :=
      Finset.eq_empty_of_forall_notMem fun k hk => (mem_changedSteps_jump.mp hk).2 e
    rw [h0, if_pos e, Finset.sum_empty]
  · have h1 : changedSteps (jump i w w') = {i} := by
      ext k
      rw [mem_changedSteps_jump, Finset.mem_singleton]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, e⟩⟩
    rw [h1, if_neg e, Finset.sum_singleton]

end A011.RankedRuns.Diagnosis
