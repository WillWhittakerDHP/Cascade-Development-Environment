import Mathlib

/-! x6cf5awj §5, the k = 3 remark "no branch need contribute twice — even with the storage trajectory
known exactly" holds only for some trajectories. Brief instance: c = 1/3 per branch per interval,
h_2 + h_3 = 1. If the known trajectory gives h_2 = h_3 = 1/2, each interval needs at least
⌈(1/2)/(1/3)⌉ = 2 contributing branches out of 3, and any two 2-element sets of branches meet. -/

/-- Each interval with h = 1/2 needs at least two contributors when each passes at most 1/3. -/
theorem two_needed (x : Fin 3 → ℚ) (hx : ∀ j, x j ≤ 1/3) (hsum : ∑ j, x j = 1/2) :
    2 ≤ (Finset.univ.filter (fun j => 0 < x j)).card := by
  by_contra h
  push_neg at h
  have hle : (Finset.univ.filter (fun j => 0 < x j)).card ≤ 1 := by omega
  have hsplit : ∑ j, x j ≤ ∑ j ∈ Finset.univ.filter (fun j => 0 < x j), x j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < x j)]
    have : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < x j), x j ≤ 0 :=
      Finset.sum_nonpos (fun j hj => by simp at hj; linarith)
    linarith
  have hbound : ∑ j ∈ Finset.univ.filter (fun j => 0 < x j), x j
      ≤ (Finset.univ.filter (fun j => 0 < x j)).card * (1/3 : ℚ) := by
    have := Finset.sum_le_card_nsmul (Finset.univ.filter (fun j => 0 < x j)) x (1/3)
      (fun j _ => hx j)
    simpa [nsmul_eq_mul] using this
  have hc : ((Finset.univ.filter (fun j => 0 < x j)).card : ℚ) ≤ 1 := by exact_mod_cast hle
  nlinarith

/-- Two sets of at least two branches out of three share a branch. -/
theorem overlap (A B : Finset (Fin 3)) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : (A ∩ B).Nonempty := by
  revert A B; decide

/-- Hence with k = 3 and h_2 = h_3 = 1/2 some branch contributes in both intervals. -/
theorem some_branch_twice (x2 x3 : Fin 3 → ℚ) (h2 : ∀ j, x2 j ≤ 1/3) (h3 : ∀ j, x3 j ≤ 1/3)
    (s2 : ∑ j, x2 j = 1/2) (s3 : ∑ j, x3 j = 1/2) : ∃ j, 0 < x2 j ∧ 0 < x3 j := by
  obtain ⟨j, hj⟩ := overlap _ _ (two_needed x2 h2 s2) (two_needed x3 h3 s3)
  simp at hj
  exact ⟨j, hj⟩
