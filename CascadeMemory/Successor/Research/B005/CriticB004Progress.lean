import Research.B004.Progress

open B004.Progress (KWitnessed)


/-!
# B005 critic-1: probes on B004's OverlapResolution / Progress

Research Lean (not adopted), commission B005, participant critic-1.

* `pairwiseWitnessed_iff` holds without downward closure: now its own statement in
  `B004.OverlapResolution`; the proof through the k-witnessed hierarchy is kept as an `example`.
* `breaksSomeIn_partIssue_iff_exact_of_isEmpty`: when there are no answers, the obstruction-breaking
  correspondence holds iff `Nonempty O ∨ IsEmpty B` (so `Nonempty A ∨ Nonempty O ∨ IsEmpty B` is the
  exact condition).
* `kWitnessed_strict_on_nat`: on the single infinite type `ℕ` the k-witnessed hierarchy is strict at
  every level `k ≥ 1` (no growing situation set needed).
-/

namespace B005.CriticB004

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution B003.Refinement
  B004.ResidualCorrespondence B004.Progress

/-- Second proof of `B004.OverlapResolution.pairwiseWitnessed_iff` (which no longer assumes
downward closure), through the k-witnessed hierarchy. -/
example {W : Type} [Finite W] (I : Issue W) :
    PairwiseWitnessed I ↔ (∅ : Set W) ∈ I ∧ ∀ S, IsObstruction I S → S.ncard ≤ 2 := by
  rw [pairwiseWitnessed_iff_kWitnessed_two, kWitnessed_iff, and_comm]

/-- With no answers (hence no situations), the correspondence of `breaksSomeIn_partIssue_iff` holds
exactly when there is an outcome or there is no available distinction value. -/
theorem breaksSomeIn_partIssue_iff_exact_of_isEmpty {M A B O : Type} [IsEmpty A]
    (Γ : Set M) (s : M → B) (q : M → A) (o : M → O) :
    (BreaksSomeIn (partIssue q) Γ s o ↔ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y) ↔
      (Nonempty O ∨ IsEmpty B) := by
  have hM : IsEmpty M := ⟨fun m => IsEmpty.false (q m)⟩
  have hR : ¬ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := fun ⟨x, _⟩ => hM.false x
  have hL : BreaksSomeIn (partIssue q) Γ s o ↔ (Nonempty B ∧ IsEmpty O) := by
    constructor
    · rintro ⟨S, -, -, ⟨b, -⟩, ho⟩
      refine ⟨⟨b⟩, ⟨fun c => ho ⟨c, fun w _ => (hM.false w).elim⟩⟩⟩
    · rintro ⟨⟨b⟩, hO⟩
      refine ⟨∅, Set.empty_subset _, ⟨fun ⟨a, _⟩ => IsEmpty.false a, fun T hT => ?_⟩,
        ⟨b, fun _ h => h.elim⟩, fun ⟨c, _⟩ => hO.false c⟩
      exact absurd (Set.empty_subset T) hT.2
  rw [hL]
  constructor
  · intro h
    by_cases hB : Nonempty B
    · by_cases hO : Nonempty O
      · exact Or.inl hO
      · exact absurd (h.1 ⟨hB, not_nonempty_iff.1 hO⟩) hR
    · exact Or.inr (not_nonempty_iff.1 hB)
  · rintro (hO | hB)
    · exact ⟨fun ⟨_, h⟩ => (h.false (Classical.choice hO)).elim, fun h => (hR h).elim⟩
    · exact ⟨fun ⟨⟨b⟩, _⟩ => (hB.false b).elim, fun h => (hR h).elim⟩

/-- The issue on `ℕ` whose only obstruction is `{0, …, k}`. -/
def NotRange (k : ℕ) : Issue ℕ := {Γ | ¬ (↑(Finset.range (k + 1)) : Set ℕ) ⊆ Γ}

theorem isIssue_notRange (k : ℕ) (hk : 1 ≤ k) : IsIssue (NotRange k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : (0 : ℕ) ∈ (↑(Finset.range (k + 1)) : Set ℕ) := by simp
    exact h this
  · intro s t hts hs ht
    exact hs (ht.trans hts)
  · intro w h
    have h0 : (0 : ℕ) ∈ (↑(Finset.range (k + 1)) : Set ℕ) := by simp
    have h1 : (1 : ℕ) ∈ (↑(Finset.range (k + 1)) : Set ℕ) := by simp; omega
    have e0 : (0 : ℕ) = w := h h0
    have e1 : (1 : ℕ) = w := h h1
    omega

/-- **Strictness on one infinite type.** For every `k ≥ 1`, `NotRange k` is an issue on `ℕ` that is
`(k+1)`-witnessed but not `k`-witnessed. -/
theorem kWitnessed_strict_on_nat (k : ℕ) (hk : 1 ≤ k) :
    IsIssue (NotRange k) ∧ KWitnessed (k + 1) (NotRange k) ∧ ¬ KWitnessed k (NotRange k) := by
  have hcard : ((↑(Finset.range (k + 1)) : Set ℕ)).encard = (k + 1 : ℕ) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  refine ⟨isIssue_notRange k hk, ?_, ?_⟩
  · intro Γ hT hΓ
    exact hT _ hΓ (le_of_eq hcard) subset_rfl
  · intro h
    apply h (↑(Finset.range (k + 1)) : Set ℕ) ?_ subset_rfl
    intro T hTΓ hTk hsub
    have hEq : T = (↑(Finset.range (k + 1)) : Set ℕ) := Set.Subset.antisymm hTΓ hsub
    rw [hEq, hcard] at hTk
    have : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hTk
    norm_cast at this
    omega

end B005.CriticB004
