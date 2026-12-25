import CascadeMemory.Inquiry.Issues.ObstructionBreaking

open Cascade.Inquiry.Issues.ObstructionBreaking (KWitnessed)

/-!
# Exact hypotheses for breaking obstructions, and a limit of the k-witnessed hierarchy

When there are no answers, the obstruction-breaking correspondence holds iff `Nonempty O ∨ IsEmpty B`
(`breaksSomeIn_partIssue_iff_exact_of_isEmpty`), so `Nonempty A ∨ Nonempty O ∨ IsEmpty B` is the exact condition.  With
no answers, outcomes or values of `s` it holds because the obstruction `∅` lies in no `s`-cell.

`kWitnessed_iff` needs finitely many situations: the finite subsets of `ℕ` have no obstruction, yet are not k-witnessed
for any `k` (`kWitnessed_iff_needs_finite`).
-/

namespace Cascade.Inquiry.Issues.Limits.ObstructionBreaking

open _root_.Inquiry.Resolution _root_.Organization.Incidence Issues.MentionSome Family.Expansion.Refinement
  ResidualPairs Issues.ObstructionBreaking

theorem breaksSomeIn_partIssue_iff_exact_of_isEmpty {M A B O : Type} [IsEmpty A]
    (Γ : Set M) (s : M → B) (q : M → A) (o : M → O) :
    (BreaksSomeIn (partIssue q) Γ s o ↔ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y) ↔
      (Nonempty O ∨ IsEmpty B) := by
  have hM : IsEmpty M := ⟨fun m => IsEmpty.false (q m)⟩
  have hR : ¬ ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := fun ⟨x, _⟩ => hM.«false» x
  have hL : BreaksSomeIn (partIssue q) Γ s o ↔ (Nonempty B ∧ IsEmpty O) := by
    constructor
    · rintro ⟨S, -, -, ⟨b, -⟩, ho⟩
      refine ⟨⟨b⟩, ⟨fun c => ho ⟨c, fun w _ => (hM.«false» w).elim⟩⟩⟩
    · rintro ⟨⟨b⟩, hO⟩
      refine ⟨∅, Set.empty_subset _, ⟨fun ⟨a, _⟩ => IsEmpty.false a, fun T hT => ?_⟩,
        ⟨b, fun _ h => h.elim⟩, fun ⟨c, _⟩ => hO.«false» c⟩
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
    · exact ⟨fun ⟨_, h⟩ => (h.«false» (Classical.choice hO)).elim, fun h => (hR h).elim⟩
    · exact ⟨fun ⟨⟨b⟩, _⟩ => (hB.«false» b).elim, fun h => (hR h).elim⟩

theorem kWitnessed_iff_needs_finite (k : ℕ) :
    (∀ S, IsObstruction {s : Set ℕ | s.Finite} S → S.ncard ≤ k) ∧
      ¬ KWitnessed k {s : Set ℕ | s.Finite} := by
  refine ⟨fun S hS => (finiteSets_no_obstruction.2.2 ⟨S, hS⟩).elim, fun h => ?_⟩
  exact Set.infinite_univ (h Set.univ fun T _ hT => Set.finite_of_encard_le_coe hT)

/-- The relations of the progress patterns in `Issues.ObstructionBreaking` pose genuine issues. -/
example : IsIssue (mentionSome Idg) ∧ IsIssue (mentionSome Tri) ∧ IsIssue (mentionSome Rftt) ∧
    IsIssue (mentionSome Rftf) ∧ IsIssue (mentionSome Rtriv) := by
  refine ⟨(isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩, isIssue_Tri,
    (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩, (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩,
    (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩⟩

end Cascade.Inquiry.Issues.Limits.ObstructionBreaking
