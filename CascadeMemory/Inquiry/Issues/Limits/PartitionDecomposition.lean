import CascadeMemory.Inquiry.Issues.PartitionDecomposition
import Mathlib.Data.Set.Finite.Lattice

/-!
# Limits of the inquisitive form and of Gilmore's criterion

With no situations and some outcome, an observation resolves a question without answers although `Γ` does not support
the implication (`resolves_iff_inqImp_needs_hyp`).  If there is some response, Gilmore's condition gives pairwise
witnessing on the finite states over any type of situations (`finPairwiseWitnessed_of_gilmore`); the converse fails over
infinitely many (`gap_finPW`, `gap_not_gilmore`).  In `ltRel`, where the condition holds, the resolving states are the
finite ones (`mentionSome_ltRel`); in `Gap`, where it fails, every finite state resolves
(`mem_mentionSome_gap_of_finite`).
-/

namespace Cascade.Inquiry.Issues.Limits.PartitionDecomposition

open _root_.Inquiry.Resolution _root_.Organization.Incidence Issues.MentionSome Issues.PartitionDecomposition

theorem resolves_iff_inqImp_needs_hyp :
    Cascade.Observation.Resolves (Set.univ : Set Empty) (fun e : Empty => (e.elim : Unit))
        (fun e : Empty => e) ∧
      (Set.univ : Set Empty) ∉
        inqImp (partIssue (fun e : Empty => (e.elim : Unit))) (partIssue (fun e : Empty => e)) := by
  refine ⟨fun m => m.elim, fun h => ?_⟩
  obtain ⟨a, -⟩ := h ∅ (Set.empty_subset _) ⟨(), fun w hw => hw.elim⟩
  exact a.elim

/-! ## Relations under which every finite state resolves -/

theorem mentionSome_ltRel : mentionSome ltRel = finIssue := by
  ext Γ
  refine ⟨fun ⟨n, hn⟩ => (Set.finite_Iio n).subset hn, fun h => ?_⟩
  obtain ⟨n, hn⟩ := Set.Finite.bddAbove h
  exact ⟨n + 1, fun m hm => Nat.lt_succ_of_le (hn hm)⟩

/-- The situation `(g, n)` accepts the two letters other than `g` and every number `> n`. -/
def Gap (m : Fin 3 × ℕ) : Sum (Fin 3) ℕ → Prop
  | Sum.inl l => l ≠ m.1
  | Sum.inr k => m.2 < k

theorem mem_mentionSome_gap_of_finite {Γ : Set (Fin 3 × ℕ)} (h : Γ.Finite) : Γ ∈ mentionSome Gap := by
  obtain ⟨N, hN⟩ := (h.image Prod.snd).bddAbove
  exact ⟨Sum.inr (N + 1), fun m hm => Nat.lt_succ_of_le (hN ⟨m, hm, rfl⟩)⟩

theorem gap_finPW : FinPairwiseWitnessed (mentionSome Gap) := fun _ h _ => mem_mentionSome_gap_of_finite h

theorem gap_not_gilmore : ¬ Gilmore Gap := by
  intro h
  obtain ⟨d, hd⟩ := h (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
  have hall : ∀ m : Fin 3 × ℕ,
      m ∈ (fib Gap (Sum.inl 0) ∩ fib Gap (Sum.inl 1)) ∪ (fib Gap (Sum.inl 1) ∩ fib Gap (Sum.inl 2)) ∪
        (fib Gap (Sum.inl 0) ∩ fib Gap (Sum.inl 2)) := by
    rintro ⟨g, n⟩
    simp only [fib, Gap, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    revert g; decide
  rcases d with l | k
  · have := hd (l, 0) (hall _)
    exact this rfl
  · have := hd (0, k) (hall _)
    exact lt_irrefl k this

end Cascade.Inquiry.Issues.Limits.PartitionDecomposition
