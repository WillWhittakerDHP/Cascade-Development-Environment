import CascadeMemory.Settling.Obstructions.AccessWitnessBound

open Cascade.Inquiry.Issues.ObstructionBreaking (KWitnessed)

/-!
# Obstructions and maximal resolving states of a down-closed issue

`obstruction_certificates`: for a down-closed, `k`-witnessed issue `I` over a finite situation set,

* the obstructions of `I` are the minimal non-members of `I`;
* a state fails to resolve iff it contains an obstruction with at most `k` elements; `k = |W|` always serves
  (`kWitnessed_natCard`);
* a set `D` of states determines `I` among down-closed issues iff `D` contains every obstruction and every maximal
  resolving state.

Finiteness is needed for the second: the finite subsets of `ℕ` form a down-closed issue that `univ` fails to resolve
without containing an obstruction (`Cascade.Inquiry.Issues.MentionSome.finiteSets_no_obstruction`).
-/

namespace Cascade.Family.UpperSets.ObstructionDuality

open _root_.Inquiry.Resolution Inquiry.Issues.ObstructionBreaking Inquiry.Issues.MentionSome Boundary
  Settling.Obstructions.AccessWitness

variable {W : Type}

theorem kWitnessed_natCard [Finite W] (I : Issue W) : KWitnessed (Nat.card W) I := by
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set W).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = Nat.card W := Set.ncard_univ W

theorem obstruction_certificates [Finite W] {I : Issue W} (hI : IsLowerSet (I : Set (Set W)))
    {k : ℕ} (hk : KWitnessed k I) :
    (∀ S, IsObstruction I S ↔ S ∈ minimals (I : Set (Set W))ᶜ) ∧
    (∀ Γ : Set W, Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S ∧ S.ncard ≤ k) ∧
    (∀ D : Set (Set W),
      (∀ J : Issue W, IsLowerSet (J : Set (Set W)) → J ∩ D = I ∩ D → J = I) ↔
        {S | IsObstruction I S} ∪ {S | Maximal (· ∈ I) S} ⊆ D) := by
  refine ⟨isObstruction_iff_mem_minimals_compl I, fun Γ => ⟨fun hΓ => ?_, ?_⟩,
    determines_lowerIssue_iff hI⟩
  · obtain ⟨S, hSΓ, hS⟩ := exists_obstruction_of_not_mem (Set.toFinite Γ) hΓ
    exact ⟨S, hSΓ, hS, (kWitnessed_iff k I).1 hk S hS⟩
  · rintro ⟨S, hSΓ, hS, -⟩ hΓ
    exact hS.1 (hI hSΓ hΓ)

/-- The triangle `mentionSome Tri` on three situations is 3-witnessed; `univ` does not resolve it, so it contains an
obstruction with at most 3 elements. -/
example : ∃ S ⊆ (Set.univ : Set (Fin 3)), IsObstruction (mentionSome Tri) S ∧ S.ncard ≤ 3 := by
  have hk : KWitnessed 3 (mentionSome Tri) := by
    have := kWitnessed_natCard (W := Fin 3) (mentionSome Tri)
    simpa using this
  exact ((obstruction_certificates (isLowerSet_mentionSome Tri) hk).2.1 Set.univ).1
    Tri_univ_not_mem

end Cascade.Family.UpperSets.ObstructionDuality
