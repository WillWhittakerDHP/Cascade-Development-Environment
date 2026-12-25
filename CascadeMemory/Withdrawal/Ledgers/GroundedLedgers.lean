import CascadeMemory.Withdrawal.Ledgers.EntryLedgerDepth

/-!
# Laws resting on sets of clauses

A law with a family of grounds, each a set of clauses `(content, document)`, is in force when all the clauses of some
ground are accepted (`Grounded`).  After a word of operations it is in force exactly when some ground uses no withdrawn
document and each of its clauses was accepted already or is recorded and accepted in the word (`grounded_runOps_iff`).
The translation into one label per clause preserves this (`grounded_translation`).  Grounds may share clauses.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

/-- Some ground of the family `G` has all its clauses accepted. -/
def Grounded (G : Set (Set (P × D))) (S : State P D) : Prop :=
  ∃ A ∈ G, ∀ ℓ ∈ A, status S ℓ.1 ℓ.2 = .accepted

theorem grounded_runOps_iff (G : Set (Set (P × D))) (S : State P D) (w : List (Op P D)) :
    Grounded G (runOps act S w) ↔ ∃ A ∈ G, Disjoint (Prod.snd '' A) {d | Op.withdraw d ∈ w} ∧
      ∀ ℓ ∈ A, status S ℓ.1 ℓ.2 = .accepted ∨
        status S ℓ.1 ℓ.2 = .recorded ∧ Op.accept ℓ.1 ℓ.2 ∈ w := by
  refine exists_congr fun A => and_congr_right fun _ => ?_
  rw [Set.disjoint_image_left, Set.disjoint_left, ← forall₂_and]
  refine forall₂_congr fun ℓ _ => ?_
  rw [status_runOps_closed]
  by_cases h1 : Op.withdraw ℓ.2 ∈ w <;> by_cases h2 : Op.accept ℓ.1 ℓ.2 ∈ w <;>
    cases status S ℓ.1 ℓ.2 <;> simp [h1, h2]

theorem grounded_translation (G : Set (Set (P × D))) (S : State P D) (w : List (Op P D)) :
    Grounded G (runOps act S w) ↔
      ∃ A ∈ G, ∀ ℓ ∈ A, (ℓ, true) ∈ runOps act₂ (τ S) (w.flatMap (ω (S.map label))) := by
  rw [← τ_runOps]
  refine exists_congr fun A => and_congr_right fun _ => forall₂_congr fun ℓ _ => ?_
  rw [status_eq_accepted_iff]
  simp only [τ, label, List.mem_map, Prod.mk.injEq]
  exact ⟨fun h => ⟨_, h, rfl, rfl⟩, by rintro ⟨⟨p, d, b⟩, h, rfl, rfl⟩; exact h⟩

end Cascade.Withdrawal.Ledgers.EntryLedger
