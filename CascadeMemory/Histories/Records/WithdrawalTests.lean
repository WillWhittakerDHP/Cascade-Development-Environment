import CascadeMemory.FutureTests.Calculus.Basic

/-!
# The least record for withdrawal as a record of future tests

On pairs of a history and the set of grounds now admitted, an operation changes the second component, and the test of a
reading asks whether some history with that reading satisfies every ground admitted.  A base family `H` with its
admitted set `A` is then the family `H ×ˢ {A}`, and the tests pulled back along the words of admissions and withdrawals
tell apart exactly the states that differ in some later answer (`same_tests_iff_opEquiv`).  `opEquiv_iff_grounds`
describes these states by the joint record of the base and the admitted grounds up to inert ones.
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set Withdrawal.Ledgers.Operations
open FutureTests.Calculus hiding run
open scoped Classical

variable {Hist Y : Type*}

/-- Admitting or withdrawing a ground, as a relation on pairs of a history and the admitted set. -/
def editStep (o : Op (Set Hist)) (p q : Hist × Finset (Set Hist)) : Prop := q = (p.1, o.apply p.2)

/-- For each reading, the pairs with that reading in which the history satisfies the admitted grounds. -/
def readingTests (v : Hist → Y) : Set (Set (Hist × Finset (Set Hist))) :=
  range fun y => {p | v p.1 = y ∧ ∀ ψ ∈ p.2, p.1 ∈ ψ}

theorem run_editStep (H : Set Hist) (A : Finset (Set Hist)) (ops : List (Op (Set Hist))) :
    FutureTests.Calculus.run editStep (H ×ˢ {A}) ops = H ×ˢ {run ops A} := by
  induction ops generalizing A with
  | nil => rfl
  | cons o ops ih =>
    rw [FutureTests.Calculus.run, run_cons', ← ih]
    congr 1
    ext ⟨h, F⟩
    simp [post, editStep]

theorem same_tests_iff_opEquiv (v : Hist → Y) (Ψ : Set (Set Hist)) (H H' : Set Hist) (A A' : Finset (Set Hist)) :
    Same (Tests editStep (readingTests v) {ops | ∀ o ∈ ops, o.ground ∈ Ψ}) (H ×ˢ {A}) (H' ×ˢ {A'}) ↔
      OpEquiv v Ψ H A H' A' := by
  have hit (H : Set Hist) (F : Finset (Set Hist)) (y : Y) :
      Hit (H ×ˢ {F}) {p | v p.1 = y ∧ ∀ ψ ∈ p.2, p.1 ∈ ψ} ↔ y ∈ surv v H F := by
    simp [Hit, surv, and_assoc, and_comm, and_left_comm]
  rw [same_tests]
  simp only [run_editStep, Same, readingTests, forall_mem_range, hit, ← Set.ext_iff]
  rfl

end Cascade.Histories.Records
