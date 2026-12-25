import CascadeMemory.FutureTests.Calculus.Basic
import CascadeMemory.Inquiry.RestrictionFutures.Compression

/-!
# Futures of a family under relational operations

Each operation `o` is a relation `R o` between cases and takes a family to its successors
(`FutureTests.Calculus.post`).  Restriction by evidence `E` is the relation `m' = m ∧ m ∈ E`; an operation that some
cases cannot undergo has no successor there; and a change of carrier along a graph of carriers `W c` is a relation on
`Σ c, W c`.  When `q` has a possible value, two families have the same resolution of `q` after every word of operations
from `Ω` exactly when their pairs of members clash after the same words (`fut_partIssue_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.RelationalOperations

open _root_.Inquiry.Resolution
open FutureTests.Calculus (post run run_eq_runOps mem_run_iff)
open Withdrawal.Ledgers.EntryLedger (Fut)

variable {W Op B : Type}

/-- The words from `Ω` after which some successor of `x` and some successor of `y` give `q` different values. -/
def clashes (R : Op → W → W → Prop) (Ω : Set Op) (q : W → B) (x y : W) : Set (List Op) :=
  {w | (∀ o ∈ w, o ∈ Ω) ∧ ∃ x' ∈ run R {x} w, ∃ y' ∈ run R {y} w, q x' ≠ q y'}

theorem fut_partIssue_iff [Nonempty B] {R : Op → W → W → Prop} {Ω : Set Op} {q : W → B} {Γ Γ' : Set W} :
    Fut (fun Γ o => post R o Γ) (· ∈ partIssue q) Ω Γ Γ' ↔
      ⋃ x ∈ Γ, ⋃ y ∈ Γ, clashes R Ω q x y = ⋃ x ∈ Γ', ⋃ y ∈ Γ', clashes R Ω q x y := by
  have key : ∀ Γ w, w ∈ ⋃ x ∈ Γ, ⋃ y ∈ Γ, clashes R Ω q x y ↔
      (∀ o ∈ w, o ∈ Ω) ∧ run R Γ w ∉ partIssue q := by
    intro Γ w
    rw [Compression.notMem_partIssue_iff_pair]
    simp only [Set.mem_iUnion, clashes, Set.mem_ofPred_eq, exists_prop, mem_run_iff R (D := Γ)]
    grind
  simp only [Set.ext_iff, key, Fut, ← run_eq_runOps, eq_iff_iff, and_congr_right_iff, not_iff_not]

end Cascade.Inquiry.RestrictionFutures.RelationalOperations
