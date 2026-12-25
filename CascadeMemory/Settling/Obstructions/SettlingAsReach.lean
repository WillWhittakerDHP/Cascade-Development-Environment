import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel
import CascadeMemory.Settling.Obstructions.ChangingAccess

/-!
# Settling is reaching a target in a choice system

A state of the system is a state of access with the family still open; a choice is a test accessible there; its
responses are the states that the outcomes lead to; the target is the set of states whose family has a common response
(`readings`, `settled`).

* A family is settled within the allowance `n` iff the target is reached within `n` moves
  (`settleableFrom_iff_within`), and by some strategy, of whatever depth, iff the state lies in the least fixed point
  for the target (`exists_settles_iff_mem_lfp`).
* So some allowance suffices for whatever a strategy can settle, when each accessible test can be replaced by an
  accessible one that leads to finitely many states, all among those the first leads to
  (`exists_settles_iff_exists_settleableFrom_of_finite_responses`).  Tests with infinitely many outcomes are allowed if
  they can be replaced in this way.
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Set Remedies ChoiceSystem.Predecessor _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q}
  {n : ℕ} {Γ : Set X}

/-- Tests as moves: a state is a state of access with the family still open. -/
def readings (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) : ChoiceSys (Q × Set X) ι :=
  ⟨univ, fun s i => i ∈ acc s.1, fun s i => range fun o => (next s.1 i o, cell t s.2 i o)⟩

/-- The states whose family has a common response. -/
def settled (Q : Type) (R : X → Y → Prop) : Set (Q × Set X) := {s | s.2 ∈ mentionSome R}

theorem mem_settled_union_P {D : Set (Q × Set X)} : (q, Γ) ∈ settled Q R ∪ P (readings t acc next) D ↔
    Γ ∈ mentionSome R ∨ ∃ i ∈ acc q, ∀ o, (next q i o, cell t Γ i o) ∈ D := by
  simp [P, readings, settled, range_subset_iff]

theorem settleableFrom_iff_within [Nonempty O] : SettleableFrom R t acc next q n Γ ↔
    (q, Γ) ∈ within (readings t acc next) (settled Q R) (n + 1) := by
  induction n generalizing q Γ with
  | zero =>
    rw [settleableFrom_zero_iff, within_succ, mem_settled_union_P]
    simp [within]
  | succ n ih =>
    rw [settleableFrom_succ_iff, within_succ, mem_settled_union_P]
    simp only [ih]

theorem exists_settles_iff_mem_lfp : (∃ σ : Tree ι O Y, σ.UsesOnlyFrom acc next q ∧ settles R t σ Γ) ↔
    (q, Γ) ∈ OrderHom.lfp (toward (readings t acc next) (settled Q R)) := by
  constructor
  · rintro ⟨σ, hw, hs⟩
    induction σ generalizing q Γ with
    | done y =>
      rw [← OrderHom.map_lfp]
      exact mem_settled_union_P.2 (.inl ⟨y, hs⟩)
    | ask i k ih =>
      rw [← OrderHom.map_lfp]
      exact mem_settled_union_P.2 (.inr ⟨i, hw.1, fun o => ih o (hw.2 o) (hs o)⟩)
  · refine fun h => OrderHom.lfp_le (toward (readings t acc next) (settled Q R))
      (a := {s | ∃ σ : Tree ι O Y, σ.UsesOnlyFrom acc next s.1 ∧ settles R t σ s.2}) ?_ h
    rintro ⟨q, Γ⟩ h
    obtain ⟨y, hy⟩ | ⟨i, hi, h⟩ := mem_settled_union_P.1 h
    · exact ⟨.done y, trivial, hy⟩
    · choose k hk using h
      exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem exists_settles_iff_exists_settleableFrom_of_finite_responses [Nonempty O]
    (h : ∀ (q : Q), ∀ i ∈ acc q, ∀ Γ : Set X, ∃ j ∈ acc q, (range fun o => (next q j o, cell t Γ j o)).Finite ∧
      (range fun o => (next q j o, cell t Γ j o)) ⊆ range fun o => (next q i o, cell t Γ i o)) :
    (∃ σ : Tree ι O Y, σ.UsesOnlyFrom acc next q ∧ settles R t σ Γ) ↔ ∃ n, SettleableFrom R t acc next q n Γ := by
  rw [exists_settles_iff_mem_lfp, lfp_toward_eq_iUnion _ _ fun s _ i hi => h s.1 i hi s.2, mem_iUnion]
  simp only [settleableFrom_iff_within]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, ChoiceSystem.Predecessor.within_mono _ _ n.le_succ hn⟩, fun ⟨n, hn⟩ => ⟨n + 1, hn⟩⟩

end Cascade.Settling.Obstructions
