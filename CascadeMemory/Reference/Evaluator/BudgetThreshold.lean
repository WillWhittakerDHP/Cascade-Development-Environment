import Cascade.Answer.Supplied
import Mathlib.Data.Nat.Find

/-!
# The least sufficient budget

When the evaluation without a budget reaches a verdict, there is a least budget with which it reaches one.  From that
budget on the answer is the one without a budget, and below it there is no verdict (`run_threshold`, and for a family of
suppliers at a fixed allowance `runFamily_threshold`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Evaluator

open Cascade.Answer Cascade.Reference Cascade.Supplied Cascade.Frontier

private theorem exists_threshold {α : Type*} {S : α → Prop} {f : ℕ → α} {r : α} (hf : ∃ B, ∀ b, B ≤ b → f b = r)
    (hm : ∀ b b', b ≤ b' → S (f b) → f b' = f b) (hr : S r) :
    ∃ B, ∀ b, (B ≤ b → f b = r) ∧ (S (f b) → B ≤ b) := by
  classical
  obtain ⟨C, hC⟩ := hf
  have hex : ∃ b, S (f b) := ⟨C, by rwa [hC C le_rfl]⟩
  refine ⟨Nat.find hex, fun b => ⟨fun hb => ?_, fun h => Nat.find_min' hex h⟩⟩
  have key : ∀ b, Nat.find hex ≤ b → f b = f (Nat.find hex) := fun b hb => hm _ _ hb (Nat.find_spec hex)
  rw [key b hb, ← key (max C (Nat.find hex)) (le_max_right _ _), hC _ (le_max_left _ _)]

theorem run_threshold (I : InputA) (D : Decider) (Q : Query) (h : ∃ v, run I D Q none = .verdict v) :
    ∃ B, ∀ b, (B ≤ b → run I D Q (some b) = run I D Q none) ∧ ((∃ v, run I D Q (some b) = .verdict v) → B ≤ b) :=
  exists_threshold (S := fun o => ∃ v, o = .verdict v) (run_budget_enough I D Q)
    (fun _ _ hb ⟨_, hv⟩ => (run_mono I D Q hb hv).trans hv.symm) h

theorem runFamily_threshold (I : InputA) (F : SupplierFamily) (q : Question) (k : ℕ)
    (h : ∃ v, runFamily I F (.polar q) none k = some (.verdict v)) :
    ∃ B, ∀ b, (B ≤ b → runFamily I F (.polar q) (some b) k = runFamily I F (.polar q) none k) ∧
      ((∃ v, runFamily I F (.polar q) (some b) k = some (.verdict v)) → B ≤ b) :=
  exists_threshold (S := fun o => ∃ v, o = some (.verdict v))
    (let ⟨B, hB⟩ := runFamily_budget_enough I F (.polar q); ⟨B, fun b hb => hB b k hb⟩)
    (fun _ _ hb ⟨_, hv⟩ => (runFamily_mono I F q hb le_rfl hv).trans hv.symm) h

end Cascade.Reference.Evaluator
