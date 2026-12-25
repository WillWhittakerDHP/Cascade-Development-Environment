import CascadeMemory.Histories.Edits.CorrectionReach

/-!
# Computed contents: an infinite copy chain, and a correction that reaches without changing

* `CopyChain.acyclic_not_determined`: with infinitely many entries, an acyclic justification graph with local
  rules can have two consistent contents, so well-foundedness in `determined` cannot be weakened to acyclicity.
* `ConstantRule.reached_not_changed`: the converse of `consistent_outside_reach` fails.  A reached entry can keep its
  content, since a computed entry between the correction and a later entry may have a constant rule.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.Limits.Examples

open Cascade.Histories.Edits.CorrectionReach

namespace CopyChain

/-- Each entry rests on the next one. -/
def S : Setup Unit ℕ := ⟨Set.univ, fun n => {{n + 1}}⟩

/-- Each entry copies the next one. -/
def rule : ℕ → (ℕ → Option ℕ) → Option ℕ := fun n κ => κ (n + 1)

theorem dep_iff (x y : ℕ) : S.Dep x y ↔ y = x + 1 := by simp [Setup.Dep, S]

theorem acyclic_not_determined :
    (∀ n, ¬ Relation.TransGen S.Dep n n) ∧ Local S rule ∧ ¬ WellFounded (flip S.Dep) ∧
      ∀ σ v, Consistent (fun _ => true) rule σ fun _ => v := by
  have hloc : Local S rule := fun d κ κ' h => h (d + 1) ((dep_iff ..).2 rfl)
  have hcons : ∀ σ v, Consistent (fun _ => true) rule σ fun _ => v := fun σ v d => rfl
  refine ⟨fun n h => ?_, hloc, fun hwf => ?_, hcons⟩
  · have : ∀ m, Relation.TransGen S.Dep n m → n < m := fun m hm => by
      induction hm with
      | single h => rw [dep_iff] at h; omega
      | tail _ h ih => rw [dep_iff] at h; omega
    exact (this n h).false
  · have := (determined S _ rule hwf hloc _).unique (hcons (fun _ => none) none) (hcons _ (some 0))
    simpa using congrFun this 0

end CopyChain

namespace ConstantRule
open Edits.Examples Chain ChainComputed

/-- On the chain `2 → 1 → 0`, entry `1` always says `5` and entry `2` copies it. -/
def rule : Fin 3 → (Fin 3 → Option ℕ) → Option ℕ := fun d κ => ![none, some 5, κ 1] d

theorem reached_not_changed :
    Local Chain.S rule ∧ Consistent allC rule ![some 7, none, none] ![some 7, some 5, some 5] ∧
      Consistent allC rule ![some 3, none, none] ![some 3, some 5, some 5] ∧
      Reach Chain.S allC 0 1 ∧ Reach Chain.S allC 0 2 := by
  have h1 : Reach Chain.S allC 0 1 := .single ⟨dep10, rfl⟩
  refine ⟨fun d κ κ' h => ?_, ?_, ?_, h1, .head ⟨dep21, rfl⟩ h1⟩
  · fin_cases d
    · rfl
    · rfl
    · exact h 1 dep21
  all_goals intro d; fin_cases d <;> rfl

end ConstantRule

end Cascade.Histories.Edits.Limits.Examples
