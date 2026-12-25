import CascadeMemory.Family.Hull.Limits.Infinite

/-!
# Futures of issues and of exclusions

Every exclusion family is the complement of a downward-closed issue and conversely, so restricting situations and
withdrawing premises give the same relations (`sameFuture_issue_iff_exclusion`).  These futures say nothing of
added premises: two catalogues with no support and the same future can differ once one premise is added to both
(`same_future_differs_after_addition`).
-/

set_option autoImplicit false

namespace Cascade.Family.Hull.RealizedFutures
open Cascade.Support Cascade.Withdrawal

theorem sameFuture_issue_iff_exclusion {P : Type} (R : Set P → Set P → Prop) :
    (∃ I : Set (Set P), IsLowerSet I ∧ R = SameFuture I) ↔
      ∃ (M A : Type) (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A),
        R = SameFuture (Excluding base prem q X) := by
  have hc : ∀ U : Set (Set P), SameFuture Uᶜ = SameFuture U := fun U => by
    ext; exact sameFuture_compl
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨Set P, Prop, Set.univ, fun p m => p ∈ m, (· ∈ Iᶜ), {False}, (hc I).symm.trans (congrArg _ ?_)⟩
    exact Set.ext fun S => (Limits.excludes_realize_iff Iᶜ hI.compl S).symm
  · rintro ⟨M, A, base, prem, q, X, rfl⟩
    exact ⟨_, isUpperSet_excluding.compl, (hc _).symm⟩

theorem same_future_differs_after_addition :
    let U := Excluding Set.univ (fun (p : Bool) (m : Set Bool) => p ∈ m) (· ∈ ({Set.univ} : Set (Set Bool))) {False}
    Grounds U {false} = ∅ ∧ Grounds U {true} = ∅ ∧ SameFuture U {false} {true} ∧
      insert true {false} ∈ U ∧ insert true {true} ∉ U := by
  intro U
  have hU : ∀ S, S ∈ U ↔ S = Set.univ :=
    Limits.excludes_realize_iff {Set.univ} fun S T h hS => Set.univ_subset_iff.1 (hS.symm.subset.trans h)
  have hn : ∀ (b : Bool) (S : Set Bool), S ⊆ {b} → S ∉ U := fun b S h hS =>
    Bool.not_ne_self b (h (((hU S).1 hS).symm ▸ Set.mem_univ (!b)))
  have hg : ∀ b : Bool, Grounds U {b} = ∅ := fun b =>
    Set.eq_empty_of_forall_notMem fun S hS => hn b S hS.1 hS.2.1
  exact ⟨hg _, hg _, fun E => iff_of_false (hn _ _ Set.inter_subset_left) (hn _ _ Set.inter_subset_left),
    (hU _).2 (by ext b; cases b <;> simp), hn true _ (by simp)⟩

end Cascade.Family.Hull.RealizedFutures
