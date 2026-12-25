import CascadeMemory.Settling.Remedies.ChangingAccess

/-!
# Adversary systems

An *adversary system* is a graded family `F k` of sets of situations: every member is unwarranted (no common acceptable
response), and for every member of `F (k+1)` and every accessible test, some outcome cell is a member of `F k`.  The
cell kept may depend on the test asked.

* `not_settleable_of_adversary`: an adversary system with `Γ ∈ F n` refutes settling within `n`.
* `adversary_unsettleable`: conversely the sets not settleable within `k` form one.
* `not_settleable_iff_adversary`: `Γ` is not settleable within `n` iff some adversary system has `Γ ∈ F n`.
-/

namespace Cascade.Settling.Remedies

open Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- An adversary system with access `A`; it is one for `Γ` within `n` readings when `Γ ∈ F n`. -/
def Adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (F : ℕ → Set (Set X)) : Prop :=
  (∀ k, ∀ S ∈ F k, ¬ ∃ y, ∀ x ∈ S, R x y) ∧
  (∀ k, ∀ S ∈ F (k + 1), ∀ i ∈ A, ∃ o, cell t S i o ∈ F k)

theorem not_settleable_of_adversary {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {F : ℕ → Set (Set X)} (hF : Adversary R t A F) (hΓ : Γ ∈ F n) :
    ¬ Settleable R t A n Γ := by
  rw [settleable_iff_settleableFrom, not_settleableFrom_iff]
  exact ⟨fun k => {s | s.2 ∈ F k}, fun k s hs => hF.1 k _ hs, fun k s hs => hF.2 k _ hs, hΓ⟩

theorem adversary_unsettleable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    Adversary R t A (fun k => {S | ¬ Settleable R t A k S}) := by
  refine ⟨fun k S hS hw => ?_, fun k S hS i hi => ?_⟩
  · cases k with
    | zero => exact hS ((Settling.settleable_zero_iff R t A S).2 hw)
    | succ k => exact hS ((Settling.settleable_succ_iff R t A k S).2 (Or.inl hw))
  · by_contra h
    push_neg at h
    exact hS ((Settling.settleable_succ_iff R t A k S).2 (Or.inr ⟨i, hi, fun o => not_not.1 (h o)⟩))

theorem not_settleable_iff_adversary (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) :
    ¬ Settleable R t A n Γ ↔ ∃ F : ℕ → Set (Set X), Adversary R t A F ∧ Γ ∈ F n :=
  ⟨fun h => ⟨_, adversary_unsettleable R t A, h⟩,
   fun ⟨_, hF, hΓ⟩ => not_settleable_of_adversary hF hΓ⟩

end Cascade.Settling.Remedies
