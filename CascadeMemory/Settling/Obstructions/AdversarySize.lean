import CascadeMemory.Settling.Obstructions.AdversarySystems
import CascadeMemory.Settling.Obstructions.Limits

/-!
# How large an adversary system must be

An adversary system for `Γ` can be cut down to parts of `Γ` (`Adversary.inter_powerset`).  With finitely many accessible
tests a family unsettleable within `n` has a system with at most `|A| ^ (n - k)` parts at level `k`
(`exists_small_adversary`).

Without an allowance a strategy is a well-founded tree, which with infinitely many outcomes may have branches of
unbounded length.  No strategy asking only tests in `A` settles `Γ` iff `Γ` belongs to one family that is an adversary
system with the same parts at every level (`forall_not_settles_iff`); for the tests "is it `i`?" on `ℕ` the infinite
sets are such a family (`adversary_infinite`).  With finitely many outcomes the same families certify that `Γ` is
unsettleable at every allowance (`forall_not_settleable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Settling Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O}

theorem Adversary.inter_powerset {A : Set ι} {F : ℕ → Set (Set X)} (hF : Adversary R t A F) (Γ : Set X) :
    Adversary R t A fun k => F k ∩ 𝒫 Γ :=
  ⟨fun k S hS => hF.1 k S hS.1, fun k S hS i hi =>
    (hF.2 k S hS.1 i hi).imp fun _ ho => ⟨ho, fun _ hx => hS.2 hx.1⟩⟩

open Classical in
/-- Starting from `Γ`, level `j` keeps, for each part of level `j - 1` and each accessible test, one outcome cell not
settleable within `n - j` readings, when there is one. -/
noncomputable def keptCells (R : X → Y → Prop) (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) :
    ℕ → Finset (Set X)
  | 0 => {Γ}
  | j + 1 => (keptCells R t A n Γ j).biUnion fun S => A.image fun i =>
      if h : ∃ o, ¬ Settleable R t ↑A (n - (j + 1)) (cell t S i o) then cell t S i h.choose else S

theorem keptCells_spec {A : Finset ι} {n : ℕ} {Γ : Set X} (h : ¬ Settleable R t ↑A n Γ) :
    ∀ j ≤ n, ∀ S ∈ keptCells R t A n Γ j, ¬ Settleable R t ↑A (n - j) S ∧ S ⊆ Γ
  | 0, _, S, hS => by rw [Finset.mem_singleton.1 hS]; exact ⟨h, subset_rfl⟩
  | j + 1, hj, _, hT => by
    obtain ⟨S, hS0, hT⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨hS, hSΓ⟩ := keptCells_spec h j (by omega) S hS0
    rw [show n - j = n - (j + 1) + 1 by omega, settleable_succ_iff] at hS
    have e : ∃ o, ¬ Settleable R t ↑A (n - (j + 1)) (cell t S i o) := by
      by_contra e; push Not at e; exact hS (.inr ⟨i, hi, e⟩)
    simp only [dif_pos e]
    exact ⟨e.choose_spec, fun x hx => hSΓ hx.1⟩

theorem exists_small_adversary {A : Finset ι} {n : ℕ} {Γ : Set X} (h : ¬ Settleable R t ↑A n Γ) :
    ∃ F : ℕ → Finset (Set X), Adversary R t ↑A (fun k => ↑(F k)) ∧ F n = {Γ} ∧ (∀ k, n < k → F k = ∅) ∧
      (∀ k, ∀ S ∈ F k, S ⊆ Γ) ∧ ∀ k, (F k).card ≤ A.card ^ (n - k) := by
  classical
  have hcard (j : ℕ) : (keptCells R t A n Γ j).card ≤ A.card ^ j := by
    induction j with
    | zero => simp [keptCells]
    | succ j ih =>
      rw [keptCells, pow_succ]
      exact (Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_image_le).trans
        (Nat.mul_le_mul_right _ ih)
  have hspec := keptCells_spec h
  refine ⟨fun k => if k ≤ n then keptCells R t A n Γ (n - k) else ∅, ⟨fun k S hS ⟨y, hy⟩ => ?_, fun k S hS i hi => ?_⟩,
    by simp [keptCells], fun k hk => by simp [show ¬ k ≤ n by omega], fun k S hS => ?_, fun k => ?_⟩
  · dsimp only at hS ⊢; split_ifs at hS with hk
    · refine (hspec _ (by omega) S hS).1 (settleable_mono R t subset_rfl (Nat.zero_le _) subset_rfl ?_)
      exact (Settling.settleable_zero_iff R t _ S).2 ⟨y, hy⟩
    · simp at hS
  · dsimp only at hS ⊢; split_ifs at hS with hk
    · have hS' := (hspec _ (by omega) S hS).1
      rw [show n - (n - (k + 1)) = k + 1 by omega, settleable_succ_iff] at hS'
      have e : ∃ o, ¬ Settleable R t ↑A k (cell t S i o) := by
        by_contra e; push Not at e; exact hS' (.inr ⟨i, hi, e⟩)
      refine ⟨e.choose, ?_⟩
      simp only [show k ≤ n by omega, if_true, Finset.mem_coe, show n - k = n - (k + 1) + 1 by omega, keptCells,
        Finset.mem_biUnion, Finset.mem_image]
      refine ⟨S, hS, i, hi, ?_⟩
      rw [show n - (n - (k + 1) + 1) = k by omega, dif_pos e]
    · simp at hS
  · dsimp only at hS ⊢; split_ifs at hS with hk
    exacts [(hspec _ (by omega) S hS).2, by simp at hS]
  · dsimp only; split_ifs with hk
    · exact hcard _
    · simp

theorem forall_not_settles_iff {A : Set ι} {Γ : Set X} :
    (∀ σ : Tree ι O Y, Tree.UsesOnly A σ → ¬ settles R t σ Γ) ↔
      ∃ C : Set (Set X), Γ ∈ C ∧ Adversary R t A fun _ => C := by
  refine ⟨fun h => ⟨{S | ∀ σ : Tree ι O Y, Tree.UsesOnly A σ → ¬ settles R t σ S}, h,
    fun _ S hS ⟨y, hy⟩ => hS (.done y) trivial hy, fun _ S hS i hi => ?_⟩, fun ⟨C, hΓ, hC⟩ σ => ?_⟩
  · by_contra e
    simp only [Set.mem_setOf_eq, not_exists, not_forall, not_not] at e
    choose k hk hs using e
    exact hS (.ask i k) ⟨hi, hk⟩ hs
  · induction σ generalizing Γ with
    | done y => exact fun _ hs => hC.1 0 Γ hΓ ⟨y, hs⟩
    | ask i k ih =>
      intro hw hs
      obtain ⟨o, ho⟩ := hC.2 0 Γ hΓ i hw.1
      exact ih o ⟨C, ho, hC⟩ ho (hw.2 o) (hs o)

theorem adversary_infinite :
    Adversary Limits.InfiniteFamily.R Limits.InfiniteFamily.t Set.univ fun _ => {S | S.Infinite} := by
  refine ⟨fun _ S hS ⟨y, hy⟩ => ?_, fun _ S hS i _ => ⟨false, ?_⟩⟩
  · exact hS ((Set.finite_singleton y).subset fun x hx => hy x hx)
  · refine (hS.sdiff (Set.finite_singleton i)).mono fun x (hx : x ∈ S \ {i}) => ⟨hx.1, ?_⟩
    simpa [Limits.InfiniteFamily.t] using hx.2

theorem forall_not_settleable_iff [Finite O] {A : Set ι} {Γ : Set X} :
    (∀ n, ¬ Settleable R t A n Γ) ↔ ∃ C : Set (Set X), Γ ∈ C ∧ Adversary R t A fun _ => C := by
  refine ⟨fun h => ⟨{S | ∀ n, ¬ Settleable R t A n S}, h, fun _ S hS hw =>
      hS 0 ((Settling.settleable_zero_iff ..).2 hw),
    fun _ S hS i hi => ?_⟩, fun ⟨C, hΓ, hC⟩ n => not_settleable_of_adversary hC hΓ⟩
  by_contra e
  simp only [Set.mem_setOf_eq, not_exists, not_forall, not_not] at e
  choose N hN using e
  have := Fintype.ofFinite O
  refine hS (Finset.univ.sup N + 1) ((Settling.settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o => ?_⟩))
  exact settleable_mono R t subset_rfl (Finset.le_sup (Finset.mem_univ o)) subset_rfl (hN o)

end Cascade.Settling.Obstructions
