import CascadeMemory.Withdrawal.Core
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Restrictions and additions together

Stocks may be both restricted and enlarged.  For an upward-closed family each of whose members contains a ground, two
stocks then have the same future exactly when they agree on the union of the grounds (`fut_restrictOrAdd_iff`).  Every
word of restrictions and additions has the effect of one restriction followed by one addition
(`runOps_restrictOrAdd`), so for any family the future is already settled by these two steps
(`fut_restrictOrAdd_iff_two_step`), and the criterion holds for them too (`two_step_iff`).  Agreement
after every restriction and agreement after every addition do not together give this (`separate_futures_not_mixed`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

open Ledgers.EntryLedger (Fut le_fut runOps)

variable {α : Type}

/-- Restrict the stock, or add to it. -/
def restrictOrAdd (C : Set α) : Set α ⊕ Set α → Set α
  | .inl E => C ∩ E
  | .inr E => C ∪ E

theorem fut_restrictOrAdd_iff {U : Set (Set α)} (hU : IsUpperSet U) (hc : MinComplete U Set.univ) {C C' : Set α} :
    Fut restrictOrAdd (· ∈ U) Set.univ C C' ↔ C ∩ ⋃₀ {S | IsGround U S} = C' ∩ ⋃₀ {S | IsGround U S} := by
  constructor
  · have key {C C' : Set α} (h : Fut restrictOrAdd (· ∈ U) Set.univ C C') :
        C ∩ ⋃₀ {S | IsGround U S} ⊆ C' := by
      rintro x ⟨hx, S, hS, hxS⟩
      by_contra hx'
      have h1 : (C ∩ S) ∪ S \ C ∈ U ↔ (C' ∩ S) ∪ S \ C ∈ U :=
        iff_of_eq (h [.inl S, .inr (S \ C)] (by simp))
      refine hS.2 _ ⟨?_, fun hs => ?_⟩ (h1.1 (hU ?_ hS.1))
      · exact Set.union_subset Set.inter_subset_right Set.sdiff_subset
      · exact (hs hxS).elim (fun k => hx' k.1) fun k => k.2 hx
      · intro y hy; by_cases hyC : y ∈ C
        exacts [.inl ⟨hyC, hy⟩, .inr ⟨hy, hyC⟩]
    exact fun h => Set.Subset.antisymm (Set.subset_inter (key h) Set.inter_subset_right)
      (Set.subset_inter (key fun w hw => (h w hw).symm) Set.inter_subset_right)
  · have mem (C : Set α) : C ∈ U ↔ C ∩ ⋃₀ {S | IsGround U S} ∈ U := by
      refine ⟨fun h => ?_, hU Set.inter_subset_left⟩
      obtain ⟨S, hSC, hS⟩ := hc C (Set.subset_univ _) h
      exact hU (Set.subset_inter hSC (Set.subset_sUnion_of_mem hS)) hS.1
    refine le_fut (fun C C' => C ∩ ⋃₀ {S | IsGround U S} = C' ∩ ⋃₀ {S | IsGround U S})
      (fun C C' h => propext (by rw [mem C, h, ← mem C'])) ?_
    rintro C C' (E | E) - h
    · simp only [restrictOrAdd, Set.inter_right_comm _ E, h]
    · simp only [restrictOrAdd, Set.union_inter_distrib_right, h]

theorem runOps_restrictOrAdd (w : List (Set α ⊕ Set α)) :
    ∃ A B : Set α, ∀ C, runOps restrictOrAdd C w = (C ∩ A) ∪ B := by
  induction w with
  | nil => exact ⟨Set.univ, ∅, fun C => by simp [runOps]⟩
  | cons o w ih =>
    obtain ⟨A, B, h⟩ := ih
    rcases o with E | E
    · exact ⟨E ∩ A, B, fun C => (h _).trans (by simp only [restrictOrAdd, Set.inter_assoc])⟩
    · exact ⟨A, (E ∩ A) ∪ B, fun C =>
        (h _).trans (by simp only [restrictOrAdd, Set.union_inter_distrib_right, Set.union_assoc])⟩

theorem fut_restrictOrAdd_iff_two_step {U : Set (Set α)} {C C' : Set α} :
    Fut restrictOrAdd (· ∈ U) Set.univ C C' ↔ ∀ A B, (C ∩ A) ∪ B ∈ U ↔ (C' ∩ A) ∪ B ∈ U := by
  refine ⟨fun h A B => iff_of_eq (h [.inl A, .inr B] (by simp)), fun h w _ => ?_⟩
  obtain ⟨A, B, e⟩ := runOps_restrictOrAdd w
  simpa only [e] using propext (h A B)

theorem two_step_iff {U : Set (Set α)} (hU : IsUpperSet U) (hc : MinComplete U Set.univ) {C C' : Set α} :
    (∀ A B, (C ∩ A) ∪ B ∈ U ↔ (C' ∩ A) ∪ B ∈ U) ↔ C ∩ ⋃₀ {S | IsGround U S} = C' ∩ ⋃₀ {S | IsGround U S} :=
  fut_restrictOrAdd_iff_two_step.symm.trans (fut_restrictOrAdd_iff hU hc)

theorem separate_futures_not_mixed :
    let U : Set (Set (Fin 3)) := {T | 0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T)}
    IsUpperSet U ∧ SameFuture U {1} {2} ∧ (∀ E, {1} ∪ E ∈ U ↔ {2} ∪ E ∈ U) ∧
      ({1} ∩ {1}) ∪ {0} ∈ U ∧ ({2} ∩ {1}) ∪ {0} ∉ U := by
  refine ⟨fun A B h hA => ⟨h hA.1, hA.2.imp (@h _) (@h _)⟩, fun E => ?_, fun E => ?_, ?_, ?_⟩ <;>
    simp

end Cascade.Withdrawal
