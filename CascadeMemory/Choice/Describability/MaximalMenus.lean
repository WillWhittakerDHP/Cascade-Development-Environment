import CascadeMemory.Choice.Describability.Obstructions

/-!
# Quotients, sufficient maximal menus, and supply without describability

When every test factors through one map `p`, a family of menus is describable on `Γ` exactly when it is describable on
`p '' Γ` (`describable_comp_iff`). A maximal menu outside a describable family may be sufficient at free allowance,
every one of its joint cells resolving (`describable_with_sufficient_maximal`). For any upper family over finitely
many tests, describable or not, the additions that bring a held menu into it are those reaching outside every maximal
non-member that contains the held menu; so the least supply at a bounded allowance is a minimum hitting set of the
complements of those menus, which need not be breaker sets.
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal Settling _root_.Inquiry.Resolution

variable {X Q ι O : Type}

theorem describable_comp_iff {g : ι → Q → O} {p : X → Q} {Γ : Set X} {F : Set (Set ι)} :
    Describable (fun i => g i ∘ p) Γ F ↔ Describable g (p '' Γ) F := by
  have hb (i : ι) (S : Set X) : Breaks (fun i => g i ∘ p) i S ↔ Breaks g i (p '' S) := by simp [Breaks]
  constructor
  · rintro ⟨E, hE, h⟩
    exact ⟨(p '' ·) '' E, Set.forall_mem_image.2 fun S hS => Set.image_mono (hE S hS),
      fun J => by simp [h, hb]⟩
  · rintro ⟨E, hE, h⟩
    refine ⟨(Γ ∩ p ⁻¹' ·) '' E, Set.forall_mem_image.2 fun _ _ => Set.inter_subset_left, fun J => ?_⟩
    simp only [h, Set.forall_mem_image, hb, Set.image_inter_preimage]
    exact forall₂_congr fun S hS => by rw [Set.inter_eq_right.2 (hE S hS)]

theorem union_mem_iff_forall_maximal [Finite ι] {F : Set (Set ι)} (hF : IsUpperSet F) {A B : Set ι} :
    A ∪ B ∈ F ↔ ∀ M, Maximal (· ∉ F) M → A ⊆ M → ∃ i ∈ B, i ∉ M := by
  refine ⟨fun h M hM hA => Set.not_subset.1 fun hB => hM.1 (hF (Set.union_subset hA hB) h), fun h => ?_⟩
  by_contra hn
  obtain ⟨M, hle, hM⟩ := Finite.exists_le_maximal (p := (· ∉ F)) hn
  obtain ⟨i, hi, hiM⟩ := h M hM (Set.subset_union_left.trans hle)
  exact hiM (hle (.inr hi))

open Examples.DuplicatedCase in
theorem describable_with_sufficient_maximal :
    let F : Set (Set (Fin 3)) := {J | Settleable R t J 1 Set.univ}
    Describable t Set.univ F ∧ Maximal (· ∉ F) {0, 1} ∧ Sufficient (mentionSome R) t {0, 1} Set.univ := by
  refine ⟨describable, ?_, fun x _ => ⟨c x, fun y hy => agree01 y x (hy.2 0 (by simp)) (hy.2 1 (by simp))⟩⟩
  simpa only [Set.mem_setOf_eq, settleable_one_iff] using Examples.AllowanceMenus.maximal01

end Cascade.Choice.Describability
