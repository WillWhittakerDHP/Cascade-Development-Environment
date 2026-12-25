import CascadeMemory.Withdrawal.Supports.Nogoods

/-!
# Label covering is not necessary, and exclusions by the frozen laws alone

That every consistent excluder contains a label member (`LabelCovers`) is sufficient for the supports to be the label
members and the nogoods above none (`supports_eq`), and not necessary, even when that equation holds at every reading
(`sharp_without_labelCovers`, on all sets of numbers, with the reading whether the set is finite).  A reading that the
laws frozen into the carrier exclude by themselves has the empty set as its only support, and no other reading does
(`frozen_supports_eq_empty_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Supports

open Cascade.Support (fam Excludes IsSupport)

variable {X Y ι : Type} {Γ : Set X} {prem : ι → X → Prop} {ρ : X → Y} {r : Y}

theorem frozen_supports_eq_empty_iff {K : Set ι} :
    {S | IsSupport (fam Γ prem K) (frozenPrem prem K) ρ {r} Set.univ S} = {∅} ↔ Excludes Γ prem ρ {r} K := by
  have e := frozen_excludes_iff (Γ := Γ) (prem := prem) (ρ := ρ) (K := K) r ∅
  rw [Set.image_empty, Set.empty_union] at e
  rw [← e, setOf_isSupport_univ]
  exact ⟨fun h => (h.symm ▸ rfl : ∅ ∈ {S | Minimal _ S}).1, fun h => Set.ext fun S =>
    ⟨fun hS => Set.subset_empty_iff.1 (hS.2 h (Set.empty_subset S)), fun hS =>
      hS ▸ ⟨h, fun _ _ _ => Set.empty_subset _⟩⟩⟩

theorem sharp_without_labelCovers :
    let prem : ℕ → Set ℕ → Prop := fun i A => i ∈ A
    (∀ r, {S | IsSupport Set.univ prem Set.Finite {r} Set.univ S} = Label Set.univ prem Set.Finite r ∪
      {N | N ∈ Nogoods Set.univ prem ∧ ¬ ∃ L ∈ Label Set.univ prem Set.Finite r, L ⊆ N}) ∧
      ¬ LabelCovers Set.univ prem Set.Finite True := by
  intro prem
  have hne (S : Set ℕ) : (fam Set.univ prem S).Nonempty := ⟨S, trivial, fun _ h => h⟩
  have hex (S : Set ℕ) : Excludes Set.univ prem Set.Finite {True} S ↔ S.Infinite :=
    ⟨fun h hS => h S ⟨trivial, fun _ h => h⟩ (eq_true hS), fun h A hA hr => h ((of_eq_true hr).subset hA.2)⟩
  refine ⟨fun r => (supports_subset r).antisymm (Set.union_subset (label_subset_supports r)
    fun N hN => ((hne N).ne_empty hN.1.1).elim), fun h => ?_⟩
  obtain ⟨L, hL, -⟩ := h _ ((hex _).2 Set.infinite_univ) (hne _)
  have hi := (hex L).1 hL.2.2.1
  obtain ⟨a, ha⟩ := hi.nonempty
  exact hL.2.2.2 _ (Set.sdiff_singleton_ssubset.2 ha) (hne _) ((hex _).2 (hi.sdiff (Set.finite_singleton a)))

end Cascade.Withdrawal.Supports
