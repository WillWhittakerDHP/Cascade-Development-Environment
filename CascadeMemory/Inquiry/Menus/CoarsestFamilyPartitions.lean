import CascadeMemory.Inquiry.Menus.SufficientPartitions
import Mathlib.Order.CompleteLattice.Basic

/-!
# The coarsest partition whose blocks lie in a family of sets

Let `𝓐` be a family of subsets of `X` that contains the singletons.  Among the partitions of `X` whose blocks belong to
`𝓐` there is a coarsest one iff, for each point, the union of the members through that point is a member
(`exists_isGreatest_blocks_iff`); the blocks of the coarsest partition are then these unions.  The family need not be
closed under subsets, so it may be the connected sets of a space, or the convex sets of an order.

If every member lies in a maximal one, the condition says that two members that meet lie in a common member
(`star_mem_iff_common`), and that the maximal members are pairwise disjoint (`star_mem_iff_disjoint`).  The common
member cannot be taken to be the union (`union_not_needed`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.FamilyPartitions

open Set
open SufficientPartitions (blockSetoid)

variable {X : Type*} {𝓐 : Set (Set X)}

/-- The union of the members of `𝓐` through `x`. -/
def star (𝓐 : Set (Set X)) (x : X) : Set X := ⋃₀ {A | A ∈ 𝓐 ∧ x ∈ A}

theorem exists_isGreatest_blocks_iff (h1 : ∀ x, {x} ∈ 𝓐) :
    (∃ s, IsGreatest {s : Setoid X | ∀ x, {y | s x y} ∈ 𝓐} s) ↔ ∀ x, star 𝓐 x ∈ 𝓐 := by
  constructor
  · rintro ⟨s, hs, hmax⟩ x
    have : star 𝓐 x = {y | s x y} := by
      refine Subset.antisymm ?_ fun y hy => ⟨_, ⟨hs x, s.refl x⟩, hy⟩
      rintro y ⟨A, ⟨hA, hx⟩, hy⟩
      refine hmax (a := blockSetoid A) (fun z => ?_) (.inr ⟨hx, hy⟩)
      by_cases hz : z ∈ A
      · convert hA using 1
        ext w
        exact ⟨by rintro (rfl | h); exacts [hz, h.2], fun h => .inr ⟨hz, h⟩⟩
      · convert h1 z using 1
        ext w
        exact ⟨by rintro (rfl | h); exacts [rfl, (hz h.1).elim], fun h => .inl (Eq.symm h)⟩
    exact this ▸ hs x
  · intro h
    let s : Setoid X := ⟨fun x y => y ∈ star 𝓐 x, fun x => ⟨{x}, ⟨h1 x, rfl⟩, rfl⟩,
      fun ⟨A, ⟨hA, hx⟩, hy⟩ => ⟨A, ⟨hA, hy⟩, hx⟩, fun {x y z} ⟨A, ⟨hA, hx⟩, hy⟩ hz =>
        ⟨star 𝓐 y, ⟨h y, ⟨A, ⟨hA, hy⟩, hx⟩⟩, hz⟩⟩
    exact ⟨s, h, fun t ht x y hxy => ⟨_, ⟨ht x, t.refl x⟩, hxy⟩⟩

theorem star_mem_iff_common (h1 : ∀ x, {x} ∈ 𝓐) (hm : ∀ A ∈ 𝓐, ∃ M, A ⊆ M ∧ Maximal (· ∈ 𝓐) M) :
    (∀ x, star 𝓐 x ∈ 𝓐) ↔ ∀ A ∈ 𝓐, ∀ B ∈ 𝓐, (A ∩ B).Nonempty → ∃ C ∈ 𝓐, A ∪ B ⊆ C := by
  constructor
  · rintro h A hA B hB ⟨x, ha, hb⟩
    exact ⟨_, h x, union_subset (fun _ k => ⟨A, ⟨hA, ha⟩, k⟩) fun _ k => ⟨B, ⟨hB, hb⟩, k⟩⟩
  · intro h x
    obtain ⟨M, hxM, hM⟩ := hm _ (h1 x)
    have : star 𝓐 x = M := Subset.antisymm (sUnion_subset fun A ⟨hA, hx⟩ => by
      obtain ⟨C, hC, hs⟩ := h M hM.1 A hA ⟨x, hxM rfl, hx⟩
      exact subset_union_right.trans (hs.trans (hM.2 hC (subset_union_left.trans hs))))
      fun _ k => ⟨M, ⟨hM.1, hxM rfl⟩, k⟩
    exact this ▸ hM.1

theorem star_mem_iff_disjoint (h1 : ∀ x, {x} ∈ 𝓐) (hm : ∀ A ∈ 𝓐, ∃ M, A ⊆ M ∧ Maximal (· ∈ 𝓐) M) :
    (∀ x, star 𝓐 x ∈ 𝓐) ↔ {M | Maximal (· ∈ 𝓐) M}.PairwiseDisjoint id := by
  refine ⟨fun h M hM N hN hne => disjoint_left.2 fun x hx hx' => hne ?_, fun h => (star_mem_iff_common h1 hm).2 ?_⟩
  · have k {M : Set X} (hM : Maximal (· ∈ 𝓐) M) (hx : x ∈ M) : M = star 𝓐 x :=
      hM.eq_of_subset (h x) fun _ k => ⟨M, ⟨hM.1, hx⟩, k⟩
    exact (k hM hx).trans (k hN hx').symm
  · rintro A hA B hB ⟨x, ha, hb⟩
    obtain ⟨M, hAM, hM⟩ := hm A hA
    obtain ⟨N, hBN, hN⟩ := hm B hB
    exact ⟨M, hM.1, union_subset hAM (h.elim_set hM hN x (hAM ha) (hBN hb) ▸ hBN)⟩

theorem union_not_needed : ∃ 𝓐 : Set (Set (Fin 4)), (∀ x, {x} ∈ 𝓐) ∧ (∀ x, star 𝓐 x ∈ 𝓐) ∧
    ∃ A ∈ 𝓐, ∃ B ∈ 𝓐, (A ∩ B).Nonempty ∧ A ∪ B ∉ 𝓐 := by
  refine ⟨{A | A = univ ∨ A = {0, 1} ∨ A = {1, 2} ∨ ∃ x, A = {x}}, fun x => .inr (.inr (.inr ⟨x, rfl⟩)),
    fun x => .inl ?_, {0, 1}, .inr (.inl rfl), {1, 2}, .inr (.inr (.inl rfl)), ⟨1, by simp⟩, ?_⟩
  · exact eq_univ_of_forall fun y => ⟨univ, ⟨.inl rfl, trivial⟩, trivial⟩
  · rintro (h | h | h | ⟨x, h⟩)
    · have : (3 : Fin 4) ∈ ({0, 1} ∪ {1, 2} : Set (Fin 4)) := h ▸ trivial
      simp at this
    · have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ (by simp)
      simp at this
    · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ (by simp)
      simp at this
    · have a : (0 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ (by simp)
      have b : (1 : Fin 4) ∈ ({x} : Set (Fin 4)) := h ▸ (by simp)
      simp only [mem_singleton_iff] at a b
      exact absurd (a.trans b.symm) (by decide)

end Cascade.Inquiry.Menus.FamilyPartitions
