import Mathlib.Order.Setoid.Partition

/-!
# Cascade.PriorArt.Partition — partitions, the refinement order, and questions as partitions

This module states the classical notions that the books use, with their sources, and imports only
Mathlib.

**Partitions and refinement.**  A partition `P = {B₁, …, B_k}` of a set `N` is a collection of
nonempty, pairwise disjoint blocks whose union is `N`; `P ≤ Q` (`P` *refines* `Q`) when every
block of `P` is contained in a block of `Q` [R. P. Stanley, *Enumerative Combinatorics* vol. 1,
2nd ed., §1.9 and Example 3.1.1(d)].  Mathlib represents an equivalence relation as a `Setoid α`,
its blocks as `Setoid.classes`, a partition as `Setoid.IsPartition`, and the order `r ≤ s` on
setoids as inclusion of relations.  `isPartition_iff_blocks` and `refines_iff_blocks` prove that
these are Stanley's definitions, with the same orientation: **finer is smaller**; the bottom is
the partition into singletons and the top the one-block partition.

**Questions as partitions.**  J. Groenendijk and M. Stokhof ("On the semantics of questions and
the pragmatics of answers", 1984, §1) take a question to denote a partition of the set of indices
whose blocks are its possible semantic answers; a yes/no question induces a bipartition.  The
partition induced by an answer function `f : I → A` is its kernel `Setoid.ker f`
(`answerPartition`).  A question whose answer is a function of another's is coarser
(`ker_le_ker_comp`): more information is lower in the refinement order.
-/

namespace Cascade.PriorArt.Partition

/-- **Mathlib's `IsPartition` is Stanley's definition**: nonempty, pairwise disjoint blocks whose
union is the whole set. -/
theorem isPartition_iff_blocks {α : Type*} (c : Set (Set α)) :
    Setoid.IsPartition c ↔ (∀ b ∈ c, b.Nonempty) ∧ c.PairwiseDisjoint id ∧ ⋃₀ c = Set.univ := by
  constructor
  · intro h
    exact ⟨fun b hb => Setoid.nonempty_of_mem_partition h hb, h.pairwiseDisjoint, h.sUnion_eq_univ⟩
  · rintro ⟨hne, hd, hu⟩
    refine ⟨fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨x, hx⟩ := hne ∅ h0
      exact Set.notMem_empty x hx
    · have ha : a ∈ ⋃₀ c := by rw [hu]; exact Set.mem_univ a
      obtain ⟨b, hb, hab⟩ := Set.mem_sUnion.mp ha
      refine ⟨b, ⟨hb, hab⟩, fun b' hb'' => ?_⟩
      obtain ⟨hb', hab'⟩ := hb''
      by_contra hne'
      exact Set.disjoint_left.mp (hd hb' hb hne') hab' hab

/-- **Mathlib's `≤` on setoids is Stanley's refinement order:** `r ≤ s` iff every block of `r` is
contained in some block of `s`. -/
theorem refines_iff_blocks {α : Type*} (r s : Setoid α) :
    r ≤ s ↔ ∀ b ∈ r.classes, ∃ c ∈ s.classes, b ⊆ c := by
  constructor
  · rintro h b ⟨y, rfl⟩
    exact ⟨{x | s x y}, ⟨y, rfl⟩, fun x hx => h hx⟩
  · intro h x y hxy
    obtain ⟨c, ⟨z, rfl⟩, hc⟩ := h {w | r w y} ⟨y, rfl⟩
    have hx : s x z := hc hxy
    have hy : s y z := hc (r.refl' y)
    exact s.trans' hx (s.symm' hy)

/-- The bottom partition is the partition into singletons. -/
theorem bot_rel_iff {α : Type*} (x y : α) : (⊥ : Setoid α) x y ↔ x = y := Iff.rfl

/-- The top partition has one block. -/
theorem top_rel {α : Type*} (x y : α) : (⊤ : Setoid α) x y := trivial

/-- The partition of the indices `I` induced by an answer function `f : I → A`: two indices are
in one block iff they give the same answer. -/
def answerPartition {I A : Type*} (f : I → A) : Setoid I := Setoid.ker f

theorem answerPartition_isPartition {I A : Type*} (f : I → A) :
    Setoid.IsPartition (answerPartition f).classes :=
  Setoid.isPartition_classes _

/-- A question whose answer is a function of another's is **coarser**. -/
theorem ker_le_ker_comp {α β γ : Type*} (f : α → β) (g : β → γ) :
    Setoid.ker f ≤ Setoid.ker (g ∘ f) := by
  intro x y h
  simp only [Setoid.ker_def, Function.comp_apply] at h ⊢
  rw [h]

end Cascade.PriorArt.Partition
