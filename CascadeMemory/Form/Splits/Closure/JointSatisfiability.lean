import CascadeMemory.Form.Splits.Closure.Basic

/-!
# Satisfying conditions block by block

The coordinates are grouped into blocks by `blk`, and each condition `P j` reads only the block `b j`.  All the
conditions hold of one configuration exactly when, for each block, the conditions that read it hold of one
configuration (`exists_forall_iff_blockwise`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits

theorem exists_forall_iff_blockwise {ι κ J : Type} {X : ι → Type} (blk : ι → κ) (b : J → κ)
    {P : J → (∀ i, X i) → Prop} (hP : ∀ j, Local blk (b j) (P j)) :
    (∃ x, ∀ j, P j x) ↔ ∀ k, ∃ x, ∀ j, b j = k → P j x := by
  refine ⟨fun ⟨x, h⟩ _ => ⟨x, fun j _ => h j⟩, fun h => ?_⟩
  choose y hy using h
  exact ⟨glue blk y, fun j => (hP j _ _ (glue_agree blk y (b j))).2 (hy (b j) j rfl)⟩

end Cascade.Form.Splits
