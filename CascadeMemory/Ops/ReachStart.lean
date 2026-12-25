import Ops.Direct

/-!
# The start region is not in the reach

`Ops.reach` collects the blobs at the end of walks of at least one active edge, so the region it starts from need not
lie in it.  `Cascade.Language.Reach.reach` contains its start (`Language.Reach.subset_reach`).
-/

set_option autoImplicit false

namespace Cascade.Ops.ReachStart

open _root_.Ops

theorem exists_region_not_reach : ∃ (I : Input) (sh : Shape) (b m a : ℕ),
    bget (Reg I sh b) a = true ∧ bget (reach I sh b m) a = false :=
  ⟨⟨1, [[some 0]], ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0]⟩, [], [], [], []⟩,
    ⟨.tt, [], 0, 0, 0, [], 1, .all⟩, 0, 0, 0, by decide⟩

end Cascade.Ops.ReachStart
