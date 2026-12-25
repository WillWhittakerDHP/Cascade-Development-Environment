import CascadeMemory.Ops.RetainedViews

/-!
# Two removals of duplicates

`Ops.nub` keeps the first occurrence of each member and `List.dedup` the last.  The results are permutations of one
another (`nub_perm_dedup`) and can differ in order (`nub_dedup_order`), so membership and length transfer between them
while positions, such as those of the mask bits over `Ops.Uof`, do not.
-/

set_option autoImplicit false

namespace Cascade.Ops.NubOrder

open _root_.Ops

theorem nub_perm_dedup {α : Type} [DecidableEq α] (l : List α) : (nub l).Perm l.dedup :=
  (List.perm_ext_iff_of_nodup (RetainedViews.nodup_nub l) l.nodup_dedup).2 fun a => by rw [mem_nub, List.mem_dedup]

theorem nub_dedup_order : nub [1, 2, 1] = [1, 2] ∧ [1, 2, 1].dedup = [2, 1] := by decide

end Cascade.Ops.NubOrder
