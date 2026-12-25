import CascadeMemory.Inquiry.RestrictionFutures.Compression

/-!
# The cells of several observations must be kept jointly

Two families can agree on the whole report and on the report in every cell of each observation taken alone, and still
differ in a joint cell.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.Limits.SeparateCells

open _root_.Inquiry.Resolution Compression

theorem separate_cells_not_joint :
    let q : Fin 4 → Bool := fun w => w ≠ 0
    let os : Bool → Fin 4 → Bool := fun i w => w = cond i 2 3
    (∀ i, RFutRep (cells (os i)) (partIssue q) {0, 1} {0, 2, 3}) ∧
      ¬ RFutRep (famCells os) (partIssue q) {0, 1} {0, 2, 3} := by
  intro q os
  have hj : jointCell os Finset.univ (fun _ => false) = {0, 1} := by
    ext w; simp only [jointCell, os, Set.mem_ofPred_eq]; revert w; decide
  refine ⟨fun i => (rfutRep_cells_iff _ _ _ _).2 ?_, fun h => ?_⟩
  · simp only [partIssue, q, os, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_preimage]
    revert i; decide
  · have := ((rfutRep_famCells_iff _ _ _ _).1 h).2 Finset.univ fun _ => false
    rw [hj] at this
    simp only [partIssue, q, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this; decide

end Cascade.Inquiry.RestrictionFutures.Limits.SeparateCells
