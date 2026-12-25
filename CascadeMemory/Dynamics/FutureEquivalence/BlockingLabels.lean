import CascadeMemory.Dynamics.FutureEquivalence.LeastTranslation
import CascadeMemory.Withdrawal.BlockingSets

/-!
# Labelled literals and blocking labels

After the labels in `W` are withdrawn, the family of a state consists of the points of the base whose blocking labels
all lie in `W` (`fam_remove_eq`).  So under a separating observation future equivalence is equality of the blocking
labels at every point of the base (`fut_full_iff_blockingLabels`).  The families left by withdrawals of at most `h`
labels agree exactly if at every point the blocking labels are equal or both number more than `h`
(`fam_remove_upTo_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.LeastTranslation

open Withdrawal.SurvivalDepth (blockers survives_iff sep_subset_upTo_iff)

variable {X Y L : Type*} [DecidableEq L] {B : Set X}

open Classical in
/-- The labels of the literals that fail at `x`: the blocking sources of `x`, each literal claiming the set where it
holds. -/
noncomputable def blockingLabels (S : State L X) (x : X) : Finset L :=
  blockers (S.map fun t => (t.label, t.holds)).toFinset (fun φ x => x ∈ φ) x

theorem fam_remove_eq (S : State L X) (W : Finset L) : Fam B (remove S W) = {x ∈ B | blockingLabels S x ⊆ W} := by
  classical
  ext x
  simp only [Fam, mem_remove, and_imp, Set.mem_setOf_eq, blockingLabels, ← survives_iff]
  simp

theorem fam_remove_upTo_iff (S S' : State L X) (h : ℕ) :
    (∀ W : Finset L, W.card ≤ h → Fam B (remove S W) = Fam B (remove S' W)) ↔ ∀ x ∈ B,
      blockingLabels S x = blockingLabels S' x ∨ (h < (blockingLabels S x).card ∧ h < (blockingLabels S' x).card) := by
  simp only [fam_remove_eq, sep_subset_upTo_iff]

theorem fut_full_iff_blockingLabels [Nonempty L] {π : X → Y} {C : Set (Set X)} (hsep : Separating B (FiniteMeets C) π)
    (S S' : State L X) : Fut B π (Menu C Set.univ) S S' ↔ ∀ x ∈ B, blockingLabels S x = blockingLabels S' x := by
  simp only [fut_menu_iff hsep, Set.subset_univ, true_imp_iff]
  refine ⟨fun H x hx => ?_, fun H W => ?_⟩
  · exact ((fam_remove_upTo_iff S S' _).1 (fun W _ => H W) x hx).resolve_right fun k => k.1.false
  · simp only [fam_remove_eq]
    exact Set.ext fun x => and_congr_right fun hx => by rw [H x hx]

end Cascade.Dynamics.FutureEquivalence.LeastTranslation
