import CascadeMemory.Reference.Designation.AttributionPreservation
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# The support index determines the blocking sets

The sources that block a case are those supporting a content the case violates.  So the support index of a
claim list decides which cases survive the deletion of any set of sources.
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation

open Cascade.Withdrawal.SurvivalDepth (blockers survives_iff)

theorem blockers_eq_support (xs : List ExClaim) (c : Case) :
    (blockers (xs.map fun x => (x.src, x)).toFinset (fun x c => x.holds c) c : Set ℕ) =
      ⋃ (p : Case → Prop) (_ : ¬ p c), support xs p := by
  ext s
  simp only [blockers, support, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    List.mem_toFinset, List.mem_map, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, rfl⟩
    exact ⟨_, hn, x, hx, rfl, rfl⟩
  · rintro ⟨_, hn, x, hx, rfl, rfl⟩
    exact ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, rfl⟩

theorem survives_iff_support (xs : List ExClaim) (c : Case) (E : Finset ℕ) :
    (∀ x ∈ xs, x.src ∉ E → x.holds c) ↔ ⋃ (p : Case → Prop) (_ : ¬ p c), support xs p ⊆ (E : Set ℕ) := by
  rw [← blockers_eq_support, Finset.coe_subset, ← survives_iff]
  simp

end Cascade.Reference.Designation
