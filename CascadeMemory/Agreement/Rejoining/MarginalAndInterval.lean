import Cascade.Family.Hull
import CascadeMemory.Agreement.Rejoining.MarginalHull

/-!
# The marginal product and the interval hull

Split a set along `P`, so that a subset is the pair of its parts inside and outside `P`.  Recombining the parts of
the members of a family `F` stays within the interval between the intersection and the union of `F`, the closure
for questions monotone along inclusion (`recombine_subset_conc`), and can be strictly smaller (`recombine_ne_conc`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.MarginalHull
open Family (conc)

/-- The sets whose two parts are each the part of some member of `F`. -/
def recombine {E : Type} (P : Set E) (F : Set (Set E)) : Set (Set E) :=
  (fun X => (X ∩ P, X \ P)) ⁻¹' hull ((fun X => (X ∩ P, X \ P)) '' F)

theorem recombine_subset_conc {E : Type} (P : Set E) (F : Set (Set E)) : recombine P F ⊆ conc (Family.hull F) := by
  rintro X ⟨⟨_, ⟨A, hA, rfl⟩, hAX⟩, ⟨_, ⟨B, hB, rfl⟩, hBX⟩⟩
  have hi : ∀ e ∈ P, (e ∈ A ↔ e ∈ X) := fun e he => by simpa [he] using Set.ext_iff.1 hAX e
  have ho : ∀ e ∉ P, (e ∈ B ↔ e ∈ X) := fun e he => by simpa [he] using Set.ext_iff.1 hBX e
  constructor <;> intro e he <;> by_cases hP : e ∈ P
  · exact (hi e hP).1 (he A hA)
  · exact (ho e hP).1 (he B hB)
  · exact ⟨A, hA, (hi e hP).2 he⟩
  · exact ⟨B, hB, (ho e hP).2 he⟩

theorem recombine_ne_conc : ∃ (P : Set (Fin 3)) (F : Set (Set (Fin 3))),
    recombine P F = F ∧ ∅ ∈ conc (Family.hull F) ∧ ∅ ∉ F := by
  refine ⟨{0, 1}, {{0}, {1}}, Set.Subset.antisymm ?_ fun X hX => subset_hull _ ⟨X, hX, rfl⟩, ?_, ?_⟩
  · rintro X ⟨⟨_, ⟨A, hA, rfl⟩, hAX⟩, ⟨_, ⟨B, hB, rfl⟩, hBX⟩⟩
    suffices A = X from this ▸ hA
    rw [← Set.inter_union_sdiff A {0, 1}, ← Set.inter_union_sdiff X {0, 1}]
    refine congrArg₂ _ hAX (.trans ?_ hBX)
    have : ∀ C ∈ ({{0}, {1}} : Set (Set (Fin 3))), C \ {0, 1} = ∅ := by simp [Set.sdiff_eq_empty]
    exact (this A hA).trans (this B hB).symm
  · simp [conc, Family.hull]
  · simp [Set.ext_iff]

end Cascade.Agreement.Rejoining.MarginalHull
