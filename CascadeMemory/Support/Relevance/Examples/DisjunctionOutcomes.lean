import CascadeMemory.Support.Relevance.Instances

/-!
# What one outcome warrants for a disjunction

One true disjunct settles that the disjunction holds, and one false disjunct settles nothing: the dual of the
conjunction (`And2.warrant_without_determination`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance.Examples.Disjunction

open Answer Family

theorem warrant_of_true (i : Fin 2) :
    Field (restrict Set.univ fun x => x i = true) ff = {true} ∧
      Field (restrict Set.univ fun x => x i = false) ff = Set.univ := by
  constructor
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      fin_cases i <;> simp_all [ff]
    · rintro _ rfl
      exact ⟨fun _ => true, ⟨trivial, rfl⟩, rfl⟩
  · refine Set.eq_univ_of_forall fun r => ⟨fun j => if j = i then false else r, ⟨trivial, by simp⟩, ?_⟩
    fin_cases i <;> simp [ff]

end Cascade.Support.Relevance.Examples.Disjunction
