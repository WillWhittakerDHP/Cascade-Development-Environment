import CascadeMemory.Representatives.Verdicts.Restriction

/-!
# Restriction is not a function of the pool

`pool_inter` restricts a pool by evidence of the form "contains these edges".  For evidence of another form the pool of
the survivors can depend on the family and not only on its pool (`pool_not_determines_inter`).
-/

set_option autoImplicit false

namespace Cascade.Representatives

open Excursion.Pooling

theorem pool_not_determines_inter :
    let A : ℕ → Bool → Bool → Prop := fun j x y => j = 1 ∧ x = false ∧ y = true
    let B : ℕ → Bool → Bool → Prop := fun j x y => j = 1 ∧ x = true ∧ y = false
    let e : Set (ℕ → Bool → Bool → Prop) := {ρ | ¬ ρ 1 true false}
    pool {A, B} = pool {fun j x y => A j x y ∨ B j x y} ∧
      pool ({A, B} ∩ e) = A ∧ pool ({fun j x y => A j x y ∨ B j x y} ∩ e) = fun _ _ _ => False := by
  intro A B e
  refine ⟨?_, ?_, ?_⟩ <;> funext j x y <;> simp [pool, A, B, e, or_and_right, exists_or]

end Cascade.Representatives
