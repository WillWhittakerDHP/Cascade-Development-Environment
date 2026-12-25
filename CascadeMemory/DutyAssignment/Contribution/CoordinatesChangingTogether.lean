import CascadeMemory.DutyAssignment.Contribution.ButFor
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Two coordinates that change together

On the family `{00, 11}` no admitted change is a change of one coordinate, so for no criterion is either coordinate
but-for (`not_pivotal_correlated`), though the two jointly can be (`minimalCause_correlated`).  Structural equations
with the same solutions can differ under an intervention: when coordinate `1` copies coordinate `0`, setting coordinate
`0` carries coordinate `1` along, and when coordinate `0` copies coordinate `1` it leaves it free
(`correlated_leaves_intervention_open`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Contribution

open Support.Relevance.Examples.CorrelatedFamily (DD)

theorem eq_of_mem_correlated {x y : Fin 2 → Bool} (hx : x ∈ DD) (hy : y ∈ DD) {i : Fin 2} (h : x i = y i) :
    x = y := by
  change x 0 = x 1 at hx
  change y 0 = y 1 at hy
  funext j
  fin_cases i <;> fin_cases j <;> simp_all

theorem not_pivotal_correlated (C : Set (Fin 2 → Bool)) (i : Fin 2) (x : Fin 2 → Bool) : ¬ Pivotal DD C i x := by
  rintro ⟨hx, hC, y, hy, h, hn⟩
  exact hn (eq_of_mem_correlated hx hy (h (1 - i) (by omega)) ▸ hC)

theorem minimalCause_correlated {x : Fin 2 → Bool} (hx : x ∈ DD) : MinimalCause DD {x} Set.univ x := by
  refine ⟨⟨hx, rfl, fun j => !x j, congrArg _ hx, fun j hj => absurd trivial hj, fun h => ?_⟩, ?_⟩
  · simpa using congrFun h 0
  · rintro S hS ⟨-, -, y, hy, h, hn⟩
    obtain ⟨i, -, hi⟩ := Set.exists_of_ssubset hS
    exact hn (eq_of_mem_correlated hx hy (h i hi)).symm

theorem correlated_leaves_intervention_open :
    let F : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => x 0
    let G : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => x 1
    {x | x = F x} = DD ∧ {x | x = G x} = DD ∧
      {x | x 0 = true ∧ x 1 = F x 1} = {![true, true]} ∧
      {x | x 0 = true ∧ x 1 = G x 1} = {![true, false], ![true, true]} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp only [DD, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    revert x <;> decide

end Cascade.DutyAssignment.Contribution
