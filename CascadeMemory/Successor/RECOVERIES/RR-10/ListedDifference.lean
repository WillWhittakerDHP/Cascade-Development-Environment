import Cascade.Approximation

/-! Verdict class and full answer field for the actual listed bounds evaluator. -/
namespace VersionMRecovery

open Cascade.Approximation Cascade.Answer

/-- Although every intermediate target is underdetermined, M's listed operation
    reports two different answer lists: the third possible answer is unsettled. -/
theorem class_fixed_field_open :
    evalBounds ([0, 1] : List (Fin 3)) [0, 1, 2] id = .between [0, 1] [0, 1, 2] ∧
      ∀ G, Bounds (setOf ([0, 1] : List (Fin 3))) G (setOf [0, 1, 2]) →
        Field.Underdetermined G id := by
  constructor
  · rfl
  · intro G hG
    exact underdetermined_of_inner hG ⟨0, by change (0 : Fin 3) ∈ [0, 1]; decide, 1, by change (1 : Fin 3) ∈ [0, 1]; decide, by decide⟩

end VersionMRecovery
