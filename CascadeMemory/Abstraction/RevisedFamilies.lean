import Cascade.Abstraction

/-!
# A revised family can defeat the factor and keep the view

The revision from `[1, 3]` to `[2, 3]` in `one_shot_not_update_stable` defeats the old factor of the question through
the view `α6`, but another factor serves (`revision_defeats_factor`).  The view itself fails exactly on the families
that contain both `1` and `2` (`α6_sufficient_iff`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction

theorem revision_defeats_factor : Sufficient [1, 3] q6 α6 (fun v => v == 1 || v == 3) ∧
    ¬ Sufficient [2, 3] q6 α6 (fun v => v == 1 || v == 3) ∧ Sufficient [2, 3] q6 α6 (· == 3) := by
  unfold Sufficient; decide

theorem α6_sufficient_iff (ws : List (Fin 4)) :
    (∃ q' : Fin 4 → Bool, Sufficient ws q6 α6 q') ↔ ¬ (1 ∈ ws ∧ 2 ∈ ws) := by
  constructor
  · rintro ⟨q', h⟩ ⟨h1, h2⟩
    exact absurd ((h 1 h1).trans (h 2 h2).symm) (by decide)
  · intro h
    by_cases h1 : 1 ∈ ws
    · refine ⟨fun v => v == 1 || v == 3, fun w hw => ?_⟩
      have : w ≠ 2 := fun e => h ⟨h1, e ▸ hw⟩
      clear hw; revert w; decide
    · refine ⟨(· == 3), fun w hw => ?_⟩
      have : w ≠ 1 := fun e => h1 (e ▸ hw)
      clear hw; revert w; decide

end Cascade.Abstraction
