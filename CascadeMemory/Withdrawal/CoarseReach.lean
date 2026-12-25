import Mathlib

/-!
# Reach between blocks, reach between elements, and the number of grounds, under withdrawal

Withdrawing a ground can break the only path between two elements and leave their blocks joined, and a second ground for
the same step keeps the path, although the steps before the withdrawal are the same with one ground as with two
(`coarse_survives_fine_lost`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.CoarseReach

open Relation

/-- The steps with a ground in `S`, whose entries are a ground with the two elements that it joins. -/
def Step {G V : Type*} (S : Set (G × V × V)) (x y : V) : Prop := ∃ g, (g, x, y) ∈ S

theorem coarse_survives_fine_lost :
    let block : Fin 3 → Bool := (· = 2)
    let one : Set (Fin 3 × Fin 3 × Fin 3) := {(0, 0, 1), (1, 1, 2)}
    let two : Set (Fin 3 × Fin 3 × Fin 3) := insert (2, 0, 1) one
    let withdrawn (S : Set (Fin 3 × Fin 3 × Fin 3)) := {e ∈ S | e.1 ≠ 0}
    Step one = Step two ∧ ReflTransGen (Step one) 0 2 ∧
      Relation.Map (Step (withdrawn one)) block block false true ∧ ¬ ReflTransGen (Step (withdrawn one)) 0 2 ∧
      ReflTransGen (Step (withdrawn two)) 0 2 := by
  intro block one two withdrawn
  refine ⟨?_, .tail (b := 1) (.single ⟨0, by simp [one]⟩) ⟨1, by simp [one]⟩,
    ⟨1, 2, ⟨1, by simp [withdrawn, one]⟩, by decide, by decide⟩, fun h => ?_,
    .tail (b := 1) (.single ⟨2, by simp [withdrawn, two]⟩) ⟨1, by simp [withdrawn, two, one]⟩⟩
  · ext x y
    simp only [Step, one, two, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, exists_or, exists_eq_left]
    tauto
  · obtain h | ⟨y, ⟨g, h, hg⟩, -⟩ := h.cases_head
    · exact absurd h (by decide)
    · simp [one] at h hg
      omega

end Cascade.Withdrawal.CoarseReach
