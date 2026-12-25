import CascadeMemory.FutureTests.Calculus.Interface
import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Reports of a choice of next act

That some case can take `a` and then have both `b` and `c` open to it is a test on families, but the tests pulled back
along words need not decide it (`choice_not_covered`).  The tests of this kind over answers `Q` are those got from `Q`
by pulling back along letters and intersecting (`P₂bare R Q`).  A record determines them after every word exactly when
its tests cover each of them (`determines_choices_iff`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

theorem determines_choices_iff {X O : Type*} (R : O → X → X → Prop) (S Q : Set (Set X)) :
    (∀ D E, Same S D E → ∀ w, Same (P₂bare R Q) (run R D w) (run R E w)) ↔ ∀ T ∈ P₂bare R Q, Covered S T := by
  rw [future_iff_covered]
  refine ⟨fun h => h [], fun h w T hT => h _ ?_⟩
  induction w with
  | nil => exact hT
  | cons o w ih => exact PreInterClosure.step o ih

open Histories.Equivalence.Examples.Branching (S rank rank_step) in
theorem choice_not_covered :
    let R : Fin 3 → Fin 7 → Fin 7 → Prop := S.step
    ¬ Covered (Tests R {Set.univ, {2}, {3}} Set.univ) (pre R 0 (pre R 1 Set.univ ∩ pre R 2 Set.univ)) := by
  intro R h
  have hl (T : Set (Fin 7)) (w : List (Fin 3)) : ∀ x ∈ pull R T w, w.length ≤ rank x := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rintro x ⟨y, hy, hs⟩
      exact Nat.succ_le_of_lt ((ih y hy).trans_lt (rank_step x a y hs))
  -- a test after a word that holds at `0`, the start of `a.(b + c)`, holds at `5`, the start of `a.b + a.c`
  have h5 : ∀ T ∈ ({Set.univ, {2}, {3}} : Set (Set (Fin 7))), ∀ w, 0 ∈ pull R T w → 5 ∈ pull R T w := by
    intro T hT w h0
    have hw := hl T w 0 h0
    match w with
    | [] => rcases hT with rfl | rfl | rfl <;> simp [pull] at h0 ⊢
    | [a] =>
      clear hw
      rcases hT with rfl | rfl | rfl <;>
        simp only [pull, pre, R, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_singleton_iff, true_and] at h0 ⊢ <;>
        revert a <;> decide
    | [a, b] =>
      clear hw
      rcases hT with rfl | rfl | rfl <;>
        simp only [pull, pre, R, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_singleton_iff, true_and] at h0 ⊢ <;>
        revert a b <;> decide
    | _ :: _ :: _ :: w => simp [rank] at hw
  obtain ⟨_, ⟨w, -, T, hT, rfl⟩, h0, hs⟩ := h 0 ⟨1, ⟨⟨2, trivial, by decide⟩, 3, trivial, by decide⟩, by decide⟩
  obtain ⟨y, ⟨⟨z, -, hz⟩, z', -, hz'⟩, hy⟩ := hs (h5 T hT w h0)
  revert hz hz' hy
  revert y z z'
  decide

end Cascade.FutureTests.Calculus
