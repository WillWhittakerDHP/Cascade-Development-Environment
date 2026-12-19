import Research.AdaptiveRounds

/-!
# A fork's branches can always be grouped into two incompatible parts

Critic note on xp9pa67r §2. The conflict on instrument 1 (`Modes.inst n false`) is
n-ary among the *individual* branches of the mode reading (`Modes.pair_solved`,
`Modes.no_common_solution`). But grouping the branches into two parts (unions of
reading classes) gives two parts, separated by the same reading, whose fixed
solution sets are disjoint, while each part separately has a fixed solution.
So the two-part ("pairwise") form of the selecting-reading conjecture, read with
parts as arbitrary subsets of a cell, holds on this example.
-/

namespace AdaptiveChoice
namespace ForkBipartition

open Modes

variable {X E Y : Type}

/-- General: if no list separates every branch, then for any split of the readings
into `S` and its complement, no list separates both groups. -/
theorem split_disjoint (M : Model X E Y) (B : Y → Pairs X)
    (h : ¬ ∃ w : List E, ∀ y, separates (B y) (M.run (preset w))) (S : Y → Prop) :
    ¬ ∃ w : List E, (∀ y, S y → separates (B y) (M.run (preset w))) ∧
        (∀ y, ¬ S y → separates (B y) (M.run (preset w))) := by
  rintro ⟨w, h1, h2⟩
  exact h ⟨w, fun y => (Classical.em (S y)).elim (h1 y) (h2 y)⟩

/-- Instrument 1, three modes: part P = modes {0,1}, part Q = mode {2}. -/
def B3 (i : Fin 3) : Pairs (Fin 3 × Bool) := (inst 3 false).branch (Dm 3) .M (.inl i)

theorem P_solved : ∀ i : Fin 3, i ≠ 2 →
    separates (B3 i) ((inst 3 false).run (preset [.T 2])) := by
  intro i hi
  exact branch_solved 3 i 2 (Ne.symm hi)

theorem Q_solved : separates (B3 2) ((inst 3 false).run (preset [.T 0])) :=
  branch_solved 3 2 0 (by decide)

theorem P_Q_incompatible :
    ¬ ∃ w : List (Test 3), (∀ i : Fin 3, i ≠ 2 → separates (B3 i) ((inst 3 false).run (preset w))) ∧
      separates (B3 2) ((inst 3 false).run (preset w)) := by
  rintro ⟨w, h1, h2⟩
  apply no_common_solution 3
  refine ⟨w, fun i => ?_⟩
  by_cases hi : i = 2
  · subst hi; exact h2
  · exact h1 i hi

end ForkBipartition
end AdaptiveChoice
