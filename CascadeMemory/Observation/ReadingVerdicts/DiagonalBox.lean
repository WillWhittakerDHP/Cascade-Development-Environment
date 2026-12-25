import CascadeMemory.Observation.ReadingVerdicts.Settlement
import CascadeMemory.Agreement.Rejoining.MarginalHull

/-!
# What the box of a diagonal family leaves open

The box of the diagonal family over `I` is `I ×ˢ I` (`hull_diagonal`).  The pairs `(e, e)` with `e` in `[0, 1]` settle
that the two coordinates are within `0.1` of each other, and their box leaves it open (`diagonal_accepts_box_open`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts

open Set Agreement.Rejoining.MarginalHull

theorem hull_diagonal {α : Type*} (I : Set α) : hull ((fun e => (e, e)) '' I) = I ×ˢ I := by
  simp [hull, image_image]

theorem diagonal_accepts_box_open :
    let V : Set (ℝ × ℝ) := (fun e => (e, e)) '' Icc 0 1
    let C : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ 0.1}
    IsAccept V C ∧ ReadingVerdicts.IsOpen (hull V) C := by
  intro V C
  have hV : V.Nonempty := ⟨_, 0, by simp, rfl⟩
  have hC : V ⊆ C := by rintro _ ⟨e, -, rfl⟩; norm_num [C]
  refine ⟨⟨hV, hC⟩, hV.mono fun p hp => ⟨subset_hull V hp, hC hp⟩, (1, 0), ?_, by norm_num [C]⟩
  rw [hull_diagonal]
  simp

end Cascade.Observation.ReadingVerdicts
