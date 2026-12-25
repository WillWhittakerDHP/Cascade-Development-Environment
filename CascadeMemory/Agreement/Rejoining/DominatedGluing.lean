import CascadeMemory.Agreement.Rejoining.AnswerPreservation
import CascadeMemory.Withdrawal.Cuts.Composition

/-!
# Gluing up to domination does not preserve answers

`GlueCond` gives each matching pair of halves a whole with the same readings and no more violations.  The pair's own
violations may then be those of no whole, so the readings and violations together are not preserved by
reconstruction from the halves (`glueCond_not_preserves`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Examples.DominatedGluing
open Reconstruction (E R)
open Withdrawal.Cuts.Composition (GlueCond)

/-- The two halves of a pair. -/
def half : Bool → Bool × Bool → Bool := fun i p => bif i then p.2 else p.1

/-- A half marked `true` violates the requirement of its own side. -/
def viol (i b : Bool) : Set Bool := {c | c = i ∧ b = true}

/-- Every pair of halves except the one in which both violate. -/
def wholes : Set (Bool × Bool) := {p | (p.1 && p.2) = false}

theorem glueCond_not_preserves :
    let v := fun p : Bool × Bool => viol false p.1 ∪ viol true p.2
    GlueCond (fun _ => ()) (fun _ => ()) (viol false) (fun _ => ()) (fun _ => ()) (viol true)
        (fun w : wholes => w.1.1) (fun w => w.1.2) ∧
      R Set.univ half (E half wholes) = Set.univ ∧ ¬ v '' R Set.univ half (E half wholes) ⊆ v '' wholes := by
  have hR : R Set.univ half (E half wholes) = Set.univ := by
    simp only [Set.ext_iff, R, E, half, wholes, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    decide
  refine ⟨fun _ _ _ => ⟨⟨(false, false), rfl⟩, rfl, rfl, by simp [viol]⟩, hR, fun h => ?_⟩
  obtain ⟨⟨a, b⟩, hab, he⟩ := h ⟨(true, true), hR.symm ▸ Set.mem_univ _, rfl⟩
  have h0 : a = true := by simpa [viol] using Set.ext_iff.1 he false
  have h1 : b = true := by simpa [viol] using Set.ext_iff.1 he true
  simp [wholes, h0, h1] at hab

end Cascade.Agreement.Rejoining.Examples.DominatedGluing
