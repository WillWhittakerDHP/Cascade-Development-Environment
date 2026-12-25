import Cascade.Language.Preservation
import Cascade.Language.Routes
import Form.Generated

/-!
# Isomorphic completions of a presentation whose containment does not end

Isomorphic completions of a well-declared presentation are identified by renaming and isolated leaves
(`generated_of_iso`).  When two open referents each contain the other, a leaf of one is a leaf of both, and completions
that differ in which of them owns it can be isomorphic and not so identified (`iso_not_generated`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres Language Language.Completions

theorem iso_not_generated :
    let P : Pres := ⟨[1, 2], [(1, 2), (2, 1)], [1, 2], [], [], [], [], []⟩
    let G (o : ℕ) : Comp := ⟨[7], fun a => if a = 7 then some o else none, [(7, 7)]⟩
    P.struct = true ∧ P.term = false ∧ P.Completes (G 1) ∧ P.Completes (G 2) ∧
      Nonempty (Iso (compInterp P (G 1)) (compInterp P (G 2))) ∧ ¬ P.Generated (G 1) (G 2) := by
  intro P G
  refine ⟨by decide, by decide, (P.completesB_iff _).1 (by decide), (P.completesB_iff _).1 (by decide),
    ⟨⟨.refl ℕ, fun _ _ => .rfl, fun _ => rfl, fun r es => ?_⟩⟩, fun h => ?_⟩
  · have hu : ∀ x, x ∈ P.ups 1 ↔ x ∈ P.ups 2 := fun x => by
      simp only [show P.ups 1 = [1, 2, 1] by decide, show P.ups 2 = [2, 1, 2] by decide, List.mem_cons]
      tauto
    have hd : ∀ x a, P.den (G 2) x a ↔ P.den (G 1) x a := fun x a => by
      by_cases ha : a = 7 <;> simp [Form.Pres.den, G, ha, hu]
    have : compHolds P (G 2) = compHolds P (G 1) := by
      funext r es
      rcases r <;> rcases es with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [compHolds, hd, G]
    simp [compInterp, this]
  · exact absurd (connCount_of_generated h fun o _ => o == some 1) (by decide)

end Cascade.Form.Pres
