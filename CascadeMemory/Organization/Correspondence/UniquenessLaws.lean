import CascadeMemory.Organization.Correspondence.AdjoinedWholeQuestions

/-!
# No positive existential sentence states when wholes are identified

Neither law that identifies wholes by their participants, the pair law (two participants suffice) nor extensionality
(all are needed), is expressed by a positive existential sentence about incidence.  One whole with two participants
satisfies both, adjoining a second whole with the same participants breaks both, and no such sentence sees the addition.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.AdjoinedWholeQuestions

open Cascade.Language Wholes
open _root_.Organization.Language _root_.Organization.Incidence

theorem uniqueness_not_posEx (φ : Formula incSig) (hφ : φ.PosEx) :
    (¬ ∀ (M W : Type) (I : M → W → Prop), sat (incInterp I) Assign.empty φ ↔ PairLaw I) ∧
      ¬ ∀ (M W : Type) (I : M → W → Prop), sat (incInterp I) Assign.empty φ ↔ Extensional I := by
  let I : Bool → Unit → Prop := fun _ _ => True
  have e := posEx_sat_iff_of_homEquiv (adjoin_homEquiv (I := I) (a := true) (w := ()) trivial Set.univ) hφ
  constructor <;> intro h <;> rw [h, h] at e
  · exact nomatch e.1 (fun _ _ _ _ _ _ _ _ _ => rfl) true false none (some ()) (by decide)
      trivial trivial trivial trivial
  · exact nomatch (show Extensional _ from e.1 fun _ _ _ => rfl) (a₁ := none) (a₂ := some ()) rfl

end Cascade.Organization.Correspondence.AdjoinedWholeQuestions
