import CascadeMemory.Organization.Containment.WithdrawnMembership
import Cascade.Support

/-!
# Withdrawing the evidence for a membership

Deleting one membership of `m` keeps its others, and deleting `m` removes them all. Withdrawing the evidence for the
membership does neither: with one premise for each membership, it leaves the incidences with and without it, so whether
`m` belongs is open and not false.
-/

set_option autoImplicit false

namespace Cascade.Organization.Containment

theorem withdrawals_differ {M W : Type} {I : M → W → Prop} {m : M} {w v : W} (hw : I m w) (hv : I m v) (hvw : v ≠ w) :
    (¬ deleteIncidence I m w m w ∧ deleteIncidence I m w m v) ∧ ¬ deleteMember I m m v ∧
      Answer.Field.Underdetermined
        (Support.fam Set.univ (fun (e : M × W) (J : M → W → Prop) => J e.1 e.2) ({e | I e.1 e.2} \ {(m, w)}))
        (fun J => J m w) := by
  refine ⟨⟨fun h => h.2 ⟨rfl, rfl⟩, hv, fun h => hvw h.2⟩, fun h => h.2 rfl, I, ⟨trivial, fun e he => he.1⟩,
    deleteIncidence I m w, ⟨trivial, fun e he => ⟨he.1, fun h => he.2 (Prod.ext h.1 h.2)⟩⟩, fun h => ?_⟩
  exact ((iff_of_eq h).1 hw).2 ⟨rfl, rfl⟩

end Cascade.Organization.Containment
