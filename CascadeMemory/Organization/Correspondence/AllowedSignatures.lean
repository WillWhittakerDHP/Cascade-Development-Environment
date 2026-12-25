import CascadeMemory.Organization.Correspondence.Composites

/-!
# Class readouts do not determine the cells

If every class readout of the organization of allowed signatures agrees with the classification, the allowed signatures
can still differ from the realized ones, and the two organizations in their cells: a bearer in no class realizes the
empty signature, and no readout asks that it be allowed.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Composites
open _root_.Organization.Perspectives Cascade.PriorArt.Harel

theorem class_agreement_not_signatures : ∃ (cls : Unit → Unit → Unit → Prop) (allow : Set (Unit → Set Unit)),
    (∀ p c d, SetMeans (AllowOrg allow) (allowModel cls allow) (.cls p c) (.atom d) ↔ cls p d c) ∧
      allow ≠ Set.range (sig cls) ∧ IsEmpty (ASig allow) ∧ Nonempty (RSig cls) := by
  refine ⟨fun _ _ _ => False, ∅, (class_agreement_iff _ _).2 fun _ ⟨_, _, h⟩ => h.elim, ?_,
    ⟨fun s => s.2⟩, ⟨⟨_, (), rfl⟩⟩⟩
  exact (Set.range_nonempty _).ne_empty.symm

end Cascade.Organization.Correspondence.Composites
