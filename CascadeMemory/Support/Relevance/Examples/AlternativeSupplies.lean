import CascadeMemory.Support.Relevance.Examples.AlternativeSlots

/-!
# Alternative slots: what is supplied does not change the completion-relative verdict

For the constraint `T1 ∨ T2` with both slots contracted true, the completion-relative verdict is the same whatever is
supplied (`crAdequate_supply`).  With `T2` alone supplied false, the supplied verdict is that verdict and the supplied
reading is not relative (`second_departure_conservative`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance.Examples.AlternativeSlots
open _root_.Form Form.Joint Form.Joint.JInput Form.JointSlotsDemo Form.JointPotentialDemo

theorem crAdequate_supply (m1 m2 : SF Arg) :
    (Jor m1 m2).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩) := by
  have e : (Jor m1 m2).crSpace qAttr = (Jor .tt .tt).crSpace qAttr :=
    (Jor .tt .tt).crSpace_meanings [⟨"T1", m1⟩, ⟨"T2", m2⟩] qAttr
  have h := ((Jor .tt .tt).slotAdequacy_sound routes.2.1).2.2.1
  unfold CRAdequate at h ⊢
  rwa [e]

theorem second_departure_conservative :
    (Jor .tt .ff).jVerdict qAttr = .underdetermined ⟨true, true, false⟩ ∧
    (Jor .tt .ff).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩) ∧
    ¬ (Jor .tt .ff).SuppliedRelative qAttr :=
  ⟨((Jor .tt .ff).jointAsk_eq (by decide)).symm, crAdequate_supply _ _,
    ((Jor .tt .ff).slotAdequacy_unfaithful routes.2.2.2.1).1⟩

end Cascade.Support.Relevance.Examples.AlternativeSlots
