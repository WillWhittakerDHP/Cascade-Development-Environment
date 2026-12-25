import CascadeMemory.DutyAssignment.Services.Control

/-!
# A sound, clearing rule need not be dischargeable

On one coordinate, the rule "it is false" is sound and clearing for the service "it is false", whoever sets the
coordinate; its bearer can discharge it exactly when the bearer sets the coordinate
(`sound_clearing_dischargeable_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

theorem sound_clearing_dischargeable_iff :
    let G : Set (Unit → Bool) := {x | x () = false}
    let D : Unit → Set (Unit → Bool) := fun _ => G
    Sound Set.univ G D ∧ Clears G D ∧ ∀ c, Dischargeable c Set.univ D ↔ () ∈ c () := by
  refine ⟨fun x hx => Set.mem_iInter.1 hx.2 (), fun x hx => Set.mem_iInter.2 fun _ => hx, fun c => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hc
    obtain ⟨y, ⟨-, hy⟩, hyx⟩ := h () (fun _ => true) trivial
    exact Bool.false_ne_true (hy.symm.trans (hyx () hc))
  · exact fun hc _ x _ => ⟨fun _ => false, ⟨trivial, rfl⟩, fun _ hi => (hi hc).elim⟩

end Cascade.DutyAssignment.Services.Division
