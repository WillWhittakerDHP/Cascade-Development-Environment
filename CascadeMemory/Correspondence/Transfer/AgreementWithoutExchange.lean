import CascadeMemory.Correspondence.Transfer.PresentationTransport

/-!
# Agreement of labels and middle exchange are independent

Two correspondences that respect the labels compose (`respects_comp`).  That their composite through equal middle labels
is their composite through a common middle case is another condition, `Relational.MiddleExchange`, and neither gives the
other.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.PresentationTransport

open Relational

theorem respects_not_middleExchange : ∃ (ρ : Unit → Bool → Prop) (σ : Bool → Unit → Prop) (q : Bool → Unit),
    (∀ p, Respects ρ Set.univ Set.univ p q) ∧ (∀ r, Respects σ Set.univ Set.univ q r) ∧ ¬ MiddleExchange ρ q σ := by
  refine ⟨fun _ n => n = false, fun n _ => n = true, fun _ => (), fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun h => ?_⟩
  obtain ⟨n, h₁, h₂⟩ := h () () ⟨(), ⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
  exact Bool.noConfusion (h₁.symm.trans h₂)

theorem middleExchange_not_respects : ∃ (ρ σ : Unit → Unit → Prop) (p q : Unit → Bool),
    MiddleExchange ρ q σ ∧ ¬ Respects ρ Set.univ Set.univ p q :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ => true, fun _ => false, fun _ _ _ => ⟨(), trivial, trivial⟩,
    fun h => Bool.noConfusion (h () trivial () trivial trivial)⟩

end Cascade.Correspondence.Transfer.PresentationTransport
