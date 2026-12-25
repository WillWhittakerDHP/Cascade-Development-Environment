import Cascade.Assembly

/-!
# Difunctional compatibilities with pairs

An inside part `x` that admits the values related to it by `A` and may be reported as those related to it by `K` is
compatible with a pair when both relations hold.  This compatibility is difunctional iff any two inside parts that share
a value in both relations have the same values in both (`difunctional_prod_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery

theorem difunctional_prod_iff {X V Z : Type} (A : X → V → Prop) (K : X → Z → Prop) :
    (Difunctional fun x (p : V × Z) => A x p.1 ∧ K x p.2) ↔
      ∀ x x', (∃ a, A x a ∧ A x' a) → (∃ z, K x z ∧ K x' z) →
        (∀ a, A x a ↔ A x' a) ∧ ∀ z, K x z ↔ K x' z := by
  constructor
  · rintro h x x' ⟨a, ha, ha'⟩ ⟨z, hz, hz'⟩
    have k (b w) : A x b ∧ K x w ↔ A x' b ∧ K x' w :=
      ⟨h x' x (a, z) (b, w) ⟨ha', hz'⟩ ⟨ha, hz⟩, h x x' (a, z) (b, w) ⟨ha, hz⟩ ⟨ha', hz'⟩⟩
    exact ⟨fun b => by simpa [hz, hz'] using k b z, fun w => by simpa [ha, ha'] using k a w⟩
  · intro h x x' y y' h₁ h₂ h₃
    obtain ⟨e, e'⟩ := h x x' ⟨_, h₁.1, h₂.1⟩ ⟨_, h₁.2, h₂.2⟩
    exact ⟨(e _).2 h₃.1, (e' _).2 h₃.2⟩

end Cascade.Assembly.Surgery
