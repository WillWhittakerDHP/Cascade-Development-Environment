import Cascade.Assembly

/-!
# Assembly order for a reading of the assembled pair

`Cascade.Assembly.order_exact_iff` compares the two orders for a redescription of each part.  A reading `h` of the
assembled pair need not act on the parts.  Filtering the uncoupled pairs by a coarse condition on `h` gives no more than
assembling and then reading iff a back condition holds over the fibres of `h` (`joint_exact_iff`).  Recording the parts
separately, by `f` and `g`, leaves enough to form the readings of the assembled family, whatever the two
local families, iff the two records settle both whether the parts are compatible and, if they are, the reading
(`separately_readable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Order

variable {X Y X' Y' Z : Type} {K : X → Y → Prop} {h : X × Y → Z}

theorem joint_exact_iff {Γ₁ : Set X} {Γ₂ : Set Y} {K' : Z → Prop} :
    h '' {p | p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ ∧ K' (h p)} ⊆ h '' join Γ₁ Γ₂ K ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, K' (h (x, y)) → ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, h (x', y') = h (x, y) ∧ K x' y' := by
  constructor
  · intro H x hx y hy hK
    obtain ⟨⟨x', y'⟩, ⟨hx', hy', hk⟩, e⟩ := H ⟨(x, y), ⟨hx, hy, hK⟩, rfl⟩
    exact ⟨x', hx', y', hy', e, hk⟩
  · rintro H _ ⟨⟨x, y⟩, ⟨hx, hy, hK⟩, rfl⟩
    obtain ⟨x', hx', y', hy', e, hk⟩ := H x hx y hy hK
    exact ⟨(x', y'), ⟨hx', hy', hk⟩, e⟩

theorem separately_readable_iff (f : X → X') (g : Y → Y') :
    (∃ T : X' → Y' → Z → Prop, ∀ (Γ₁ : Set X) (Γ₂ : Set Y),
        {z | ∃ x' ∈ f '' Γ₁, ∃ y' ∈ g '' Γ₂, T x' y' z} = h '' join Γ₁ Γ₂ K) ↔
      ∀ x x₀ y y₀, f x = f x₀ → g y = g y₀ → K x y → K x₀ y₀ ∧ h (x₀, y₀) = h (x, y) := by
  constructor
  · rintro ⟨T, H⟩ x x₀ y y₀ hf hg hK
    have key (a b z) : T (f a) (g b) z ↔ K a b ∧ h (a, b) = z := by
      simpa [join, and_assoc] using Set.ext_iff.1 (H {a} {b}) z
    exact (key x₀ y₀ _).1 (hf ▸ hg ▸ (key x y _).2 ⟨hK, rfl⟩)
  · intro H
    refine ⟨fun x' y' z => ∃ x y, f x = x' ∧ g y = y' ∧ K x y ∧ h (x, y) = z, fun Γ₁ Γ₂ => ?_⟩
    ext z
    constructor
    · rintro ⟨_, ⟨x₀, hx, rfl⟩, _, ⟨y₀, hy, rfl⟩, x, y, hf, hg, hK, rfl⟩
      exact ⟨(x₀, y₀), ⟨hx, hy, (H x x₀ y y₀ hf hg hK).1⟩, (H x x₀ y y₀ hf hg hK).2⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hK⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, x, y, rfl, rfl, hK, rfl⟩

end Cascade.Assembly.Order
