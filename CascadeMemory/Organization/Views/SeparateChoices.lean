import CascadeMemory.Organization.Views.BooleanReadings

/-!
# Conditions on parts that can be met one part at a time

A condition `J` on complete conditions is a product of conditions on the parts exactly when it lets the parts be treated
one at a time: whatever is asked of each part, if a member of `J` meets it at each part, one member of `J` meets it at
all parts (`isBox_iff_choices_combine`).  That two parts with truth values have different values is not such a condition
(`Examples.differ_not_isBox`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.BooleanReadings

variable {P : Type} {V : P → Type}

theorem isBox_iff_choices_combine (J : Set (∀ p, V p)) :
    IsBox J ↔ ∀ A : ∀ p, V p → Prop, (∀ p, ∃ g ∈ J, A p (g p)) → ∃ g ∈ J, ∀ p, A p (g p) := by
  constructor
  · rintro ⟨B, rfl⟩ A h
    choose g hg hA using h
    exact ⟨fun p => g p p, fun p _ => hg p p trivial, hA⟩
  · refine fun h => ⟨fun p => (· p) '' J, Set.Subset.antisymm (fun g hg p _ => ⟨g, hg, rfl⟩) fun g hg => ?_⟩
    obtain ⟨g', hg', e⟩ := h (fun p v => v = g p) fun p => hg p trivial
    exact funext e ▸ hg'

theorem Examples.differ_not_isBox : ¬ IsBox {g : Bool → Bool | g false ≠ g true} := fun h => by
  obtain ⟨g, hg, e⟩ := (isBox_iff_choices_combine _).1 h (fun _ v => v = true) fun p =>
    ⟨fun q => q == p, by cases p <;> simp, by simp⟩
  exact hg ((e false).trans (e true).symm)

end Cascade.Organization.Views.BooleanReadings
