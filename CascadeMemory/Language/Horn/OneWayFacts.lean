import Mathlib.Logic.Relation

/-!
# A symmetric relation stored one way

With only the pairs of `S` stored, the law `R a b → F a` gives `F` to the first members of stored pairs.  If `R` is
also required to be symmetric, or the reversed pairs are stored, it gives `F` to both members
(`forced_iff_first`, `forced_iff_of_symmetric`).
-/

set_option autoImplicit false

namespace Cascade.Language.Horn

variable {V : Type*} {S : V → V → Prop} {x : V}

theorem forced_iff_first :
    (∀ (R : V → V → Prop) (F : V → Prop), (∀ a b, S a b → R a b) → (∀ a b, R a b → F a) → F x) ↔ ∃ y, S x y :=
  ⟨fun h => h S (fun a => ∃ b, S a b) (fun _ _ => id) fun _ b h => ⟨b, h⟩, fun ⟨y, h⟩ _ _ hS hR => hR x y (hS x y h)⟩

theorem forced_iff_of_symmetric :
    (∀ (R : V → V → Prop) (F : V → Prop), (∀ a b, S a b → R a b) → (∀ a b, R a b → R b a) → (∀ a b, R a b → F a) →
      F x) ↔ ∃ y, S x y ∨ S y x :=
  ⟨fun h => h (fun a b => S a b ∨ S b a) (fun a => ∃ b, S a b ∨ S b a) (fun _ _ => .inl) (fun _ _ => .symm)
    fun _ b h => ⟨b, h⟩, fun ⟨y, h⟩ _ _ hS hs hR => hR x y (h.elim (hS x y) fun h => hs y x (hS y x h))⟩

end Cascade.Language.Horn
