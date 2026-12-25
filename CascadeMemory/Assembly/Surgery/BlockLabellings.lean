import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Difunctional replacements as labellings by representatives

For arbitrary end relations a middle has a difunctional replacement iff the left points can be sent to representatives
of blocks, and the right points to a representative or to none, so that every pair in one block lies in the
saturation and every pair of ends that the middle relates is still related (`replaceable_iff_labelling`).  The labels
are left middle points, so on finite carriers the existence of a replacement is decidable.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.BlockLabellings

open Cascade.Assembly DifunctionalReplacement

variable {A X Y B : Type}

theorem difunctional_labelled (l : X → X) (r : Y → Option X) : Difunctional fun x y => r y = some (l x) :=
  fun _ _ _ _ h₁ h₂ h₃ => h₃.trans (h₂.symm.trans h₁)

theorem replaceable_iff_labelling (R : A → X → Prop) (K : X → Y → Prop) (S : Y → B → Prop) :
    Replaceable R K S ↔ ∃ (l : X → X) (r : Y → Option X), (∀ x, l (l x) = l x) ∧
        (∀ x y, r y = some (l x) → saturation R K S x y) ∧
        ∀ a b, Seen R K S a b → Seen R (fun x y => r y = some (l x)) S a b := by
  constructor
  · rintro ⟨D, hD, h⟩
    obtain ⟨_, ι, κ, hD⟩ := (eqRep_iff_difunctional D).2 hD
    obtain ⟨l, r, hl, e⟩ := exists_representatives ι κ
    obtain rfl : D = fun x y => r y = some (l x) := funext₂ fun x y => propext ((hD x y).trans (e x y))
    exact ⟨l, r, hl, seen_le_iff.1 fun a b => (h a b).1, fun a b => (h a b).2⟩
  · rintro ⟨l, r, -, h, h'⟩
    exact ⟨_, difunctional_labelled l r, fun a b => ⟨seen_le_iff.2 h a b, h' a b⟩⟩

section Finite

variable [Fintype A] [Fintype X] [Fintype Y] [Fintype B] [DecidableEq X] (R : A → X → Prop) (K : X → Y → Prop)
  (S : Y → B → Prop) [∀ a x, Decidable (R a x)] [∀ x y, Decidable (K x y)] [∀ y b, Decidable (S y b)]

instance decidableSeen (a : A) (b : B) : Decidable (Seen R K S a b) :=
  inferInstanceAs (Decidable (∃ x y, R a x ∧ K x y ∧ S y b))

instance decidableSaturation (x : X) (y : Y) : Decidable (saturation R K S x y) :=
  inferInstanceAs (Decidable (∀ a b, R a x → S y b → Seen R K S a b))

instance decidableReplaceable [DecidableEq Y] : Decidable (Replaceable R K S) :=
  decidable_of_iff' _ (replaceable_iff_labelling R K S)

end Finite

end Cascade.Assembly.Surgery.BlockLabellings
