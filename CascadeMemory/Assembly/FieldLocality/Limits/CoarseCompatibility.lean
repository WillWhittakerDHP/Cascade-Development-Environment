import Cascade.Assembly

/-!
# Assembly order under a compatibility wider than the image

`FieldLocality.order_image_iff_me` makes one-sided assembly order a middle exchange when the coarse compatibility is
the image of the fine one.  When it only contains that image, the same middle exchange can hold and the orders differ
(`middleExchange_not_order`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.Limits
open Cascade.Assembly Cascade.Relational

theorem middleExchange_not_order : ∃ K K' : Unit → Unit → Prop, (∀ x y, K x y → K' (id x) (id y)) ∧
    MiddleExchange (fun x' m => m ∈ Set.univ ∧ id m = x') id (fun m y => K m y ∧ y ∈ Set.univ) ∧
      ¬ thenAssemble id id Set.univ Set.univ K' ⊆ assembleThen id id Set.univ Set.univ K := by
  refine ⟨fun _ _ => False, fun _ _ => True, fun _ _ => False.elim, ?_, fun h => ?_⟩
  · rintro _ _ ⟨_, _, _, _, h, _⟩
    exact h.elim
  · obtain ⟨_, ⟨_, _, h⟩, _⟩ := h (a := ((), ())) ⟨⟨(), trivial, rfl⟩, ⟨(), trivial, rfl⟩, trivial⟩
    exact h

end Cascade.Assembly.FieldLocality.Limits
