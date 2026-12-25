import Cascade.Correspondence.Partition
import Mathlib.Data.Set.Card

/-!
# Counting distinct bearers within one interpretation

The co-reference classes of the denoting descriptions are as many as the bearers referred to.  A bearer no description
refers to is not counted, whether or not it exists
(`Cascade.DescriptionCount.Examples.candidates_are_not_present_bearers`).  Both sides are `0` when infinitely many
bearers are referred to.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.BearerCount

open Correspondence.Partition

theorem card_coref_classes (W : World) :
    Nat.card (Quotient (corefSetoid W)) = {b | ∃ d, W.ref d = some b}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Option.some_injective ℕ), ← Nat.card_coe_set_eq,
    show Nat.card (Quotient (corefSetoid W)) = _ from Nat.card_congr (Setoid.quotientKerEquivRange _)]
  congr 2
  ext o
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hd
    exact ⟨b, ⟨d, hb⟩, hb.symm⟩
  · rintro ⟨b, ⟨d, hd⟩, rfl⟩
    exact ⟨⟨d, by simp [hd]⟩, hd⟩

end Cascade.Reference.Identity.BearerCount
