import Mathlib.Data.Set.Card

/-!
# How many values separate the values of a function

A message `r` determines `f` when `r s = r s'` only if `f s = f s'`.  With `N` values available there is one iff `f`
takes at most `N` values (`exists_separating_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

theorem exists_separating_iff {S C α : Type*} [Fintype α] (f : S → C) :
    (∃ r : S → α, ∀ s s', r s = r s' → f s = f s') ↔ (Set.range f).encard ≤ Fintype.card α := by
  classical
  constructor
  · rintro ⟨r, hr⟩
    have hg : Function.Injective fun c : Set.range f => r c.2.choose := fun c c' h => Subtype.ext (by
      rw [← c.2.choose_spec, ← c'.2.choose_spec]; exact hr _ _ h)
    calc (Set.range f).encard = (Set.range fun c : Set.range f => r c.2.choose).encard := hg.encard_range.symm
      _ ≤ (Set.univ : Set α).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = Fintype.card α := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  · intro h
    have := (Set.finite_of_encard_le_coe h).fintype
    obtain ⟨g⟩ : Nonempty (Set.range f ↪ α) := Function.Embedding.nonempty_of_card_le (by
      rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h)
    exact ⟨fun s => g ⟨f s, s, rfl⟩, fun s s' h => congrArg Subtype.val (g.injective h)⟩

end Cascade.Withdrawal
