import Form.Pres
import Mathlib.Data.Fintype.Card

/-!
# A value read from the referents containing a leaf needs a holder for each value

Which referents contain a leaf depends only on its owner.  So if a value in `A` is read off the referents containing
the leaf, and the leaves of `r` can take every value, then at least as many holders lie in `r` as `A` has elements
(`card_le_holders`): `2 ^ k` for `k` yes/no attributes.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.AttributeCells
open _root_.Form _root_.Form.Pres

theorem card_le_holders {A : Type*} [Fintype A] {P : Pres} {r : ℕ} (read : Set ℕ → A)
    (h : ∀ v, ∃ G a, P.Completes G ∧ a ∈ G.leaves ∧ P.den G r a ∧ read {x | P.den G x a} = v) :
    Fintype.card A ≤ (P.holders.filter (r ∈ P.ups ·)).length := by
  classical
  have : (Finset.univ : Finset A) ⊆
      ((P.holders.filter (r ∈ P.ups ·)).map fun o => read {x | x ∈ P.ups o}).toFinset := fun v _ => by
    obtain ⟨G, a, hG, ha, ⟨o, ho, hr⟩, rfl⟩ := h v
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨o, ⟨P.mem_holders.2 (hG.own a ha o ho).1, hr⟩, by simp [den, ho]⟩
  simpa using (Finset.card_le_card this).trans (List.toFinset_card_le _)

end Cascade.Form.LeafClaim.AttributeCells
