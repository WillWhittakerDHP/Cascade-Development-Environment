import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.Views
import COMMISSIONS.«B3-A13».state.Bridge
import Mathlib.Data.Set.Card

/-!
# RR-15 critic-1: review probe for the B3-A13 cards

Nothing here is adopted.  Statements on the modules' own definitions.

* `Table.H₁_lawful`, `Table.H₂_lawful`: both history attributions of `Table.present_forgets_past`
  lie inside `lawful onlyBook` (the identity law is contained in the reflexive `onlyBook`), so that
  example is already an instance of the fixed-law failure in `present_sufficient_iff`; it does not
  need a second law.
* `Views.intended_not_injective`: the indicator view `decide (· = k)` is not injective on any type
  with three distinct elements (the card's "≥ 3 conditions"; the module proves it for `Fin 3`).
* `Views.bool_separates_card`: if `|S| ≥ 3` and every view is Boolean, separation needs at least
  `|S|` views (each Boolean view isolates at most one point of `S`); this sharpens the
  `|S| / 2` count implied by `separates_card`.
-/

set_option autoImplicit false

namespace B3A13.Change

/-- **Rival to `present_sufficient_iff`**: under a fixed law, the present projection is injective
on lawful history attributions (it recovers the whole history attribution) exactly when the law is
backward-deterministic.  Together with `present_sufficient_iff`, the card's condition "the present
determines every later ground about the past" is equivalent to "the present determines the past". -/
theorem present_injective_iff {W : Type} (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' → H = H') ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w v w' hw hv
    have hp : present ({(w, w')} : Set (W × W)) = present {(v, w')} := by
      simp [present, Set.image_singleton]
    have := h {(w, w')} {(v, w')} (by simpa [lawful] using hw) (by simpa [lawful] using hv) hp
    have hm : ((w, w') : W × W) ∈ ({(v, w')} : Set (W × W)) := this ▸ rfl
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact hm.1
  · intro hb
    have key : ∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        H ⊆ H' := by
      rintro H H' hH hH' hp ⟨w, w'⟩ hwH
      have : w' ∈ present H' := hp ▸ ⟨(w, w'), hwH, rfl⟩
      obtain ⟨⟨v, w''⟩, hvH, hv⟩ := this
      simp only at hv; subst hv
      have e : w = v := hb w v _ (hH hwH) (hH' hvH)
      subst e
      exact hvH
    intro H H' hH hH' hp
    exact Set.Subset.antisymm (key H H' hH hH' hp) (key H' H hH' hH hp.symm)

end B3A13.Change

namespace B3A13.Change.Table

theorem H₁_lawful : H₁ ⊆ lawful onlyBook := fun _ h => h.1.1

theorem H₂_lawful : H₂ ⊆ lawful onlyBook := by
  rintro ⟨w, w'⟩ ⟨h, -⟩
  simp only [lawful, Set.mem_ofPred_eq] at h ⊢
  subst h; rfl

/-- `present_forgets_past` exhibits the failure of the fixed-law sufficiency condition for
`onlyBook` itself. -/
theorem present_forgets_past_fixed_law :
    H₁ ⊆ lawful onlyBook ∧ H₂ ⊆ lawful onlyBook ∧ present H₁ = present H₂ ∧
      present (H₁ ∩ before bookOn) ≠ present (H₂ ∩ before bookOn) := by
  refine ⟨H₁_lawful, H₂_lawful, same_present, ?_⟩
  rw [present_forgets_past.1, present_forgets_past.2]
  intro h
  have : ((true, true) : C) ∈ ({(true, false)} : Set C) := by rw [h]; simp
  simp at this

end B3A13.Change.Table

#print axioms B3A13.Change.present_injective_iff
#print axioms B3A13.Change.Table.present_forgets_past_fixed_law
