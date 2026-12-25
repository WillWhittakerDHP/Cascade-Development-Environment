import CascadeMemory.Organization.Containment.Union

/-!
# The smallest mixed inclusions

A union inclusion is mixed when it holds in some faithful realization and not in all. With a nonempty right
side this takes three distinct names (`three_names_of_mixed`).  When `g` lies below neither `a` nor `b` and below every
common upper bound of them, `{g} ⊆ {a, b}` is mixed (`mixed_of_le_upperBounds`), as for any three distinct names where
no two names are comparable, or with only `a, b < g`.  With an empty right side, `{g} ⊆ ∅` is mixed exactly when `g` is
least (`mixed_empty_iff`), so there one name is enough.
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G]

theorem three_names_of_mixed {L R : Set G} (hR : R.Nonempty)
    (hp : ∃ (U : Type u) (F : G → Set U), Faithful F ∧ unionF F L ⊆ unionF F R)
    (hn : ¬ ∀ (U : Type u) (F : G → Set U), Faithful F → unionF F L ⊆ unionF F R) :
    ∃ g ∈ L, ∃ r ∈ R, ∃ s ∈ R, ¬ g ≤ r ∧ ¬ g ≤ s ∧ ¬ s ≤ r := by
  rw [possible_iff] at hp
  rw [forced_iff] at hn
  push Not at hn
  obtain ⟨g, hg, hgR⟩ := hn
  obtain ⟨r, hr⟩ := hR
  by_contra! h
  exact hgR r hr (hp (fun s hs => h g hg r hr s hs (hgR r hr) (hgR s hs)) hg)

theorem mixed_of_le_upperBounds {g a b : G} (ha : ¬ g ≤ a) (hb : ¬ g ≤ b) (hg : ∀ v, a ≤ v → b ≤ v → g ≤ v) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ unionF F {g} ⊆ unionF F {a, b}) ∧
      ¬ ∀ (U : Type u) (F : G → Set U), Faithful F → unionF F {g} ⊆ unionF F {a, b} := by
  rw [possible_iff, forced_iff]
  refine ⟨fun v hv => ?_, fun h => ?_⟩
  · rintro _ rfl
    exact hg v (hv (by simp)) (hv (by simp))
  · obtain ⟨t, rfl | rfl, ht⟩ := h g rfl
    exacts [ha ht, hb ht]

theorem mixed_empty_iff {g : G} :
    ((∃ (U : Type u) (F : G → Set U), Faithful F ∧ unionF F {g} ⊆ unionF F ∅) ∧
      ¬ ∀ (U : Type u) (F : G → Set U), Faithful F → unionF F {g} ⊆ unionF F ∅) ↔ IsBot g := by
  rw [possible_iff, forced_iff]
  simp [IsBot, Set.eq_univ_iff_forall]

end Cascade.Organization.Containment
