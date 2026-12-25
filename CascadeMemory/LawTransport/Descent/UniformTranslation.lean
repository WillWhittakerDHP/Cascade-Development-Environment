import CascadeMemory.LawTransport.Descent.Basic

/-!
# Translation by one predicate applied at every view

If the views have values in one type, a uniform law asks the same predicate of each.  A law has a translation of this
form exactly when it descends and the lawful coarse family is cut out of the coarse family by the values that any view
takes on it.  With `f` the identity and `L ⊆ Γ` this says which subsets of `Γ` a uniform law cuts out.  When the views
are the bearers' signatures and every classification is admitted, the uniform laws are the separable ones invariant
under permutations of the bearers, and neither condition alone is enough
(`Organization.SeparableLaws.pointwise_iff_separable_permInvariant`, `coupling_nonuniformity_independent`).
-/

set_option autoImplicit false

namespace Cascade.LawTransport

open Set

theorem uniformDescends_iff {X Y Z ι : Type*} (π : ι → Y → Z) (Γ : Set X) (f : X → Y) (L : Set X) :
    (∃ A : Set Z, ∀ x ∈ Γ, x ∈ L ↔ ∀ u, π u (f x) ∈ A) ↔
      Descends Γ f L ∧ f '' Γ ∩ ⋂ u, π u ⁻¹' ⋃ v, π v '' lawImage Γ f L = lawImage Γ f L := by
  constructor
  · rintro ⟨A, h⟩
    refine ⟨⟨{y | ∀ u, π u y ∈ A}, h⟩, Subset.antisymm ?_ fun y hy =>
      ⟨image_mono inter_subset_left hy, mem_iInter.2 fun u => mem_iUnion.2 ⟨u, y, hy, rfl⟩⟩⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, (h x hx).2 fun u => ?_⟩, rfl⟩
    obtain ⟨v, _, ⟨x', ⟨hx', hL⟩, rfl⟩, e⟩ := mem_iUnion.1 (mem_iInter.1 hy u)
    exact e ▸ (h x' hx').1 hL v
  · rintro ⟨hd, he⟩
    refine ⟨⋃ v, π v '' lawImage Γ f L, fun x hx => ?_⟩
    rw [descends_lawImage hd x hx]
    nth_rw 1 [← he]
    simp [mem_image_of_mem f hx]

end Cascade.LawTransport
