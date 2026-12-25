import Cascade.Assembly

/-!
# Assembly order on every restriction of the parts

Keep one coarse compatibility `k`.  Assembling before or after redescribing the parts by `f` and `g` gives the same
family for all subfamilies of `Γ₁` and `Γ₂` exactly when, on `Γ₁` and `Γ₂`, the fine compatibility is `k` read through
`f` and `g` (`order_exact_forall_iff`).  Recomputing the coarse compatibility for each pair of subfamilies, as the image
of the compatible pairs in them, is a different problem: the orders then always agree (`order_exact_recomputed`), also
where no `k` factors the fine compatibility (`Cascade.State.Operations.mirror_case_not_factor`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Order

variable {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'} {K : X → Y → Prop}

theorem order_exact_forall_iff {Γ₁ : Set X} {Γ₂ : Set Y} {k : X' → Y' → Prop} :
    (∀ U ⊆ Γ₁, ∀ V ⊆ Γ₂, assembleThen f g U V K = thenAssemble f g U V k) ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, K x y ↔ k (f x) (g y) := by
  constructor
  · intro h x hx y hy
    simpa [assembleThen, thenAssemble, join] using
      Set.ext_iff.1 (h {x} (Set.singleton_subset_iff.2 hx) {y} (Set.singleton_subset_iff.2 hy)) (f x, g y)
  · intro h U hU V hV
    ext ⟨x', y'⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hK⟩, e⟩
      cases e
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, (h x (hU hx) y (hV hy)).1 hK⟩
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hk⟩
      exact ⟨(x, y), ⟨hx, hy, (h x (hU hx) y (hV hy)).2 hk⟩, rfl⟩

theorem order_exact_recomputed (U : Set X) (V : Set Y) :
    assembleThen f g U V K = thenAssemble f g U V fun x' y' => (x', y') ∈ assembleThen f g U V K := by
  ext ⟨x', y'⟩
  refine ⟨fun h => ?_, fun h => h.2.2⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy, -⟩, e⟩ := id h
  cases e
  exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, h⟩

end Cascade.Assembly.Order
