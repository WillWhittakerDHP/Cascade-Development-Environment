import CascadeMemory.Organization.Correspondence.AssemblyOrder

/-!
# Which laws survive transport along a correspondence

A correspondence `C` transports a relation by replacing each end with the coarse elements it takes part in.
This file gives the exact conditions for exclusion, for the join on a shared variable, for functionality, and for a
composition law `R ; S ⊆ T` asked of every `T`.  One fixed `T` may still cover the ends of a composite
through two different middles, so exactness of the composite (`transR_comp_exact_iff`) is more than it needs
(`Cascade.Relational.Separations.closure_exact_without_ME`).

Along a map `f`, `C a x` is `f a = x`: transport is `Cascade.Relational.push f`, and sharing a coarse element
(`ShareW C`) is having equal images (`ClosureLaw.transR_graph_eq`, `ClosureLaw.shareW_graph`).  The join and
functionality criteria are then `JoinTranslation.push_join_eq_iff` and `JoinTranslation.edge_functional_image_iff`.

Transport commutes with converse without any condition (`transR_flip`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence

open Relational _root_.Organization.Correspondence _root_.Organization.Incidence

variable {A B X Y : Type} {C : A → B → Prop}

theorem transR_flip {R : A → A → Prop} : transR C (flip R) = flip (transR C R) :=
  funext₂ fun _ _ => propext ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h⟩, fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h⟩⟩

theorem transR_disjoint_iff {R S : A → A → Prop} :
    (¬ ∃ x y, transR C R x y ∧ transR C S x y) ↔
      ¬ ∃ a b a' b', R a b ∧ S a' b' ∧ ShareW C a a' ∧ ShareW C b b' :=
  not_congr ⟨fun ⟨x, y, ⟨a, b, ha, hb, h⟩, a', b', ha', hb', h'⟩ => ⟨a, b, a', b', h, h', ⟨x, ha, ha'⟩, y, hb, hb'⟩,
    fun ⟨a, b, a', b', h, h', ⟨x, ha, ha'⟩, y, hb, hb'⟩ => ⟨x, y, ⟨a, b, ha, hb, h⟩, a', b', ha', hb', h'⟩⟩

theorem comp_join_of_join {R : X → A → Prop} {S : Y → A → Prop} {x : X} {y : Y} {w : B}
    (h : ∃ t, C t w ∧ R x t ∧ S y t) : comp R C x w ∧ comp S C y w :=
  let ⟨t, hw, hR, hS⟩ := h; ⟨⟨t, hR, hw⟩, t, hS, hw⟩

theorem join_transport_iff {R : X → A → Prop} {S : Y → A → Prop} :
    (∀ x y w, comp R C x w ∧ comp S C y w → ∃ t, C t w ∧ R x t ∧ S y t) ↔
      ∀ x y t₁ t₂ w, R x t₁ → S y t₂ → C t₁ w → C t₂ w → ∃ t, C t w ∧ R x t ∧ S y t :=
  ⟨fun h x y t₁ t₂ w hR hS h₁ h₂ => h x y w ⟨⟨t₁, hR, h₁⟩, t₂, hS, h₂⟩,
    fun h x y w ⟨⟨t₁, hR, h₁⟩, t₂, hS, h₂⟩ => h x y t₁ t₂ w hR hS h₁ h₂⟩

theorem transport_functional_iff {D : X → Y → Prop} {E : A → X → Prop} :
    (∀ u v v', AssemblyOrder.tH C D E u v → AssemblyOrder.tH C D E u v' → v = v') ↔
      ∀ a a' x x' v v', E a x → E a' x' → ShareW C a a' → D x v → D x' v' → v = v' :=
  ⟨fun h a a' x x' v v' e e' ⟨u, ha, ha'⟩ d d' => h u v v' ⟨a, x, ha, d, e⟩ ⟨a', x', ha', d', e'⟩,
    fun h u v v' ⟨a, x, ha, d, e⟩ ⟨a', x', ha', d', e'⟩ => h a a' x x' v v' e e' ⟨u, ha, ha'⟩ d d'⟩

theorem transR_comp_law_iff {R S : A → A → Prop} :
    (∀ T : A → A → Prop, (∀ a c, comp R S a c → T a c) →
        ∀ x z, comp (transR C R) (transR C S) x z → transR C T x z) ↔
      ∀ x z, comp (transR C R) (transR C S) x z → transR C (fun a c => comp R S a c) x z :=
  ⟨fun h => h _ fun _ _ => id,
    fun h _ hT x z hc => let ⟨a, c, ha, hc, hr⟩ := h x z hc; ⟨a, c, ha, hc, hT a c hr⟩⟩

end Cascade.Organization.Correspondence
