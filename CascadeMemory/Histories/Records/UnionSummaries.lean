import CascadeMemory.Histories.Records.Retention

/-!
# When one union determines another

Each `x` contributes a set `S x` to what is kept and a set `Q x` to what is asked.  Over the subfamilies of `D`, what is
kept determines what is asked exactly when no contribution `y ∈ Q x` can be hidden: `S x` is not covered by the `S x'`
of members that do not contribute `y` (`iUnion_determines_iff`).  `full_reading_congr_iff` is the case of the reading
after a ground is admitted, for attributions that contain every lawful continuation of the pasts they allow.
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set

variable {X V Y Z : Type*}

theorem iUnion_determines_iff (S : X → Set V) (Q : X → Set Y) (D : Set X) :
    (∃ Φ : Set V → Set Y, ∀ G ⊆ D, ⋃ x ∈ G, Q x = Φ (⋃ x ∈ G, S x)) ↔
      ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := by
  rw [exists_factor_iff (· ⊆ D) (fun G => ⋃ x ∈ G, Q x) fun G => ⋃ x ∈ G, S x]
  constructor
  · intro h x hx y hy hS
    have := h (insert x {x' ∈ D | y ∉ Q x'}) _ (insert_subset hx (sep_subset _ _)) (sep_subset _ _)
      (by rw [biUnion_insert, union_eq_right.2 hS])
    have hy' : y ∈ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, Q x' := this ▸ mem_biUnion (mem_insert x _) hy
    simp only [mem_iUnion] at hy'
    obtain ⟨x', hx', hy'⟩ := hy'
    exact hx'.2 hy'
  · intro h
    have key : ∀ G G' : Set X, G ⊆ D → G' ⊆ D → ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x ⊆ ⋃ x ∈ G', Q x := by
      intro G G' hG hG' e
      refine iUnion₂_subset fun x hx y hy => ?_
      by_contra hn
      simp only [mem_iUnion, not_exists] at hn
      exact h x (hG hx) y hy (((subset_biUnion_of_mem (u := S) hx).trans e.subset).trans
        (biUnion_subset_biUnion_left fun x' hx' => ⟨hG' hx', hn x' hx'⟩))
    exact fun G G' hG hG' e => (key G G' hG hG' e).antisymm (key G' G hG' hG e.symm)

theorem full_reading_congr_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    let N : X → Set Y := fun x => v '' {z | τ x z}
    let full : Set X → Set (X × Z) := fun A => {p | p.1 ∈ A ∧ τ p.1 p.2}
    (∀ A A', A ⊆ A₀ → A' ⊆ A₀ → R v (full A) = R v (full A') → R v (adm ψ (full A)) = R v (adm ψ (full A'))) ↔
      ∀ x ∈ A₀, x ∈ ψ → ∀ y ∈ N x, ¬ N x ⊆ ⋃ x' ∈ {x' ∈ A₀ | x' ∈ ψ → y ∉ N x'}, N x' := by
  intro N full
  have h₁ : ∀ A, R v (full A) = ⋃ x ∈ A, N x := fun A => by ext; simp [R, full, N, and_assoc]
  have h₂ : ∀ A, R v (adm ψ (full A)) = ⋃ x ∈ A, {y ∈ N x | x ∈ ψ} := fun A => by
    ext; simp [R, adm, full, N]; grind
  simp only [h₁, h₂]
  rw [← exists_factor_iff (· ⊆ A₀) (fun A => ⋃ x ∈ A, {y ∈ N x | x ∈ ψ}) fun A => ⋃ x ∈ A, N x,
    iUnion_determines_iff]
  simp only [mem_sep_iff, and_imp, not_and']
  exact forall₂_congr fun _ _ => ⟨fun h a b c => h b c a, fun h b c a => h a b c⟩

end Cascade.Histories.Records
