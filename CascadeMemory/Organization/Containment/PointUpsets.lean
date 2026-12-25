import CascadeMemory.Organization.Containment.PairLaw

/-!
# Realizations read point by point

A point `x` of a set realization `F` gives the set of names `{g | x ∈ F g}`. Faithfulness asks that each of
these be an up-set and that together they separate the order (`faithful_iff_points`); a union inclusion is a
condition on each point alone (`unionF_subset_iff_points`). So families of points of one carrier that meet both
conditions are closed under nonempty unions (`admissible_sUnion`); with `U = Set G` and `F g = {S | g ∈ S}` the
points are arbitrary sets of names. The pair law is a condition on pairs of points (`pairLaw_iff_points`), and
such a union can break it (`sum_breaks_pairLaw`).
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G] {U : Type u}

theorem faithful_iff_points {F : G → Set U} :
    Faithful F ↔ (∀ x, IsUpperSet {g | x ∈ F g}) ∧ ∀ g h, ¬ g ≤ h → ∃ x, x ∈ F g ∧ x ∉ F h := by
  refine ⟨fun h => ⟨fun x g k hgk hx => (h g k).1 hgk hx, fun g k hgk =>
    Set.not_subset.1 fun hs => hgk ((h g k).2 hs)⟩, fun ⟨hu, hs⟩ g k => ⟨fun hgk x hx => hu x hgk hx, fun hsub => ?_⟩⟩
  by_contra hgk
  obtain ⟨x, hx, hn⟩ := hs g k hgk
  exact hn (hsub hx)

theorem unionF_subset_iff_points {F : G → Set U} {L R : Set G} :
    unionF F L ⊆ unionF F R ↔ ∀ x, (∃ g ∈ L, x ∈ F g) → ∃ r ∈ R, x ∈ F r := by
  simp only [Set.subset_def, mem_unionF]

omit [Preorder G] in
theorem pairLaw_iff_points {F : G → Set U} :
    PairLaw F ↔ ∀ a b, a ≠ b → ({g | a ∈ F g} ∩ {g | b ∈ F g}).Subsingleton :=
  ⟨fun h a b hab _ hg _ hk => h _ _ a b hab hg.1 hg.2 hk.1 hk.2,
    fun h _ _ a b hab hag hbg hak hbk => h a b hab ⟨hag, hbg⟩ ⟨hak, hbk⟩⟩

theorem admissible_sUnion {F : G → Set U} {Φ : Set (Set G × Set G)} {𝒱 : Set (Set U)} (hne : 𝒱.Nonempty)
    (h : ∀ V ∈ 𝒱, Faithful (fun g => ((↑) ⁻¹' F g : Set V)) ∧
      ∀ φ ∈ Φ, unionF (fun g => ((↑) ⁻¹' F g : Set V)) φ.1 ⊆ unionF (fun g => ((↑) ⁻¹' F g : Set V)) φ.2) :
    Faithful (fun g => ((↑) ⁻¹' F g : Set (⋃₀ 𝒱))) ∧
      ∀ φ ∈ Φ, unionF (fun g => ((↑) ⁻¹' F g : Set (⋃₀ 𝒱))) φ.1 ⊆
        unionF (fun g => ((↑) ⁻¹' F g : Set (⋃₀ 𝒱))) φ.2 := by
  simp only [faithful_iff_points, unionF_subset_iff_points] at h ⊢
  refine ⟨⟨fun ⟨x, V, hV, hx⟩ => (h V hV).1.1 ⟨x, hx⟩, fun g k hgk => ?_⟩,
    fun φ hφ ⟨x, V, hV, hx⟩ => (h V hV).2 φ hφ ⟨x, hx⟩⟩
  obtain ⟨V, hV⟩ := hne
  obtain ⟨⟨x, hx⟩, hg, hk⟩ := (h V hV).1.2 g k hgk
  exact ⟨⟨x, V, hV, hx⟩, hg, hk⟩

end Cascade.Organization.Containment
