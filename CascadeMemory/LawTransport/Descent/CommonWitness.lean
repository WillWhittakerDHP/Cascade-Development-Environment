import CascadeMemory.LawTransport.Descent.Basic

/-!
# The common witness behind the projection formula

`F '' S ∩ T ⊆ F '' (S ∩ K)` holds iff every point of `S` sent into `T` shares its value with a point of `S ∩ K`
(`image_inter_subset_iff`); the converse inclusion only asks that `F` send `S ∩ K` into `T`.  Mathlib's projection
formula `Set.image_inter_preimage` is the case `K = F ⁻¹' T`, where each point is its own witness.  With
`T = lawImage Γ f L` and `K = L` it is `restrict_common_witness_iff` for `S = E` and
`LocalConjunction.lawImage_inter_iff` for `S = Γ ∩ M`.  With `K = {m | e m}` and `S` a family inside `D`, taking for
`T` the lower bound of `Cascade.Sufficiency.survivors_between` gives its lower half (every point is its own witness),
and taking the upper bound gives the condition for that bound to be attained.  For `F = Prod.map f g` on a product it
is `Cascade.Assembly.order_exact_iff`.

Required for every `S` in a background, the inclusion says that `K` contains the background's part of `F ⁻¹' T`
(`forall_image_inter_subset_iff`); for `K = L` and `T = lawImage Γ f L` this is descent of `L`
(`descends_iff_preimage`).

The image of a law does not tell whether the law descends (`exists_lawImage_eq_not_descends`), nor does it show
everything the law excludes (`invisible_law_detected`).
-/

set_option autoImplicit false

namespace Cascade.LawTransport

open Set

variable {A B : Type*} {F : A → B}

theorem image_inter_subset_iff {S K : Set A} {T : Set B} :
    F '' S ∩ T ⊆ F '' (S ∩ K) ↔ ∀ x ∈ S, F x ∈ T → ∃ z ∈ S ∩ K, F z = F x :=
  ⟨fun h _ hx hT => h ⟨mem_image_of_mem F hx, hT⟩, fun h => by rintro _ ⟨⟨x, hx, rfl⟩, hT⟩; exact h x hx hT⟩

theorem forall_image_inter_subset_iff {Γ K : Set A} {T : Set B} :
    (∀ S ⊆ Γ, F '' S ∩ T ⊆ F '' (S ∩ K)) ↔ Γ ∩ F ⁻¹' T ⊆ K := by
  simp only [image_inter_subset_iff]
  refine ⟨fun h x ⟨hx, hT⟩ => ?_, fun h S hS x hx hT => ⟨x, ⟨hx, h ⟨hS hx, hT⟩⟩, rfl⟩⟩
  obtain ⟨z, ⟨rfl, hz⟩, -⟩ := h {x} (singleton_subset_iff.2 hx) x rfl hT
  exact hz

theorem exists_lawImage_eq_not_descends {X Y : Type*} {Γ : Set X} {f : X → Y} {x x' : X} (hx : x ∈ Γ) (hx' : x' ∈ Γ)
    (hne : x ≠ x') (hf : f x = f x') :
    ∃ L L', lawImage Γ f L = lawImage Γ f L' ∧ Descends Γ f L ∧ ¬ Descends Γ f L' := by
  refine ⟨f ⁻¹' {f x}, {x}, ?_, ⟨{f x}, fun _ _ => Iff.rfl⟩, fun ⟨S, h⟩ => ?_⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩; exact ⟨x, ⟨hx, rfl⟩, hz.symm⟩
    · rintro ⟨_, ⟨-, rfl⟩, rfl⟩; exact ⟨_, ⟨hx, rfl⟩, rfl⟩
  · exact hne ((h x' hx').2 (hf ▸ (h x hx).1 rfl)).symm

theorem invisible_law_detected : let f : Bool → Unit := fun _ => ()
    lawImage univ f {true} = f '' univ ∧ (univ ∩ {true} : Set Bool).ncard ≠ (univ : Set Bool).ncard ∧
      f '' ({false} ∩ {true}) ≠ f '' {false} := by
  simp [lawImage]

end Cascade.LawTransport
