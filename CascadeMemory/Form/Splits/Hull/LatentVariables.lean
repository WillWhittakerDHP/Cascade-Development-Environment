import CascadeMemory.Form.Splits.Hull.LocalHull
import Mathlib.Basic.Rel

/-!
# Laws from a restricted stock, and laws on latent variables

Laws from a stock `𝓐` carve `D` out of `Γ` iff the laws of `𝓐` that contain `D` do together (`exists_laws_iff`).

Now let the laws act on latent variables `c`, and let `(c, w) ∈ R` say that `c` permits the outcome `w`. A
set `K` of latent values then yields the outcomes `R.image K`. With no restriction on `K`, Mathlib's
`SetRel.image_core_gc` makes `R.core D` the greatest candidate: some `K` yields exactly `D` iff `R.core D`
does, and every such `K` lies in it (`GaloisConnection.exists_eq_l`, `GaloisConnection.le_u`). If `K` must
be a product of conditions on separate latent variables, a specification can be implementable with no
greatest implementing `K` (`no_greatest_product`), while the hull test on complete assignments fails
(`hull_test_fails`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull

theorem exists_laws_iff {α : Type*} (Γ D : Set α) (𝓐 : Set (Set α)) :
    (∃ S ⊆ 𝓐, Γ ∩ ⋂₀ S = D) ↔ Γ ∩ ⋂₀ {E ∈ 𝓐 | D ⊆ E} = D := by
  refine ⟨?_, fun h => ⟨_, Set.sep_subset _ _, h⟩⟩
  rintro ⟨S, hS, rfl⟩
  refine Set.Subset.antisymm (Set.inter_subset_inter_right _ (Set.sInter_subset_sInter fun E hE =>
    ⟨hS hE, Set.inter_subset_right.trans (Set.sInter_subset_of_mem hE)⟩)) fun x hx => ⟨hx.1, fun E hE => hE.2 hx⟩

namespace Examples.LatentParity

/-- The outcome is the parity of two latent bits. -/
def R : SetRel (Bool × Bool) Bool := {p | p.2 = xor p.1.1 p.1.2}

theorem no_greatest_product :
    R.image ({false} ×ˢ {false}) = {false} ∧ R.image ({true} ×ˢ {true}) = {false} ∧
      ∀ A B : Set Bool, R.image (A ×ˢ B) = {false} →
        ¬ ({false} ×ˢ {false} ⊆ A ×ˢ B ∧ {true} ×ˢ {true} ⊆ A ×ˢ B) := by
  refine ⟨by ext w; simp [R, SetRel.image], by ext w; simp [R, SetRel.image], fun A B h ⟨h₀, h₁⟩ => ?_⟩
  have : true ∈ R.image (A ×ˢ B) :=
    ⟨(false, true), ⟨(h₀ (Set.mk_mem_prod rfl rfl)).1, (h₁ (Set.mk_mem_prod rfl rfl)).2⟩, rfl⟩
  simp [h] at this

/-- The same relation on assignments: entry `0` is the outcome, `1` and `2` the latent bits. -/
def Γ : Set (Fin 3 → Bool) := {x | x 0 = xor (x 1) (x 2)}

theorem hull_test_fails : let D := {x | x 0 = false} ∩ Γ
    Γ ∩ H (fun j : Bool => if j then {1} else {2}) D ≠ D := by
  intro D h
  have : ![true, false, true] ∈ D := h ▸ ⟨rfl, fun j => by
    cases j
    · exact ⟨![false, true, true], ⟨rfl, rfl⟩, by simp [AgreeOn]⟩
    · exact ⟨![false, false, false], ⟨rfl, rfl⟩, by simp [AgreeOn]⟩⟩
  exact Bool.noConfusion this.1

end Examples.LatentParity

end Cascade.Form.Splits.LocalHull
