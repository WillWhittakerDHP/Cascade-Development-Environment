import CascadeMemory.FutureTests.Calculus.Basic
import CascadeMemory.LawTransport.Descent.Basic

/-!
# Hulls of tests, of closed sets and of views

The hull of `D` over the tests `S` is the intersection of the sets that contain `D` and whose complement is a test
(`hull_eq_sInter`).  For nonempty `D` it consists of the points `x` that every test matches: some member of `D` passes
the test if `x` does (`mem_hull_iff_of_nonempty`).

A hull of views matches in both directions: for every view some member of `D` looks like `x`.  One test already has a
hull that no family of views has, even on nonempty sets (`hull_not_views`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

open Set

variable {X : Type*}

theorem hull_eq_sInter (S : Set (Set X)) (D : Set X) : hull S D = ⋂₀ {E | Eᶜ ∈ S ∧ D ⊆ E} := by
  ext x
  refine ⟨fun h E ⟨hE, hD⟩ => by_contra fun hx => ?_, fun h T hT hx => by_contra fun hn => ?_⟩
  · obtain ⟨d, hd, hdE⟩ := h _ hE hx
    exact hdE (hD hd)
  · exact h Tᶜ ⟨by rwa [compl_compl], fun d hd hdT => hn ⟨d, hd, hdT⟩⟩ hx

theorem mem_hull_iff_of_nonempty (S : Set (Set X)) {D : Set X} (hD : D.Nonempty) {x : X} :
    x ∈ hull S D ↔ ∀ T ∈ S, ∃ d ∈ D, x ∈ T → d ∈ T := by
  refine forall₂_congr fun T _ => ⟨fun h => ?_, fun ⟨d, hd, h⟩ hx => ⟨d, hd, h hx⟩⟩
  by_cases hx : x ∈ T
  · exact (h hx).imp fun _ => And.imp_right fun h _ => h
  · exact hD.imp fun d hd => ⟨hd, fun h => (hx h).elim⟩

theorem hull_not_views : ¬ ∃ (ι : Type) (Z : ι → Type) (π : ∀ i, Bool → Z i), ∀ D, D.Nonempty →
    hull {{true}} D = LawTransport.hull π D := by
  rintro ⟨ι, Z, π, h⟩
  have a : false ∈ LawTransport.hull π {true} := h _ (singleton_nonempty true) ▸ fun T hT hx => by cases hT; cases hx
  have b : true ∈ LawTransport.hull π {false} := mem_iInter.2 fun i => by
    obtain ⟨_, rfl, e⟩ := mem_iInter.1 a i; exact ⟨false, rfl, e.symm⟩
  rw [← h _ (singleton_nonempty false)] at b
  obtain ⟨_, rfl, e⟩ := b {true} rfl rfl; cases e

end Cascade.FutureTests.Calculus
