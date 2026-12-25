import CascadeMemory.LawTransport.Descent.Basic
import Cascade.Sufficiency

/-!
# The laws that descend along a description

Truth descent is fibrewise constancy on the background (`descends_iff_fibre`), that is, `Cascade.Sufficiency.Recognizes`
(`descends_iff_recognizes`).  The laws that descend along one description are closed under complements and arbitrary
intersections and unions.  A law that descends on a background need not descend on a larger one
(`descends_background_example`).  The local hull of a relation for the two coordinate views is the product of its
marginals (`hull_marginals`), which can be larger than the relation (`marginal_loss`).
-/

namespace Cascade.LawTransport

open Set

variable {X Y : Type*} {Γ : Set X} {f : X → Y}

theorem descends_iff_fibre (Γ : Set X) (f : X → Y) (L : Set X) :
    Descends Γ f L ↔ ∀ x ∈ Γ, ∀ x' ∈ Γ, f x = f x' → (x ∈ L ↔ x' ∈ L) := by
  constructor
  · rintro ⟨L', h⟩ x hx x' hx' e
    rw [h x hx, h x' hx', e]
  · intro h
    rw [descends_iff_preimage]
    rintro x ⟨hx, x', ⟨hx', hL⟩, e⟩
    exact (h x hx x' hx' e.symm).2 hL

theorem descends_iff_recognizes {X Y : Type} (Γ : Set X) (f : X → Y) (L : Set X) :
    Descends Γ f L ↔ Cascade.Sufficiency.Recognizes Γ f (· ∈ L) :=
  descends_iff_fibre Γ f L

theorem descends_compl {L : Set X} (h : Descends Γ f L) : Descends Γ f Lᶜ := by
  obtain ⟨L', h⟩ := h
  exact ⟨L'ᶜ, fun x hx => not_congr (h x hx)⟩

theorem descends_iInter {ι : Sort*} {L : ι → Set X} (h : ∀ i, Descends Γ f (L i)) :
    Descends Γ f (⋂ i, L i) := by
  rw [descends_iff_fibre]
  intro x hx x' hx' e
  simp only [mem_iInter]
  exact forall_congr' fun i => (descends_iff_fibre Γ f (L i)).1 (h i) x hx x' hx' e

theorem descends_iUnion {ι : Sort*} {L : ι → Set X} (h : ∀ i, Descends Γ f (L i)) :
    Descends Γ f (⋃ i, L i) := by
  rw [descends_iff_fibre]
  intro x hx x' hx' e
  simp only [mem_iUnion]
  exact exists_congr fun i => (descends_iff_fibre Γ f (L i)).1 (h i) x hx x' hx' e

/-! Descent is monotone in the description (a law descending along `f` descends along any finer
description `g` with `f = h ∘ g`) and passes to every smaller background: `Descends.of_factor` and
`Descends.mono` in `LawTransport/Descent/PipesOutlets.lean`. -/

theorem descends_background_example :
    Descends ({false} : Set Bool) (fun _ => ()) {true} ∧
      ¬ Descends (univ : Set Bool) (fun _ => ()) {true} := by
  refine ⟨⟨∅, fun x hx => by simp at hx; subst hx; simp⟩, fun h => ?_⟩
  have := (descends_iff_fibre _ _ _).1 h true trivial false trivial rfl
  simp at this

/-! ## The marginals of a relation -/

/-- The two marginal views of a pair. -/
def marginals (Y₁ Y₂ : Type*) : Bool → Y₁ × Y₂ → Y₁ ⊕ Y₂ :=
  fun b y => if b then Sum.inr y.2 else Sum.inl y.1

theorem hull_marginals {Y₁ Y₂ : Type*} (K : Set (Y₁ × Y₂)) :
    hull (marginals Y₁ Y₂) K = (Prod.fst '' K) ×ˢ (Prod.snd '' K) := by
  ext ⟨a, b⟩
  simp only [hull, marginals, mem_iInter, mem_preimage, mem_image, mem_prod, Bool.forall_bool,
    Bool.false_eq_true, ite_false, ite_true, Sum.inl.injEq, Sum.inr.injEq]

theorem marginal_loss :
    hull (marginals Bool Bool) {p | p.1 = p.2} ≠ {p | p.1 = p.2} := by
  intro h
  have : ((true, false) : Bool × Bool) ∈ hull (marginals Bool Bool) {p | p.1 = p.2} := by
    rw [hull_marginals]
    exact ⟨⟨(true, true), rfl, rfl⟩, ⟨(false, false), rfl, rfl⟩⟩
  rw [h] at this
  exact Bool.noConfusion this

end Cascade.LawTransport
