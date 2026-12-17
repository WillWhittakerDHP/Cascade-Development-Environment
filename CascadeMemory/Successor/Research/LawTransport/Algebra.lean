import Research.LawTransport.Basic
import Cascade.Sufficiency

/-!
# The laws a description can carry

Truth descent is fibrewise constancy on the background. The laws that descend along one
description therefore form a complete Boolean algebra (relative to `Γ`), so every
combination of descending laws descends; non-descending laws need not combine.
-/

namespace LawTransport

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

/-- Bridge to the release: truth descent is `Cascade.Sufficiency.Recognizes` (fibre-uniformity). -/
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

/-- Descent is monotone in the description: a law descending along `f` descends along any
finer description `g` with `f = h ∘ g`. -/
theorem descends_of_factor {W : Type*} {g : X → W} (h : W → Y) (hfg : ∀ x ∈ Γ, f x = h (g x))
    {L : Set X} (hd : Descends Γ f L) : Descends Γ g L := by
  obtain ⟨L', hL'⟩ := hd
  exact ⟨h ⁻¹' L', fun x hx => by rw [hL' x hx, hfg x hx]; rfl⟩

/-- Descent on a restricted background is inherited by every smaller background. -/
theorem descends_mono {Γ' : Set X} (hΓ : Γ' ⊆ Γ) {L : Set X} (hd : Descends Γ f L) :
    Descends Γ' f L := by
  obtain ⟨L', hL'⟩ := hd
  exact ⟨L', fun x hx => hL' x (hΓ hx)⟩

/-- The background can carry a law the free family cannot: on `Γ`, a law descends as soon
as it is constant on the fibres *within `Γ`*; enlarging the background can break that. -/
theorem descends_background_example :
    Descends ({false} : Set Bool) (fun _ => ()) {true} ∧
      ¬ Descends (univ : Set Bool) (fun _ => ()) {true} := by
  refine ⟨⟨∅, fun x hx => by simp at hx; subst hx; simp⟩, fun h => ?_⟩
  have := (descends_iff_fibre _ _ _).1 h true trivial false trivial rfl
  simp at this

/-! ## Marginal loss

A paired description `x ↦ (f₁ x, f₂ x)` retains each case completely when the pair is
injective; but if only the two marginal families are retained, the recombination is their
product, which is the local hull of the joint image for the two coordinate views. -/

/-- The two marginal views of a pair. -/
def marginals (Y₁ Y₂ : Type*) : Bool → Y₁ × Y₂ → Y₁ ⊕ Y₂ :=
  fun b y => if b then Sum.inr y.2 else Sum.inl y.1

theorem hull_marginals {Y₁ Y₂ : Type*} (K : Set (Y₁ × Y₂)) :
    hull (marginals Y₁ Y₂) K = (Prod.fst '' K) ×ˢ (Prod.snd '' K) := by
  ext ⟨a, b⟩
  simp only [hull, marginals, mem_iInter, mem_preimage, mem_image, mem_prod, Bool.forall_bool,
    Bool.false_eq_true, ite_false, ite_true, Sum.inl.injEq, Sum.inr.injEq]

/-- Retaining only the marginal families loses which values occur together: the diagonal of
`Bool × Bool` is not recovered from its marginals. -/
theorem marginal_loss :
    hull (marginals Bool Bool) {p | p.1 = p.2} ≠ {p | p.1 = p.2} := by
  intro h
  have : ((true, false) : Bool × Bool) ∈ hull (marginals Bool Bool) {p | p.1 = p.2} := by
    rw [hull_marginals]
    exact ⟨⟨(true, true), rfl, rfl⟩, ⟨(false, false), rfl, rfl⟩⟩
  rw [h] at this
  exact Bool.noConfusion this

end LawTransport
