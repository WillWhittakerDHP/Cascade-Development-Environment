import CascadeMemory.Form.Splits.Recoding.ProductRecoding

/-!
# Recodings of the Boolean cube that preserve every unary-conjunctive criterion

On `Fin n → Bool`, a criterion is
unary-conjunctive (conjunctive along the singleton blocking `id`) iff it `Splits id`
(`Cascade.Form.Splits.splits_iff_conj`).

* `preserves_iff_signedPerm`: a bijection `e` of `Fin n → Bool` sends every `Splits id` set to a
  `Splits id` set iff it is a signed coordinate permutation, `e x i = xor (x (σ⁻¹ i)) (b i)`.
  A preserving `e` sends each facet `{x | x i = c}` onto a facet (`image_facet`), and its inverse also preserves
  (`preserves_symm`).
* `Examples.Xor.not_preserves`: the recoding `(x₀, x₁) ↦ (x₀ xor x₁, x₁)` sends the
  splitting set `{x₀ = false}` to the non-splitting set `{x₀ = x₁}`; it is therefore not a signed
  coordinate permutation.  `Recoding.XorRecoding.φ` is the same recoding on `Bool × Bool`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Form.Splits.Recoding.Hypercube

open Splits

variable {n : ℕ}

/-- Unary-conjunctive (splitting along the singleton blocking) sets of the cube. -/
def SplitsId (C : Set (Fin n → Bool)) : Prop :=
  Splits (X := fun _ : Fin n => Bool) (id : Fin n → Fin n) C

theorem splitsId_iff (C : Set (Fin n → Bool)) :
    SplitsId C ↔ ∀ y : Fin n → Fin n → Bool, (∀ k, y k ∈ C) → (fun i => y i i) ∈ C := Iff.rfl

/-- The facet `{x | x i = c}`. -/
def facet (i : Fin n) (c : Bool) : Set (Fin n → Bool) := {x | x i = c}

theorem facet_splits (i : Fin n) (c : Bool) : SplitsId (facet i c) := by
  rw [splitsId_iff]
  intro y hy
  exact hy i

/-- `e` sends every unary-conjunctive criterion to a unary-conjunctive criterion. -/
def Preserves (e : (Fin n → Bool) ≃ (Fin n → Bool)) : Prop :=
  ∀ C : Set (Fin n → Bool), SplitsId C → SplitsId (e '' C)

theorem preserves_iff_signedPerm (e : (Fin n → Bool) ≃ (Fin n → Bool)) :
    Preserves e ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ b : Fin n → Bool, ∀ x i, e x i = xor (x (σ⁻¹ i)) (b i) := by
  have bool_equiv : ∀ (g : Bool ≃ Bool) (b : Bool), g b = xor b (g false) := by decide
  refine ((Product.preserves_tfae (X := fun _ : Fin n => Bool) e).out 1 3).trans (exists_congr fun σ => ?_)
  constructor
  · rintro ⟨g, h⟩
    refine ⟨fun i => g (σ⁻¹ i) false, fun x i => ?_⟩
    rw [← bool_equiv, ← h, show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]
  · rintro ⟨b, h⟩
    exact ⟨fun i => ⟨fun a => xor a (b (σ i)), fun a => xor a (b (σ i)), by simp [Function.LeftInverse],
      by simp [Function.RightInverse, Function.LeftInverse]⟩, fun x i => by simp [h]⟩

theorem preserves_symm {e : (Fin n → Bool) ≃ (Fin n → Bool)} (h : Preserves e) : Preserves e.symm := by
  obtain ⟨σ, b, h⟩ := (preserves_iff_signedPerm e).1 h
  refine (preserves_iff_signedPerm _).2 ⟨σ⁻¹, fun i => b (σ i), fun y i => ?_⟩
  simpa using congrArg (xor · (b (σ i))) (h (e.symm y) (σ i)).symm

theorem image_facet {e : (Fin n → Bool) ≃ (Fin n → Bool)} (h : Preserves e) (i : Fin n) (c : Bool) :
    ∃ j d, e '' facet i c = facet j d := by
  obtain ⟨σ, b, h⟩ := (preserves_iff_signedPerm e).1 h
  refine ⟨σ i, xor c (b (σ i)), Set.ext fun y => ?_⟩
  rw [Equiv.image_eq_preimage_symm]
  have : y (σ i) = xor (e.symm y i) (b (σ i)) := by simpa using h (e.symm y) (σ i)
  simp [facet, this]

/-! ## The XOR recoding -/

namespace Examples.Xor

/-- `(x₀, x₁) ↦ (x₀ xor x₁, x₁)`, an involution of `Fin 2 → Bool`. -/
def f (x : Fin 2 → Bool) : Fin 2 → Bool := ![xor (x 0) (x 1), x 1]

theorem f_f (x : Fin 2 → Bool) : f (f x) = x := by
  funext i
  fin_cases i <;> simp [f]

def e : (Fin 2 → Bool) ≃ (Fin 2 → Bool) where
  toFun := f
  invFun := f
  left_inv := f_f
  right_inv := f_f

theorem not_preserves : ¬ Preserves e := by
  intro h
  have hs := h _ (facet_splits 0 false)
  rw [splitsId_iff] at hs
  have hy : ∀ k, ![![true, true], ![false, false]] k ∈ e '' facet 0 «false» := by
    intro k
    fin_cases k
    · refine ⟨![false, true], rfl, ?_⟩
      funext i; fin_cases i <;> rfl
    · refine ⟨![false, false], rfl, ?_⟩
      funext i; fin_cases i <;> rfl
  obtain ⟨x, hx, hex⟩ := hs _ hy
  have h0 := congrFun hex 0
  have h1 := congrFun hex 1
  simp only [facet, Set.mem_setOf_eq] at hx
  simp [e, f, hx] at h0 h1
  rw [h1] at h0
  exact Bool.noConfusion h0

end Examples.Xor

end Cascade.Form.Splits.Recoding.Hypercube
