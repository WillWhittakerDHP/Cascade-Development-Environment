import Mathlib
import Research.Organized.SplittingClosure

/-!
# Recodings of the Boolean cube that preserve every unary-conjunctive criterion

Card s7r528xy (B3-A08, with j6fbh7z7 merged into it).  On `Fin n → Bool`, a criterion is
unary-conjunctive (conjunctive along the singleton blocking `id`) iff it `Splits id`
(`B3A08.Grouping.conj_iff_splits`; copied here as `RR18.SplittingClosure.conj_iff_splits`).

* `preserves_iff_signedPerm`: a bijection `e` of `Fin n → Bool` sends every `Splits id` set to a
  `Splits id` set iff it is a signed coordinate permutation, `e x i = xor (x (σ⁻¹ i)) (b i)`.
  The proof is elementary (no Hamming distance): facets `{x | x i = c}` are exactly the nonempty proper
  splitting sets that are maximal, a preserving `e` permutes them (its inverse also preserves, by
  finiteness), and disjoint facet pairs go to disjoint facet pairs.
* `Xor.not_preserves`, `Xor.not_signedPerm`: the recoding `(x₀, x₁) ↦ (x₀ xor x₁, x₁)` sends the
  splitting set `{x₀ = false}` to the non-splitting set `{x₀ = x₁}`; it is therefore not a signed
  coordinate permutation.  This is the instance recorded in tfp5nj8b (on `Bool × Bool`) in cube form.

`Splits` and `glue` are the verbatim copies in `SplittingClosure` of `B3A08.Grouping`
(lab/rr15-a08 6507490, `COMMISSIONS/B3-A08/organized/Grouping.lean`).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.HypercubeRecoding

open RR18.SplittingClosure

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

theorem const_mem_facet (i : Fin n) (c : Bool) : (fun _ => c) ∈ facet i c := rfl

theorem const_not_mem_facet (i : Fin n) (c : Bool) : (fun _ => !c) ∉ facet i c := by
  simp [facet]

/-- A nonempty splitting set contained in no facet is the whole cube. -/
theorem eq_univ_of_not_sub_facet {R : Set (Fin n → Bool)} (hR : SplitsId R)
    (h : ∀ i c, ¬ R ⊆ facet i c) : R = Set.univ := by
  rw [splitsId_iff] at hR
  apply Set.eq_univ_of_forall
  intro x
  have hw : ∀ k, ∃ r ∈ R, r k = x k := by
    intro k
    have := h k (!x k)
    rw [Set.not_subset] at this
    obtain ⟨r, hr, hrk⟩ := this
    refine ⟨r, hr, ?_⟩
    simp only [facet, Set.mem_setOf_eq] at hrk
    cases hx : x k <;> cases hr' : r k <;> simp_all
  choose y hy hyx using hw
  have := hR y hy
  have e : (fun i => y i i) = x := funext hyx
  rwa [e] at this

/-- Hence a splitting set that misses some point lies in a facet. -/
theorem sub_facet_of_splits {R : Set (Fin n → Bool)} (hR : SplitsId R) {z : Fin n → Bool}
    (hz : z ∉ R) : ∃ i c, R ⊆ facet i c := by
  by_contra h
  push_neg at h
  exact hz ((eq_univ_of_not_sub_facet hR h) ▸ Set.mem_univ z)

theorem facet_sub_facet {i j : Fin n} {c d : Bool} (h : facet i c ⊆ facet j d) : i = j ∧ c = d := by
  classical
  have hij : i = j := by
    by_contra hne
    have hx : Function.update (fun _ => c) j (!d) ∈ facet i c := by
      simp [facet, Function.update_of_ne hne]
    have := h hx
    simp [facet] at this
  subst hij
  exact ⟨rfl, h (const_mem_facet i c)⟩

theorem facet_disjoint {j j' : Fin n} {d d' : Bool}
    (h : Disjoint (facet j d) (facet j' d')) : j = j' ∧ d' = !d := by
  classical
  have hjj : j = j' := by
    by_contra hne
    have hx : Function.update (fun _ => d') j d ∈ facet j d ∩ facet j' d' := by
      refine ⟨?_, ?_⟩
      · simp [facet]
      · simp [facet, Function.update_of_ne (Ne.symm hne)]
    exact Set.disjoint_iff.1 h hx
  subst hjj
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hdd : d' = d := by cases d <;> cases d' <;> simp_all
  subst hdd
  exact Set.disjoint_iff.1 h ⟨const_mem_facet j d', const_mem_facet j d'⟩

/-- A signed coordinate permutation (hypercube automorphism). -/
def SignedPerm (e : (Fin n → Bool) ≃ (Fin n → Bool)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∃ b : Fin n → Bool, ∀ x i, e x i = xor (x (σ⁻¹ i)) (b i)

/-- `e` sends every unary-conjunctive criterion to a unary-conjunctive criterion. -/
def Preserves (e : (Fin n → Bool) ≃ (Fin n → Bool)) : Prop :=
  ∀ C : Set (Fin n → Bool), SplitsId C → SplitsId (e '' C)

/-- Signed coordinate permutations preserve unary-conjunctive criteria. -/
theorem preserves_of_signedPerm {e : (Fin n → Bool) ≃ (Fin n → Bool)} (h : SignedPerm e) :
    Preserves e := by
  obtain ⟨σ, b, hf⟩ := h
  intro C hC
  rw [splitsId_iff] at hC ⊢
  intro y hy
  choose c hc hce using hy
  refine ⟨fun i => c (σ i) i, hC (fun k => c (σ k)) (fun k => hc _), ?_⟩
  funext j
  rw [hf, show σ (σ⁻¹ j) = j from σ.apply_symm_apply j, ← hf, hce]

/-- A preserving bijection of the finite cube has a preserving inverse. -/
theorem preserves_symm {e : (Fin n → Bool) ≃ (Fin n → Bool)} (h : Preserves e) :
    Preserves e.symm := by
  let f : {C : Set (Fin n → Bool) // SplitsId C} → {C : Set (Fin n → Bool) // SplitsId C} :=
    fun C => ⟨e '' C.1, h _ C.2⟩
  have hinj : Function.Injective f := by
    intro C C' hCC
    apply Subtype.ext
    have : e '' C.1 = e '' C'.1 := congrArg Subtype.val hCC
    exact (Set.image_injective.2 e.injective) this
  have hsurj := Finite.injective_iff_surjective.1 hinj
  intro D hD
  obtain ⟨C, hC⟩ := hsurj ⟨D, hD⟩
  have hCD : e '' C.1 = D := congrArg Subtype.val hC
  have : e.symm '' D = C.1 := by rw [← hCD, Equiv.symm_image_image]
  rw [this]
  exact C.2

/-- A preserving bijection sends each facet onto a facet. -/
theorem image_facet {e : (Fin n → Bool) ≃ (Fin n → Bool)} (h : Preserves e) (i : Fin n) (c : Bool) :
    ∃ j d, e '' facet i c = facet j d := by
  have hout : e (fun _ => !c) ∉ e '' facet i c := by
    rw [e.injective.mem_set_image]; exact const_not_mem_facet i c
  obtain ⟨j, d, hjd⟩ := sub_facet_of_splits (h _ (facet_splits i c)) hout
  refine ⟨j, d, Set.Subset.antisymm hjd ?_⟩
  have hout' : e.symm (fun _ => !d) ∉ e.symm '' facet j d := by
    rw [e.symm.injective.mem_set_image]; exact const_not_mem_facet j d
  obtain ⟨i', c', hic⟩ := sub_facet_of_splits (preserves_symm h _ (facet_splits j d)) hout'
  have hF : facet i c ⊆ e.symm '' facet j d := by
    intro x hx
    exact ⟨e x, hjd ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  obtain ⟨rfl, rfl⟩ := facet_sub_facet (hF.trans hic)
  intro y hy
  exact ⟨e.symm y, hic ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- **Preserving bijections are signed coordinate permutations.** -/
theorem signedPerm_of_preserves {e : (Fin n → Bool) ≃ (Fin n → Bool)} (h : Preserves e) :
    SignedPerm e := by
  classical
  choose J D hJD using image_facet h
  have hdis : ∀ i, J i true = J i false ∧ D i false = !(D i true) := by
    intro i
    have hd : Disjoint (facet i true) (facet i false) := by
      rw [Set.disjoint_iff]
      rintro x ⟨h1, h2⟩
      simp only [facet, Set.mem_setOf_eq] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    have hd' : Disjoint (e '' facet i true) (e '' facet i false) :=
      (Set.disjoint_image_iff e.injective).2 hd
    rw [hJD, hJD] at hd'
    exact facet_disjoint hd'
  -- the coordinate formula
  have hform : ∀ x i, e x (J i false) = xor (x i) (D i false) := by
    intro x i
    have hm : e x ∈ e '' facet i (x i) := ⟨x, rfl, rfl⟩
    rw [hJD] at hm
    simp only [facet, Set.mem_setOf_eq] at hm
    cases hx : x i
    · rw [hx] at hm; simpa using hm
    · rw [hx, (hdis i).1] at hm
      rw [hm, (hdis i).2]; simp
  let σ0 : Fin n → Fin n := fun i => J i false
  have hinj : Function.Injective σ0 := by
    intro i i' hii
    by_contra hne
    have h0 := hform (fun _ => false) i
    have h0' := hform (fun _ => false) i'
    have h1 := hform (Function.update (fun _ => false) i true) i
    have h1' := hform (Function.update (fun _ => false) i true) i'
    simp only [σ0] at hii
    rw [hii] at h0 h1
    rw [h0] at h0'
    rw [h1] at h1'
    simp [Function.update_of_ne (Ne.symm hne)] at h0' h1'
    rw [h0'] at h1'
    cases hb : D i' false <;> simp_all
  have hbij : Function.Bijective σ0 := Finite.injective_iff_bijective.1 hinj
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ0 hbij
  refine ⟨σ, fun j => D (σ⁻¹ j) false, fun x j => ?_⟩
  have hs : σ0 (σ⁻¹ j) = j := σ.apply_symm_apply j
  have := hform x (σ⁻¹ j)
  rw [show J (σ⁻¹ j) false = j from hs] at this
  exact this

/-- **s7r528xy.** A bijection of `Fin n → Bool` preserves every unary-conjunctive criterion iff it is a
signed coordinate permutation. -/
theorem preserves_iff_signedPerm (e : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (∀ C : Set (Fin n → Bool), SplitsId C → SplitsId (e '' C)) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ b : Fin n → Bool, ∀ x i, e x i = xor (x (σ⁻¹ i)) (b i) :=
  ⟨signedPerm_of_preserves, preserves_of_signedPerm⟩

/-! ## The XOR witness (j6fbh7z7 / tfp5nj8b, in cube form) -/

namespace Xor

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

/-- `{x₀ = false}` splits, but its image does not. -/
theorem not_preserves : ¬ Preserves e := by
  intro h
  have hs := h _ (facet_splits 0 false)
  rw [splitsId_iff] at hs
  have hy : ∀ k, ![![true, true], ![false, false]] k ∈ e '' facet 0 false := by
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

/-- The XOR recoding is not a signed coordinate permutation: an instance of `preserves_iff_signedPerm`. -/
theorem not_signedPerm : ¬ SignedPerm e := fun h => not_preserves (preserves_of_signedPerm h)

end Xor

end RR18.HypercubeRecoding
