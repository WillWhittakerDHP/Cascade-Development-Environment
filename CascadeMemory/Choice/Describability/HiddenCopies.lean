import CascadeMemory.Choice.Describability.AllowanceThreshold

/-!
# Refining the situations to make a family of menus describable

Adding copies of one situation `x₀ ∈ Γ`, which the tests may distinguish and the demand ignores, leaves the
menus settling within `n` readings unchanged.  One copy for each maximal non-member not already witnessed
makes any upper family over finitely many tests describable by breaker sets of parts.  No refinement makes
a family of sufficient menus describable by obstructions unless it was already all of them.
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal Settling _root_.Inquiry.Resolution

variable {X X' Y ι O O' : Type}

theorem settleable_of_mapsTo {R : X → Y → Prop} {R' : X' → Y → Prop} {t : ι → X → O} {t' : ι → X' → O'}
    {f : X' → X} (g : O' → O) (hR : ∀ x y, R (f x) y → R' x y) (ht : ∀ i x, t i (f x) = g (t' i x))
    {J : Set ι} {n : ℕ} {Γ : Set X} {Γ' : Set X'} (hf : Set.MapsTo f Γ' Γ) (h : Settleable R t J n Γ) :
    Settleable R' t' J n Γ' := by
  induction n generalizing Γ Γ' with
  | zero =>
    rw [settleable_zero_iff] at h ⊢
    exact h.imp fun y hy x hx => hR x y (hy _ (hf hx))
  | succ n ih =>
    rw [settleable_succ_iff] at h ⊢
    refine h.imp (fun h => h.imp fun y hy x hx => hR x y (hy _ (hf hx))) ?_
    rintro ⟨i, hi, h⟩
    exact ⟨i, hi, fun o => ih (Γ := cell t Γ i (g o))
      (fun x hx => ⟨hf hx.1, by rw [ht, hx.2]⟩) (h (g o))⟩

/-- `Γ` with one added copy `(x₀, some M)` of `x₀` for each menu `M ∈ K`. -/
def copies (Γ : Set X) (x₀ : X) (K : Set (Set ι)) : Set (X × Option (Set ι)) :=
  (·, none) '' Γ ∪ (x₀, some ·) '' K

/-- Each test reads what it read before, and also tells the copy named `M` from the original when it lies
outside `M`. -/
def copyTests (t : ι → X → O) (i : ι) (p : X × Option (Set ι)) : O × Prop :=
  (t i p.1, ∃ M ∈ p.2, i ∉ M)

theorem settleable_copies_iff {R : X → Y → Prop} {t : ι → X → O} {J : Set ι} {n : ℕ} {Γ : Set X} {x₀ : X}
    (hx : x₀ ∈ Γ) (K : Set (Set ι)) :
    Settleable (fun p => R p.1) (copyTests t) J n (copies Γ x₀ K) ↔ Settleable R t J n Γ := by
  refine ⟨settleable_of_mapsTo (f := (·, none)) (·, False) (fun _ _ h => h) (fun i x => by simp [copyTests])
      fun x h => .inl ⟨x, h, rfl⟩,
    settleable_of_mapsTo (f := Prod.fst) (t' := copyTests t) Prod.fst (fun _ _ h => h) (fun _ _ => rfl) ?_⟩
  rintro _ (⟨x, h, rfl⟩ | ⟨M, -, rfl⟩)
  exacts [h, hx]

theorem describable_copies [Finite ι] {t : ι → X → O} {Γ : Set X} {x₀ : X} (hx : x₀ ∈ Γ)
    {F : Set (Set ι)} (hF : IsUpperSet F) {K : Set (Set ι)}
    (hK : ∀ M, Maximal (· ∉ F) M → M ∈ K ∨ Witnessed t Γ M) :
    Describable (copyTests t) (copies Γ x₀ K) F := by
  refine (describable_iff hF).2 fun M hM => ?_
  rcases hK M hM with h | ⟨S, hS, h⟩
  · refine ⟨{(x₀, none), (x₀, some M)}, ?_, fun i => ?_⟩
    · rintro _ (rfl | rfl)
      exacts [.inl ⟨x₀, hx, rfl⟩, .inr ⟨M, h, rfl⟩]
    · simp [Breaks, copyTests]
  · refine ⟨(·, none) '' S, Set.subset_union_of_subset_left (Set.image_mono hS) _, fun i => ?_⟩
    simp [← h i, Breaks, copyTests]

theorem eq_sufficient_of_obsDescribable_refinement {I : Issue X} {I' : Issue X'} (hI' : IsLowerSet I')
    {π : X' → X} (hπI : ∀ S, π '' S ∈ I → S ∈ I') (hI : IsLowerSet I) {t : ι → X → O} {t' : ι → X' → O'}
    {Γ : Set X} {Γ' : Set X'} (hπ : Set.MapsTo π Γ' Γ)
    (ht : ∀ i, ∀ x ∈ Γ', ∀ y ∈ Γ', t' i x = t' i y → t i (π x) = t i (π y))
    {F : Set (Set ι)} (hF : F ⊆ {J | Sufficient I t J Γ}) (hD : ObsDescribable I' t' Γ' F) :
    F = {J | Sufficient I t J Γ} := by
  have hs : {J | Sufficient I t J Γ} ⊆ {J | Sufficient I' t' J Γ'} := fun J hJ x hx =>
    hπI _ (hI (a := jointCell t J Γ (π x)) (Set.image_subset_iff.2 fun y hy =>
      ⟨hπ hy.1, fun i hi => ht i y hy.1 x hx (hy.2 i hi)⟩) (hJ _ (hπ hx)))
  exact hF.antisymm (hs.trans ((obsDescribable_iff_eq_sufficient hI' (hF.trans hs)).1 hD).ge)

end Cascade.Choice.Describability
