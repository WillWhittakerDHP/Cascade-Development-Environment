import Research.B019.UnionContainment

/-!
# Sums of realizations: why single answers decide joint negations, and where the pair law blocks it

The sum of two realizations over the same names puts their carriers side by side
(`sumRep F₁ F₂ g = inl '' F₁ g ∪ inr '' F₂ g`). A union inclusion holds in the sum iff it holds in both
(`sum_unionF_iff`); the sum of faithful realizations is faithful (`sum_faithful`). Hence, over all
faithful realizations, accepted inclusions together with two negated ones are jointly realizable iff
each negation is realizable with the accepted ones (`joint_negations_iff`).

The sum identifies same-named wholes across the two carriers, so it can create a joint witness: two
distinct wholes each sharing one member in each summand share two members in the sum
(`sum_breaks_pairLaw`). Under the pair-identity law the family of realizations is not closed under sums.
-/

universe u

namespace WholeContainment

variable {G : Type u} [Preorder G]

/-- Side-by-side sum of two realizations over the same names. -/
def sumRep {U₁ U₂ : Type u} (F₁ : G → Set U₁) (F₂ : G → Set U₂) (g : G) : Set (U₁ ⊕ U₂) :=
  Sum.inl '' F₁ g ∪ Sum.inr '' F₂ g

theorem mem_sumRep_inl {U₁ U₂ : Type u} {F₁ : G → Set U₁} {F₂ : G → Set U₂} {g : G} {x : U₁} :
    Sum.inl x ∈ sumRep F₁ F₂ g ↔ x ∈ F₁ g := by
  simp [sumRep]

theorem mem_sumRep_inr {U₁ U₂ : Type u} {F₁ : G → Set U₁} {F₂ : G → Set U₂} {g : G} {y : U₂} :
    Sum.inr y ∈ sumRep F₁ F₂ g ↔ y ∈ F₂ g := by
  simp [sumRep]

theorem sumRep_subset_iff {U₁ U₂ : Type u} (F₁ : G → Set U₁) (F₂ : G → Set U₂) (A B : Set G) :
    unionF (sumRep F₁ F₂) A ⊆ unionF (sumRep F₁ F₂) B ↔
      unionF F₁ A ⊆ unionF F₁ B ∧ unionF F₂ A ⊆ unionF F₂ B := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨g, hg, hxg⟩ := mem_unionF.1 hx
      obtain ⟨r, hr, hxr⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, mem_sumRep_inl.2 hxg⟩))
      exact mem_unionF.2 ⟨r, hr, mem_sumRep_inl.1 hxr⟩
    · obtain ⟨g, hg, hyg⟩ := mem_unionF.1 hy
      obtain ⟨r, hr, hyr⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, mem_sumRep_inr.2 hyg⟩))
      exact mem_unionF.2 ⟨r, hr, mem_sumRep_inr.1 hyr⟩
  · rintro ⟨h₁, h₂⟩ z hz
    obtain ⟨g, hg, hzg⟩ := mem_unionF.1 hz
    cases z with
    | inl x =>
      obtain ⟨r, hr, hxr⟩ := mem_unionF.1 (h₁ (mem_unionF.2 ⟨g, hg, mem_sumRep_inl.1 hzg⟩))
      exact mem_unionF.2 ⟨r, hr, mem_sumRep_inl.2 hxr⟩
    | inr y =>
      obtain ⟨r, hr, hyr⟩ := mem_unionF.1 (h₂ (mem_unionF.2 ⟨g, hg, mem_sumRep_inr.1 hzg⟩))
      exact mem_unionF.2 ⟨r, hr, mem_sumRep_inr.2 hyr⟩

theorem sumRep_single {U₁ U₂ : Type u} (F₁ : G → Set U₁) (F₂ : G → Set U₂) (g h : G) :
    sumRep F₁ F₂ g ⊆ sumRep F₁ F₂ h ↔ F₁ g ⊆ F₁ h ∧ F₂ g ⊆ F₂ h := by
  constructor
  · intro hs
    exact ⟨fun x hx => mem_sumRep_inl.1 (hs (mem_sumRep_inl.2 hx)),
      fun y hy => mem_sumRep_inr.1 (hs (mem_sumRep_inr.2 hy))⟩
  · rintro ⟨h₁, h₂⟩ z hz
    cases z with
    | inl x => exact mem_sumRep_inl.2 (h₁ (mem_sumRep_inl.1 hz))
    | inr y => exact mem_sumRep_inr.2 (h₂ (mem_sumRep_inr.1 hz))

theorem sum_faithful {U₁ U₂ : Type u} {F₁ : G → Set U₁} {F₂ : G → Set U₂}
    (h₁ : Faithful F₁) (h₂ : Faithful F₂) : Faithful (sumRep F₁ F₂) := by
  intro g h
  rw [sumRep_single, ← h₁, ← h₂, and_self]

/-- Over all faithful realizations, accepted inclusions `Φ` and two negated inclusions are jointly
realizable iff each negation is realizable together with `Φ`. -/
theorem joint_negations_iff (Φ : Set (Set G × Set G)) (ψ₁ ψ₂ : Set G × Set G) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F ψ₁.1 ⊆ unionF F ψ₁.2 ∧ ¬ unionF F ψ₂.1 ⊆ unionF F ψ₂.2) ↔
      (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F ψ₁.1 ⊆ unionF F ψ₁.2) ∧
      (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F ψ₂.1 ⊆ unionF F ψ₂.2) := by
  constructor
  · rintro ⟨U, F, hF, hΦ, h₁, h₂⟩
    exact ⟨⟨U, F, hF, hΦ, h₁⟩, ⟨U, F, hF, hΦ, h₂⟩⟩
  · rintro ⟨⟨U₁, F₁, hF₁, hΦ₁, h₁⟩, ⟨U₂, F₂, hF₂, hΦ₂, h₂⟩⟩
    refine ⟨U₁ ⊕ U₂, sumRep F₁ F₂, sum_faithful hF₁ hF₂, fun φ hφ => ?_, ?_, ?_⟩
    · exact (sumRep_subset_iff F₁ F₂ φ.1 φ.2).2 ⟨hΦ₁ φ hφ, hΦ₂ φ hφ⟩
    · intro h
      exact h₁ ((sumRep_subset_iff F₁ F₂ _ _).1 h).1
    · intro h
      exact h₂ ((sumRep_subset_iff F₁ F₂ _ _).1 h).2

/-- Pair-identity law (as in `ConstrainedContainment`). -/
def PairLaw' {U : Type u} (F : G → Set U) : Prop :=
  ∀ (g h : G) (a b : U), a ≠ b → a ∈ F g → b ∈ F g → a ∈ F h → b ∈ F h → g = h

/-- The sum creates a joint witness: wholes sharing one member in each summand share two in the sum. -/
theorem sum_breaks_pairLaw {U₁ U₂ : Type u} (F₁ : G → Set U₁) (F₂ : G → Set U₂) {g h : G}
    (hne : g ≠ h) {x : U₁} {y : U₂} (hx : x ∈ F₁ g ∧ x ∈ F₁ h) (hy : y ∈ F₂ g ∧ y ∈ F₂ h) :
    ¬ PairLaw' (sumRep F₁ F₂) := by
  intro hL
  exact hne (hL g h (Sum.inl x) (Sum.inr y) Sum.inl_ne_inr (mem_sumRep_inl.2 hx.1)
    (mem_sumRep_inr.2 hy.1) (mem_sumRep_inl.2 hx.2) (mem_sumRep_inr.2 hy.2))

end WholeContainment
