import Mathlib
import Cascade.Relational

/-!
# Critic witnesses for B019 (union containment, pair law, exchange)

Definitions `Faithful`, `unionF`, `PairLaw` are verbatim copies of those in workspace
`b019-wholes`, `Research/B019/UnionContainment.lean` and `ConstrainedContainment.lean`
(copied so that this file stands alone).

1. `LeastGap`: `law_cover` leaves one case undecided: the empty cover of a least name.
2. `JointUnderLaw`: under the pair law, the joint-negation decomposition (`joint_negations_iff`)
   fails: two negations each lawfully realizable with `Φ`, but not together.
3. `exchange_iff_middleExchange`: B019's `Exchange` is the release's
   `Cascade.Relational.MiddleExchange` with the target tagged by the class value.
-/

namespace B019Critic

universe u

section Defs
variable {G : Type u} [Preorder G]

def Faithful {U : Type u} (F : G → Set U) : Prop := ∀ g h : G, g ≤ h ↔ F g ⊆ F h

def unionF {U : Type u} (F : G → Set U) (L : Set G) : Set U := ⋃ g ∈ L, F g

theorem mem_unionF {U : Type u} {F : G → Set U} {L : Set G} {x : U} :
    x ∈ unionF F L ↔ ∃ g ∈ L, x ∈ F g := by
  simp [unionF]

def PairLaw {U : Type u} (F : G → Set U) : Prop :=
  ∀ (g h : G) (a b : U), a ≠ b → a ∈ F g → b ∈ F g → a ∈ F h → b ∈ F h → g = h

end Defs

/-! ## 1. The empty cover of a least name is not decided under the law -/

namespace LeastGap

/-- `false < true` in `Bool`. Both realizations are faithful and lawful; the cover of `false`
by the empty union holds in one and fails in the other. -/
def F₁ : Bool → Set (Fin 2) := fun b => if b then {0, 1} else ∅
def F₂ : Bool → Set (Fin 2) := fun b => if b then {0, 1} else {0}

theorem F₁_faithful : Faithful F₁ := by
  intro g h; cases g <;> cases h <;> simp [F₁, Set.subset_def]

theorem F₂_faithful : Faithful F₂ := by
  intro g h; cases g <;> cases h <;> simp [F₂, Set.subset_def]

theorem F₁_law : PairLaw F₁ := by
  intro g h a b; cases g <;> cases h <;> simp [F₁]

theorem F₂_law : PairLaw F₂ := by
  intro g h a b; cases g <;> cases h <;> simp [F₂] <;> revert a b <;> decide

theorem strictly_below : (false : Bool) ≤ true ∧ (false : Bool) ≠ true := by decide

theorem cover_holds_F₁ : F₁ false ⊆ unionF F₁ (∅ : Set Bool) := by
  simp [F₁]

theorem cover_fails_F₂ : ¬ F₂ false ⊆ unionF F₂ (∅ : Set Bool) := by
  intro h
  have := h (show (0 : Fin 2) ∈ F₂ false by simp [F₂])
  simp [mem_unionF] at this

end LeastGap

/-! ## 2. Joint negations under the pair law -/

namespace JointUnderLaw

inductive N5 | A | B | D | E | T
  deriving DecidableEq

open N5

instance : Fintype N5 := ⟨{A, B, D, E, T}, by intro x; cases x <;> simp⟩

instance : PartialOrder N5 where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

instance : DecidableRel (α := N5) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (x = y))

/-- `Φ = {T ⊆ A ∪ B, T ⊆ D ∪ E}`. -/
def Φ : Set (Set N5 × Set N5) := {({T}, {A, B}), ({T}, {D, E})}
/-- `ψ₁ : T ⊆ A ∪ D`, `ψ₂ : T ⊆ A ∪ E` (both to be negated). -/
def ψ₁ : Set N5 × Set N5 := ({T}, {A, D})
def ψ₂ : Set N5 × Set N5 := ({T}, {A, E})

/-- The impossibility uses only the law and `T ≠ B` (faithfulness is not needed). -/
theorem not_joint {U : Type} (F : N5 → Set U) (hL : PairLaw F)
    (hΦ : ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2)
    (h₁ : ¬ unionF F ψ₁.1 ⊆ unionF F ψ₁.2) (h₂ : ¬ unionF F ψ₂.1 ⊆ unionF F ψ₂.2) : False := by
  have hAB := hΦ _ (Or.inl rfl)
  have hDE := hΦ _ (Or.inr rfl)
  simp only [Set.not_subset] at h₁ h₂
  obtain ⟨x, hxT, hx⟩ := h₁
  obtain ⟨y, hyT, hy⟩ := h₂
  simp only [ψ₁, ψ₂, mem_unionF, Set.mem_singleton_iff, Set.mem_insert_iff, exists_eq_left,
    exists_eq_or_imp, not_or] at hxT hyT hx hy
  have hxB : x ∈ F B := by
    obtain ⟨g, hg, hxg⟩ := mem_unionF.1 (hAB (mem_unionF.2 ⟨T, rfl, hxT⟩))
    simp at hg; rcases hg with rfl | rfl
    · exact absurd hxg hx.1
    · exact hxg
  have hxE : x ∈ F E := by
    obtain ⟨g, hg, hxg⟩ := mem_unionF.1 (hDE (mem_unionF.2 ⟨T, rfl, hxT⟩))
    simp at hg; rcases hg with rfl | rfl
    · exact absurd hxg hx.2
    · exact hxg
  have hyB : y ∈ F B := by
    obtain ⟨g, hg, hyg⟩ := mem_unionF.1 (hAB (mem_unionF.2 ⟨T, rfl, hyT⟩))
    simp at hg; rcases hg with rfl | rfl
    · exact absurd hyg hy.1
    · exact hyg
  have hxy : x ≠ y := by rintro rfl; exact hy.2 hxE
  exact absurd (hL T B x y hxy hxT hyT hxB hyB) (by decide)

/-- Carrier `Fin 6`: `a = 0`, `b = 1`, private points `pA pB pD pE = 2 3 4 5`. -/
def X₁ : N5 → Finset (Fin 6)
  | A => {0, 2} | B => {1, 3} | D => {0, 4} | E => {1, 5} | T => {0, 1}
def X₂ : N5 → Finset (Fin 6)
  | A => {0, 2} | B => {1, 3} | D => {1, 4} | E => {0, 5} | T => {0, 1}

theorem X₁_faithful : Faithful (fun g => (X₁ g : Set (Fin 6))) := by
  intro g h; rw [Finset.coe_subset]; show g = h ↔ _; revert g h; decide
theorem X₂_faithful : Faithful (fun g => (X₂ g : Set (Fin 6))) := by
  intro g h; rw [Finset.coe_subset]; show g = h ↔ _; revert g h; decide
theorem X₁_law : PairLaw (fun g => (X₁ g : Set (Fin 6))) := by
  intro g h a b; simp only [Finset.mem_coe]; revert g h a b; decide
theorem X₂_law : PairLaw (fun g => (X₂ g : Set (Fin 6))) := by
  intro g h a b; simp only [Finset.mem_coe]; revert g h a b; decide

theorem union_coe (X : N5 → Finset (Fin 6)) (L : Set N5) (x : Fin 6) :
    x ∈ unionF (fun g => (X g : Set (Fin 6))) L ↔ ∃ g ∈ L, x ∈ X g := by
  simp [mem_unionF]

theorem X₁_Φ : ∀ φ ∈ Φ, unionF (fun g => (X₁ g : Set (Fin 6))) φ.1 ⊆
    unionF (fun g => (X₁ g : Set (Fin 6))) φ.2 := by
  rintro φ (rfl | rfl) x hx <;> simp only [union_coe] at hx ⊢ <;>
    simp at hx ⊢ <;> revert x <;> decide

theorem X₂_Φ : ∀ φ ∈ Φ, unionF (fun g => (X₂ g : Set (Fin 6))) φ.1 ⊆
    unionF (fun g => (X₂ g : Set (Fin 6))) φ.2 := by
  rintro φ (rfl | rfl) x hx <;> simp only [union_coe] at hx ⊢ <;>
    simp at hx ⊢ <;> revert x <;> decide

theorem X₁_not_ψ₁ : ¬ unionF (fun g => (X₁ g : Set (Fin 6))) ψ₁.1 ⊆
    unionF (fun g => (X₁ g : Set (Fin 6))) ψ₁.2 := by
  intro h
  have := h ((union_coe X₁ _ 1).2 ⟨T, rfl, by decide⟩)
  rw [union_coe] at this; simp [ψ₁] at this; revert this; decide

theorem X₂_not_ψ₂ : ¬ unionF (fun g => (X₂ g : Set (Fin 6))) ψ₂.1 ⊆
    unionF (fun g => (X₂ g : Set (Fin 6))) ψ₂.2 := by
  intro h
  have := h ((union_coe X₂ _ 1).2 ⟨T, rfl, by decide⟩)
  rw [union_coe] at this; simp [ψ₂] at this; revert this; decide

/-- Under the law, the decomposition of `joint_negations_iff` fails: each negation is lawfully and
faithfully realizable with `Φ`, but no lawful realization (faithful or not) has both. -/
theorem joint_negations_fail_under_law :
    (∃ (U : Type) (F : N5 → Set U), Faithful F ∧ PairLaw F ∧
        (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧ ¬ unionF F ψ₁.1 ⊆ unionF F ψ₁.2) ∧
    (∃ (U : Type) (F : N5 → Set U), Faithful F ∧ PairLaw F ∧
        (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧ ¬ unionF F ψ₂.1 ⊆ unionF F ψ₂.2) ∧
    ¬ (∃ (U : Type) (F : N5 → Set U), PairLaw F ∧
        (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
        ¬ unionF F ψ₁.1 ⊆ unionF F ψ₁.2 ∧ ¬ unionF F ψ₂.1 ⊆ unionF F ψ₂.2) :=
  ⟨⟨_, _, X₁_faithful, X₁_law, X₁_Φ, X₁_not_ψ₁⟩, ⟨_, _, X₂_faithful, X₂_law, X₂_Φ, X₂_not_ψ₂⟩,
    fun ⟨_, F, hL, hΦ, h₁, h₂⟩ => not_joint F hL hΦ h₁ h₂⟩

end JointUnderLaw

/-! ## 3. `Exchange` is a tagged `MiddleExchange` -/

section ExchangeBridge

variable {X Y W W' : Type}

/-- Verbatim copy of `JoinTranslation.Exchange`. -/
def Exchange (f : W → W') (R : X → W → Prop) (S : Y → W → Prop) : Prop :=
  ∀ x y t₁ t₂, R x t₁ → S y t₂ → f t₁ = f t₂ → ∃ t, f t = f t₁ ∧ R x t ∧ S y t

/-- `S` with its output tagged by the class of the shared variable. -/
def tagged (f : W → W') (S : Y → W → Prop) : W → Y × W' → Prop := fun t p => S p.1 t ∧ f t = p.2

theorem exchange_iff_middleExchange (f : W → W') (R : X → W → Prop) (S : Y → W → Prop) :
    Exchange f R S ↔ Cascade.Relational.MiddleExchange R f (tagged f S) := by
  constructor
  · rintro h x ⟨y, w'⟩ ⟨v, ⟨m, hR, rfl⟩, ⟨m', hm', hS, hw⟩⟩
    obtain ⟨t, ht, hRt, hSt⟩ := h x y m m' hR hS hm'.symm
    exact ⟨t, hRt, hSt, by rw [ht, ← hw, hm']⟩
  · intro h x y t₁ t₂ hR hS hf
    obtain ⟨t, hRt, hSt, ht⟩ := h x (y, f t₁) ⟨f t₁, ⟨t₁, hR, rfl⟩, ⟨t₂, hf.symm, hS, hf.symm⟩⟩
    exact ⟨t, ht, hRt, hSt⟩

end ExchangeBridge

end B019Critic
