import CascadeMemory.Choice.Describability.HiddenCopies
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# How many situations a refinement must add

One added copy of a situation for each unwitnessed maximal non-member makes an upper family over finitely many tests
describable (`describable_copies`).  In the worst case no refinement of one situation does with fewer: the family
containing only the full menu has one maximal non-member for each test, and is describable on a nonempty `Γ` only if
`Γ` has more situations than there are tests (`card_lt_of_describable_full`).  For other families fewer can do, since
the added situations can witness a menu between them: from one situation, two more witness three menus
(`two_added_witness_three`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Describability

open Transversal

theorem card_lt_of_describable_full {X ι O : Type} [Finite ι] {t : ι → X → O} {Γ : Set X} (hΓ : Γ.Nonempty)
    (hD : Describable t Γ {Set.univ}) : (Nat.card ι : ℕ∞) + 1 ≤ Γ.encard := by
  classical
  have := Fintype.ofFinite ι
  rcases Γ.finite_or_infinite with hf | hf
  swap; · simp [hf.encard_eq]
  have := hf.fintype
  have hw (i : ι) : ∃ x y : Γ, t i x ≠ t i y ∧ ∀ j ≠ i, t j x = t j y := by
    obtain ⟨S, hS, h⟩ := witnessed_of_describable hD (M := {i}ᶜ)
      ⟨by simp, fun M hM hle j hj => by
        rintro rfl
        exact hM (Set.eq_univ_of_forall fun k => (eq_or_ne k j).elim (· ▸ hj) (hle ·))⟩
    obtain ⟨x, hx, y, hy, hne⟩ := (h i).2 (by simp)
    exact ⟨⟨x, hS hx⟩, ⟨y, hS hy⟩, hne, fun j hj => by_contra fun hc => (h j).1 ⟨x, hx, y, hy, hc⟩ hj⟩
  choose x y hne heq using hw
  let v : Option ι → Γ → ℚ := fun o z => o.elim 1 fun i => if t i z = t i (x i) then 1 else 0
  have hv : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have hz (z : Γ) : g none + ∑ i, g (some i) * v (some i) z = 0 := by
      simpa [Fintype.sum_option, v] using congrFun hg z
    have hs (i : ι) : g (some i) = 0 := by
      have h := (hz (x i)).trans (hz (y i)).symm
      rw [add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h
      · simpa [v, (hne i).symm] using h
      · intro j _ hj; simp [v, heq i j hj]
      · simp
    rintro (_ | i)
    exacts [by simpa [hs] using hz ⟨_, hΓ.some_mem⟩, hs i]
  have := hv.fintype_card_le_finrank
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  simp only [Fintype.card_option, Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast Nat.card_eq_fintype_card (α := ι) ▸ this

theorem two_added_witness_three :
    let t : Fin 3 → Fin 3 → Bool := fun i x => decide (x = i)
    let F : Set (Set (Fin 3)) := {J | J.Nontrivial}
    (∀ i, Maximal (· ∉ F) {i} ∧ ¬ Witnessed t {0} {i}) ∧ Describable t Set.univ F := by
  intro t F
  refine ⟨fun i => ⟨⟨by simp [F], fun M hM hle => ?_⟩, ?_⟩, ?_⟩
  · exact fun j hj => Set.not_nontrivial_iff.1 hM hj (hle rfl)
  · rintro ⟨S, hS, h⟩
    refine not_breaks_of_subsingleton (Set.subsingleton_singleton.anti hS) ((h (i + 1)).2 ?_)
    revert i; simp
  · refine ⟨{S | ∃ i j, i ≠ j ∧ S = {i, j}}, fun _ _ => Set.subset_univ _, fun J => ?_⟩
    have hb (k i j : Fin 3) (h : i ≠ j) : Breaks t k {i, j} ↔ k = i ∨ k = j := by
      simp only [Breaks, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, t]
      revert k i j; decide
    constructor
    · rintro ⟨a, ha, b, hb', hab⟩ _ ⟨i, j, hij, rfl⟩
      simp only [hb _ i j hij]
      have key : ∀ a b i j : Fin 3, a ≠ b → i ≠ j → (a = i ∨ a = j) ∨ (b = i ∨ b = j) := by decide
      exact (key a b i j hab hij).elim (⟨a, ha, ·⟩) (⟨b, hb', ·⟩)
    · intro h
      obtain ⟨a, ha, -⟩ := h _ ⟨0, 1, by decide, rfl⟩
      obtain ⟨b, hbJ, hb'⟩ := h _ ⟨a + 1, a + 2, by simp, rfl⟩
      have key : ∀ a b : Fin 3, b = a + 1 ∨ b = a + 2 → a ≠ b := by decide
      exact ⟨a, ha, b, hbJ, key a b ((hb _ _ _ (by simp)).1 hb')⟩

end Cascade.Choice.Describability
