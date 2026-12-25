import CascadeMemory.Matching.FurtherLaws

/-!
# A pair used by an odd matching and by an even one

Given an odd permutation that uses allowed pairs only and sends `i` to `j`, an even one does so too exactly when the
exchanges the odd one allows contain a cycle of even length that leaves `i` alone.
-/

set_option autoImplicit false

namespace Cascade.Matching

open Equiv

theorem exists_even_through_iff {α : Type} [Fintype α] [DecidableEq α] {R : α → α → Prop} {i j : α} {σ : Perm α}
    (hij : σ i = j) (hσ : ∀ x, R x (σ x)) (hs : Perm.sign σ = -1) :
    (∃ τ : Perm α, Perm.sign τ = 1 ∧ τ i = j ∧ ∀ x, R x (τ x)) ↔
      ∃ c : Perm α, c.IsCycle ∧ Even c.support.card ∧ i ∉ c.support ∧ ∀ x ∈ c.support, R x (σ (c x)) := by
  have key := exists_opposite_sign_iff (R := fun x y => R x y ∧ (x = i → y = j)) (σ := σ)
    fun x => ⟨hσ x, fun h => h ▸ hij⟩
  rw [hs, neg_neg] at key
  constructor
  · rintro ⟨τ, h1, h, hR⟩
    obtain ⟨c, hc, he, hx⟩ := key.1 ⟨τ, fun x => ⟨hR x, fun e => e ▸ h⟩, h1⟩
    exact ⟨c, hc, he, fun hi => Perm.mem_support.1 hi (σ.injective (((hx i hi).2 rfl).trans hij.symm)),
      fun x h => (hx x h).1⟩
  · rintro ⟨c, hc, he, hi, hx⟩
    obtain ⟨τ, h, h1⟩ := key.2 ⟨c, hc, he, fun x h => ⟨hx x h, fun e => (hi (e ▸ h)).elim⟩⟩
    exact ⟨τ, h1, (h i).2 rfl, fun x => (h x).1⟩

end Cascade.Matching
