import Mathlib

/-!
# No distributive encoding of identifications on a carrier with three handles

For any type `α` with three distinct elements, there is no injective map from
the equivalence relations on `α` (Mathlib's `Setoid α`, whose `⊓` is common refinement and whose `⊔` is the
equivalence closure of the union, `Setoid.sup_eq_eqvGen`) into a distributive lattice that carries
`⊔` to `⊔` and `⊓` to `⊓` (`no_distributive_encoding`): three pair identifications violate distributivity
(`not_distrib`).  With `⊔` alone there are such maps (`FaithfulEncodings.exists_merge_encoding`).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Language.Identifications.DistributiveEncoding

variable {α : Type*}

/-- The identification of exactly the pair `a, b`. -/
def pairSetoid (a b : α) : Setoid α where
  r x y := x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  iseqv := ⟨fun _ => Or.inl rfl, fun {x y} h => by aesop, fun {x y z} h1 h2 => by aesop⟩

theorem pair_rel (a b : α) : (pairSetoid a b) a b := Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem pair_inf_le_diag {a b c d : α}
    (h : ∀ x y, (x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (x = y ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c)) → x = y) :
    pairSetoid a b ⊓ pairSetoid c d ≤ ⊥ := by
  intro x y hxy
  rw [Setoid.inf_iff_and] at hxy
  exact h x y hxy.1 hxy.2

theorem not_distrib {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    pairSetoid a b ⊓ (pairSetoid b c ⊔ pairSetoid a c) ≠
      (pairSetoid a b ⊓ pairSetoid b c) ⊔ (pairSetoid a b ⊓ pairSetoid a c) := by
  intro h
  have hl : (pairSetoid a b ⊓ (pairSetoid b c ⊔ pairSetoid a c)) a b := by
    rw [Setoid.inf_iff_and]
    refine ⟨pair_rel a b, ?_⟩
    have h1 : (pairSetoid b c ⊔ pairSetoid a c) b c :=
      (le_sup_left : pairSetoid b c ≤ _) (pair_rel b c)
    have h2 : (pairSetoid b c ⊔ pairSetoid a c) a c :=
      (le_sup_right : pairSetoid a c ≤ _) (pair_rel a c)
    exact Setoid.trans' _ h2 (Setoid.symm' _ h1)
  rw [h] at hl
  have hbot1 : pairSetoid a b ⊓ pairSetoid b c ≤ ⊥ :=
    pair_inf_le_diag (fun x y h1 h2 => by aesop)
  have hbot2 : pairSetoid a b ⊓ pairSetoid a c ≤ ⊥ :=
    pair_inf_le_diag (fun x y h1 h2 => by aesop)
  have hsup := sup_le hbot1 hbot2
  have : a = b := hsup hl
  exact hab this

theorem no_distributive_encoding {D : Type*} [DistribLattice D] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (φ : Setoid α → D) (hinj : Function.Injective φ)
    (hjoin : ∀ r s, φ (r ⊔ s) = φ r ⊔ φ s) (hmeet : ∀ r s, φ (r ⊓ s) = φ r ⊓ φ s) : False := by
  apply not_distrib hab hbc hac
  apply hinj
  rw [hmeet, hjoin, hjoin, hmeet, hmeet, inf_sup_left]

end Cascade.Language.Identifications.DistributiveEncoding
