import Cascade.Relational
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Middle exchange for relations with values in an ordered semiring

A relation with values in an ordered semiring is a matrix, and composition is the matrix product.  Middle exchange then
says that a chain of two values whose middles agree only in a shared property is below the composite.  In a
canonically ordered semiring where a sum of two values is always one of them, a chain is sound exactly when a single
middle carries it (`chain_le_iff_exists`); over the natural numbers it can be sound with no such middle
(`sound_chain_without_carrier`).  For relations written as 0/1 matrices of natural numbers, middle exchange is
`Cascade.Relational.MiddleExchange` (`valuedExchange_indicator_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift

variable {α μ γ ν K : Type} [Fintype μ]

/-- **Middle exchange for `K`-valued relations**: every chain through two middles with the same value of `h` is below
the composite. -/
def ValuedExchange [Semiring K] [LE K] (R : Matrix α μ K) (h : μ → ν) (S : Matrix μ γ K) : Prop :=
  ∀ a c m m', h m = h m' → R a m * S m' c ≤ (R * S) a c

open Classical in
theorem valuedExchange_indicator_iff {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} :
    ValuedExchange (K := ℕ) (.of fun a m => if R a m then 1 else 0) h (.of fun m c => if S m c then 1 else 0) ↔
      Relational.MiddleExchange R h S := by
  have pos (a : α) (c : γ) : 1 ≤ (Matrix.of (fun a m => if R a m then 1 else 0) *
      Matrix.of (fun m c => if S m c then 1 else 0) : Matrix α γ ℕ) a c ↔ Relational.comp R S a c := by
    simp [Matrix.mul_apply, Nat.one_le_iff_ne_zero, Relational.comp, and_comm]
  refine ⟨fun H a c ⟨_, ⟨m, hR, rfl⟩, m', hm, hS⟩ => (pos a c).1 (by simpa [hR, hS] using H a c m m' hm.symm),
    fun H a c m m' hm => ?_⟩
  by_cases hR : R a m <;> by_cases hS : S m' c <;> simp only [Matrix.of_apply, hR, hS, if_true, if_false, mul_zero,
    Nat.zero_le, mul_one]
  exact (pos a c).2 (H a c ⟨_, ⟨m, hR, rfl⟩, m', hm.symm, hS⟩)

theorem chain_le_iff_exists [Semiring K] [PartialOrder K] [CanonicallyOrderedAdd K] [IsOrderedAddMonoid K]
    (hK : ∀ x y : K, x + y = x ∨ x + y = y) {R : Matrix α μ K} {S : Matrix μ γ K} {a : α} {c : γ} {m m' : μ} :
    R a m * S m' c ≤ (R * S) a c ↔ ∃ n, R a m * S m' c ≤ R a n * S n c := by
  classical
  rw [Matrix.mul_apply]
  refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.trans
    (Finset.single_le_sum_of_canonicallyOrdered (f := fun n => R a n * S n c) (Finset.mem_univ n))⟩
  suffices ∀ s : Finset μ, s.Nonempty → ∃ n ∈ s, ∑ j ∈ s, R a j * S j c = R a n * S n c by
    obtain ⟨n, -, hn⟩ := this _ ⟨m, Finset.mem_univ m⟩
    exact ⟨n, hn ▸ h⟩
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨i, by simp⟩
  | cons i s hi _ ih =>
    obtain ⟨n, hn, e⟩ := ih
    rw [Finset.sum_cons, e]
    exact (hK _ _).elim (fun h => ⟨i, by simp, h⟩) fun h => ⟨n, by simp [hn], h⟩

theorem sound_chain_without_carrier : let R : Matrix Unit (Fin 2) ℕ := fun _ => ![2, 1]
    let S : Matrix (Fin 2) Unit ℕ := fun m _ => ![1, 2] m
    ValuedExchange R (fun _ => ()) S ∧ ∀ n, R () n * S n () < R () 0 * S 1 () := by
  unfold ValuedExchange; decide

end Cascade.Organization.Lift
