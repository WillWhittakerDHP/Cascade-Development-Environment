import Cascade.Support
import CascadeMemory.Choice.Transversal.SupplyEnumeration
import CascadeMemory.Support.Relevance.ExponentiallyManySets
import CascadeMemory.Support.Transversals.ViolationFamily

/-!
# Enumerating supports over a listed background

When each of `n` unwanted situations violates just its own two premises, the supports are the `2 ^ n` sets that take one
premise from each pair (`isSupport_pairs_iff`, `ncard_supports_pairs`).  Two statements (`Wanted`) say that, from the
listed violation sets of the unwanted situations, the supports can be listed one after another in quasi-polynomial time
(`next_support_quasipolynomial`) and in polynomial time (`next_support_polynomial`) in the length of both lists.

`Cascade.Support.Transversals.next_support_quasipolynomial` is a search form of the theorem of Fredman and Khachiyan as
reported by SRC-0138 (arXiv cs/0204009v3, pp. 3-4): whether two monotone formulas are dual is decided in time
`n ^ o(log n)`, by the second of their two algorithms.  The bound asked for here, `k ^ O(log k)` in the length `k` of
the input, allows that time; the time `n ^ O(log² n)` of their first algorithm exceeds it.
`Cascade.Support.Transversals.next_support_polynomial` is the incremental form, one further support at a time, of the
question that SRC-0138 (p. 2) calls open: whether the dual can be computed in time polynomial in the combined size of
input and output.
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

section Pairs
variable {J : Type}

theorem viol_pairs (j : J) : viol (fun (p : J × Bool) j => p.1 ≠ j) Set.univ j = {(j, false), (j, true)} := by
  ext ⟨k, b⟩
  cases b <;> simp [viol]

theorem isSupport_pairs_iff {S : Set (J × Bool)} :
    IsSupport Set.univ (fun (p : J × Bool) j => p.1 ≠ j) (fun _ => ()) Set.univ Set.univ S ↔
      ∃ c : J → Bool, S = {p | p.2 = c p.1} := by
  have h (T : Set (J × Bool)) : Excludes Set.univ (fun (p : J × Bool) j => p.1 ≠ j) (fun _ => ()) Set.univ T ↔
      Relevance.Determines (Set.range Relevance.Limits.CoordinatePairs.member) (fun x => ∃ p, x p) T := by
    rw [Relevance.Limits.CoordinatePairs.determines_iff, excludes_iff_meets_viol _ _ _ _ (Set.subset_univ T)]
    simp [viol_pairs, Set.inter_nonempty, and_or_left, exists_or]
  rw [← Relevance.Limits.CoordinatePairs.minDet_iff]
  simp only [IsSupport, Relevance.MinDet, h, Set.subset_univ, true_and]

theorem ncard_supports_pairs [Fintype J] :
    {S | IsSupport Set.univ (fun (p : J × Bool) j => p.1 ≠ j) (fun _ => ()) Set.univ Set.univ S}.ncard =
      2 ^ Fintype.card J := by
  simp only [isSupport_pairs_iff, ← Relevance.Limits.CoordinatePairs.minDet_iff]
  exact Relevance.Limits.CoordinatePairs.ncard.2

end Pairs

/-- The number of premises in unary, then the listed violation sets and the sets listed so far, each after a mark. -/
def enumerationBits (x : Σ n : ℕ, List (Finset (Fin n)) × List (Finset (Fin n))) : List Bool :=
  List.replicate x.1 true ++ false :: (x.2.1.flatMap fun V => true :: Choice.Transversal.word V) ++
    false :: x.2.2.flatMap fun S => true :: Choice.Transversal.word S

/-- `Vs` are the violation sets of the unwanted situations, `L` the sets listed so far, and the output is a support not
in `L`, or empty when there is none.  The supports are the minimal transversals of `Vs`
(`isSupport_iff_minimal_transversal`); for these a bound of this form is due to M. L. Fredman and L. Khachiyan, *On the
complexity of dualization of monotone disjunctive normal forms*, J. Algorithms 21 (1996), 618-628. -/
def next_support_quasipolynomial : Wanted :=
  ⟨∃ (f : (Σ n : ℕ, List (Finset (Fin n)) × List (Finset (Fin n))) → List Bool) (c : ℕ)
    (M : Turing.TM2ComputableInTime enumerationBits id f), (∀ k, M.time k ≤ 2 ^ (c * (Nat.log 2 k + 1) ^ 2)) ∧
    ∀ (n : ℕ) (Vs L : List (Finset (Fin n))),
      let Supp (S : Finset (Fin n)) := IsSupport {V | V ∈ Vs} (fun p V => p ∉ V) (fun _ => ()) Set.univ Set.univ ↑S
      (f ⟨n, Vs, L⟩ = [] ∧ ∀ S, Supp S → S ∈ L) ∨
        ∃ S ∉ L, Supp S ∧ f ⟨n, Vs, L⟩ = true :: Choice.Transversal.word S⟩

def next_support_polynomial : Wanted :=
  ⟨∃ f : (Σ n : ℕ, List (Finset (Fin n)) × List (Finset (Fin n))) → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime enumerationBits id f) ∧
    ∀ (n : ℕ) (Vs L : List (Finset (Fin n))),
      let Supp (S : Finset (Fin n)) := IsSupport {V | V ∈ Vs} (fun p V => p ∉ V) (fun _ => ()) Set.univ Set.univ ↑S
      (f ⟨n, Vs, L⟩ = [] ∧ ∀ S, Supp S → S ∈ L) ∨
        ∃ S ∉ L, Supp S ∧ f ⟨n, Vs, L⟩ = true :: Choice.Transversal.word S⟩

end Cascade.Support.Transversals
