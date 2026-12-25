import CascadeMemory.Observation.Recovery.UniversalInputs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A rank condition at every state and recovery on the whole family

A constant real state is read through `h`.  The observability rank condition at a state is that `h` has a derivative
there that is not zero.

* On states without a gap between them the condition at each state suffices for exact recovery
  (`resolves_of_hasDerivAt`), by Rolle's theorem.
* With a gap it does not: the square satisfies it at every state but `0`, recovers the state near each of them, and does
  not tell `1` from `-1` (`square_rank_not_resolves`).

In any finite dimension the condition gives recovery near each state (`exists_nhds_resolves_of_injective`).  What a
family of real states must supply besides is that it has no gap.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

open Topology

theorem resolves_of_hasDerivAt {S : Set ℝ} (hS : S.OrdConnected) {h h' : ℝ → ℝ}
    (hd : ∀ x ∈ S, HasDerivAt h (h' x) x) (h0 : ∀ x ∈ S, h' x ≠ 0) : Resolves S h id := by
  have key {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (e : h x = h y) : ¬ x < y := fun l => by
    have sub : Set.Icc x y ⊆ S := hS.out hx hy
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_zero l
      (fun z hz => (hd z (sub hz)).continuousAt.continuousWithinAt) e
      fun z hz => hd z (sub (Set.Ioo_subset_Icc_self hz))
    exact h0 c (sub (Set.Ioo_subset_Icc_self hc)) e
  exact fun x hx y hy e => le_antisymm (not_lt.1 (key hy hx e.symm)) (not_lt.1 (key hx hy e))

theorem square_rank_not_resolves :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x ∧ 2 * x ≠ 0 ∧
      ∃ U ∈ 𝓝 x, Resolves U (fun x : ℝ => x ^ 2) id) ∧
      ¬ Resolves {x : ℝ | x ≠ 0} (fun x => x ^ 2) fun x => decide (0 < x) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  refine ⟨fun x hx => ⟨hd x, mul_ne_zero two_ne_zero hx, ?_⟩, fun h => ?_⟩
  · rcases lt_or_gt_of_ne hx with l | l
    · exact ⟨Set.Iio 0, Iio_mem_nhds l, resolves_of_hasDerivAt Set.ordConnected_Iio (fun y _ => hd y)
        fun y hy => mul_ne_zero two_ne_zero (ne_of_lt hy)⟩
    · exact ⟨Set.Ioi 0, Ioi_mem_nhds l, resolves_of_hasDerivAt Set.ordConnected_Ioi (fun y _ => hd y)
        fun y hy => mul_ne_zero two_ne_zero (ne_of_gt hy)⟩
  · have := h 1 one_ne_zero (-1) (neg_ne_zero.2 one_ne_zero) (by norm_num)
    norm_num at this

end Cascade.Observation.Recovery
