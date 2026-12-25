import CascadeMemory.Form.Glue.Windows.AcyclicWindows
import Mathlib.Data.Set.Semiring

/-!
# Weights that are sets

Transportation (`Transports`) holds for weights in a commutative monoid with a commutative operation `m` that
distributes over the sum, sends `0` to `0` and satisfies `m a (a + b) = a` (`transports_of_meet`): the table with
entries `m (b i) (c j)` has the prescribed margins.  Sets with union as sum and intersection as `m` are such weights
(`transports_setSemiring`).  So finitely supported families of sets of labels, given one for each window and agreeing
in pairs, always have a common source iff the windows can be put in an order with running intersection
(`weightsGlue_setSemiring_univ_iff`).  With one label these are finite sets of local readings.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.AcyclicWindows

open JoinDependency WeightedReports

theorem transports_of_meet {M : Type} [AddCommMonoid M] (m : M → M → M) (hc : ∀ a b, m a b = m b a)
    (h0 : ∀ a, m a 0 = 0) (hd : ∀ a b c, m a (b + c) = m a b + m a c) (ha : ∀ a b, m a (a + b) = a) :
    Transports M := by
  intro p q b c e
  have hs (n : ℕ) (a : M) (f : Fin n → M) : m a (∑ i, f i) = ∑ i, m a (f i) :=
    map_sum ({ toFun := m a, map_zero' := h0 a, map_add' := hd a } : M →+ M) f _
  have hb (n : ℕ) (f : Fin n → M) (i : Fin n) : m (f i) (∑ j, f j) = f i := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
    exact ha _ _
  refine ⟨fun i j => m (b i) (c j), fun i => ?_, fun j => ?_⟩
  · rw [← hs, ← e, hb]
  · simp only [hc _ (c j)]
    rw [← hs, e, hb]

theorem transports_setSemiring (α : Type) : Transports (SetSemiring α) := by
  refine transports_of_meet (fun a b => SetSemiring.ofSet (SetSemiring.toSet a ∩ SetSemiring.toSet b)) ?_ ?_ ?_ ?_
  · intro a b
    simp [Set.inter_comm]
  · exact fun a => congrArg SetSemiring.ofSet (Set.inter_empty _)
  · exact fun a b c => congrArg SetSemiring.ofSet (Set.inter_union_distrib_left _ _ _)
  · exact fun a b => congrArg SetSemiring.ofSet (Set.inter_eq_left.2 Set.subset_union_left)

theorem weightsGlue_setSemiring_univ_iff {α P ι : Type} {V : P → Type} {U : ι → Set P} [Nonempty α] [Finite ι]
    [∀ p, Nontrivial (V p)] : WeightsGlue (V := V) (SetSemiring α) Set.univ U ↔
      ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  have : Nontrivial (SetSemiring α) := ⟨⟨SetSemiring.ofSet (∅ : Set α), SetSemiring.ofSet (Set.univ : Set α),
    fun h => Set.empty_ne_univ (congrArg SetSemiring.toSet h)⟩⟩
  have : Subsingleton (AddUnits (SetSemiring α)) := ⟨fun a b => by
    have h : ∀ u : AddUnits (SetSemiring α), (u : SetSemiring α) = 0 := fun u => congrArg SetSemiring.ofSet
      (Set.eq_empty_of_subset Set.subset_union_left (congrArg SetSemiring.toSet u.val_neg))
    exact AddUnits.ext ((h a).trans (h b).symm)⟩
  exact weightsGlue_univ_iff_of_transports (transports_setSemiring α)

end Cascade.Form.Glue.Windows.AcyclicWindows
