import CascadeMemory.Histories.RunGrouping.Runs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Total on-time and the number of further runs

`A` is a set of runs, such as the runs met, and `μ` a measure on the times, such as length or, in slots, counting.  If
each of finitely many further runs measures at least `m`, then `m` times their number, added to the measure of the runs
in `A`, is at most the on-time (`card_mul_add_extent_le`).  In slots with finite on-time, some run is not in `A` exactly
when the on-time exceeds the extent of `A` (`exists_other_run_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set MeasureTheory

theorem sUnion_runs {T : Type*} [LinearOrder T] (U : Set T) : ⋃₀ runs U = U :=
  Subset.antisymm (sUnion_subset (by rintro _ ⟨x, -, rfl⟩; exact ordConnectedComponent_subset))
    fun x hx => ⟨_, ⟨x, hx, rfl⟩, self_mem_ordConnectedComponent.2 hx⟩

theorem pairwiseDisjoint_runs {T : Type*} [LinearOrder T] (U : Set T) : (runs U).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
  exact disjoint_left.2 fun z hx hy => h ((ordConnectedComponent_eq hx).trans (ordConnectedComponent_eq hy).symm)

theorem card_mul_add_extent_le {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] (μ : Measure T) {U : Set T} {A : Set (Set T)}
    (hA : A ⊆ runs U) {F : Finset (Set T)} (hF : ↑F ⊆ runs U \ A) {m : ENNReal} (hm : ∀ r ∈ F, m ≤ μ r) :
    F.card * m + μ (⋃₀ A) ≤ μ U := by
  have hd := pairwiseDisjoint_runs U
  have hms : ∀ r ∈ F, MeasurableSet r := fun r hr => by
    obtain ⟨⟨x, -, rfl⟩, -⟩ := hF hr
    exact (inferInstance : OrdConnected (U.ordConnectedComponent x)).measurableSet
  have hdj : Disjoint (⋃ r ∈ F, r) (⋃₀ A) := by
    simp only [disjoint_iUnion_left, disjoint_sUnion_right]
    exact fun s hs r hr => hd (hF hr).1 (hA hs) fun e => (hF hr).2 ((e : r = s) ▸ hs)
  calc F.card * m + μ (⋃₀ A) ≤ ∑ r ∈ F, μ r + μ (⋃₀ A) := by
        gcongr; simpa using Finset.card_nsmul_le_sum F _ m hm
    _ = μ ((⋃ r ∈ F, r) ∪ ⋃₀ A) := by
        rw [measure_union' hdj (F.measurableSet_biUnion hms)]
        exact congrArg (· + _)
          (measure_biUnion_finset (f := id) (fun r hr s hs h => hd (hF hr).1 (hF hs).1 h) hms).symm
    _ ≤ μ U := measure_mono <| union_subset
        (iUnion₂_subset fun r hr => (subset_sUnion_of_mem (hF hr).1).trans (sUnion_runs U).subset)
        ((sUnion_subset_sUnion hA).trans (sUnion_runs U).subset)

theorem exists_other_run_iff {T : Type*} [LinearOrder T] {U : Set T} (hU : U.Finite) {A : Set (Set T)}
    (hA : A ⊆ runs U) : (runs U \ A).Nonempty ↔ (⋃₀ A).ncard < U.ncard := by
  have hs : ⋃₀ A ⊆ U := (sUnion_subset_sUnion hA).trans (sUnion_runs U).subset
  constructor
  · rintro ⟨r, hr, hrA⟩
    obtain ⟨x, hx, rfl⟩ := hr
    refine ncard_lt_ncard ⟨hs, fun h => ?_⟩ hU
    obtain ⟨s, hsA, hxs⟩ := h hx
    have := (pairwiseDisjoint_runs U).elim_set (hA hsA) ⟨x, hx, rfl⟩ x hxs (self_mem_ordConnectedComponent.2 hx)
    exact hrA (this ▸ hsA)
  · intro h
    by_contra hn
    rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hn
    rw [← subset_antisymm hn hA, sUnion_runs] at h
    exact lt_irrefl _ h

end Cascade.Histories.RunGrouping
