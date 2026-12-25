import CascadeMemory.Assembly.Ports.ContactReadings
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# What the pooled law of one-sided contacts determines

Finitely many contacts that settle together take the sum of their loads `contactLoad` (`pooled`).  Below, `a` is a
settlement such that no gap is below `a`; for `s ≥ a` a linear bearing is a contact with gap `a`.

* From each settlement on, up to the next gap, the pooled load rises with the total stiffness of the contacts engaged
  (`pooled_engaged`).
* Two families have the same pooled law for `s ≥ a` exactly when they have the same total stiffness at each gap
  (`pooled_eq_iff`), and exactly then at all settlements (`pooled_ext_iff`).  So contacts with one gap merge, and their
  single loads are not determined (`merged_loads_differ`); families of nonzero stiffnesses in which no gap is repeated
  have the same pooled law only if they have the same contacts (`range_eq_of_pooled_eq`).
* On a device that keeps `load + h * s` at a drive, two families settle alike at every drive exactly when their pooled
  laws agree (`settlements_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Finset

variable {K ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [Fintype κ]

/-- The load of all contacts at the settlement `s`. -/
def pooled (k g : ι → K) (s : K) : K := ∑ i, contactLoad (k i) (g i) s

variable {k g : ι → K} {k' g' : κ → K} {a r : K}

theorem pooled_engaged {s : K} (hr : r ≤ s) (h : ∀ i, g i ≤ r ∨ s ≤ g i) :
    pooled k g s = pooled k g r + (∑ i with g i ≤ r, k i) * (s - r) := by
  rw [pooled, pooled, sum_filter, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [contactLoad_of_le (hi.trans hr), contactLoad_of_le hi]
    ring
  · rw [contactLoad_of_ge ((h i).resolve_left hi), contactLoad_of_ge (not_le.1 hi).le, zero_mul, add_zero]

theorem exists_next_gap (g : ι → K) (r : K) : ∃ s, r < s ∧ ∀ i, g i ≤ r ∨ s ≤ g i := by
  by_cases h : (univ.filter fun i => r < g i).Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_min_image _ g h
    exact ⟨g i, (mem_filter.1 hi).2, fun j => (le_or_gt (g j) r).imp_right fun hj => hm j (by simp [hj])⟩
  · refine ⟨r + 1, lt_add_one r, fun j => .inl (not_lt.1 fun hj => h ⟨j, by simp [hj]⟩)⟩

private theorem stiffness_eq_zero (hg : ∀ i, a ≤ g i) (h : ∀ s, a ≤ s → pooled k g s = 0) (r : K) :
    ∑ i with g i = r, k i = 0 := by
  have cum (r : K) : ∑ i with g i ≤ r, k i = 0 := by
    rcases lt_or_ge r a with hr | hr
    · exact sum_eq_zero fun i hi => absurd ((mem_filter.1 hi).2.trans_lt hr) (hg i).not_gt
    · obtain ⟨s, hs, hsg⟩ := exists_next_gap g r
      have := pooled_engaged (k := k) hs.le hsg
      rw [h s (hr.trans hs.le), h r hr, zero_add] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (sub_pos.2 hs).ne'
  have below : ∑ i with g i < r, k i = 0 := by
    by_cases hn : (univ.filter fun i => g i < r).Nonempty
    · obtain ⟨j, hj, hm⟩ := exists_max_image _ g hn
      rw [← cum (g j)]
      refine sum_congr (filter_congr fun i _ => ⟨fun hi => hm i (by simp [hi]), fun hi => ?_⟩) fun _ _ => rfl
      exact hi.trans_lt (mem_filter.1 hj).2
    · rw [not_nonempty_iff_eq_empty.1 hn, sum_empty]
  have split : ∑ i with g i ≤ r, k i = ∑ i with g i < r, k i + ∑ i with g i = r, k i := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (g i) r with hi | hi | hi
    · simp [hi, hi.le, hi.ne]
    · simp [hi]
    · simp [hi.not_ge, hi.not_gt, hi.ne']
  rw [cum, below, zero_add] at split
  exact split.symm

omit [IsStrictOrderedRing K] in
private theorem pooled_eq_sum (k g : ι → K) {S : Finset K} (hS : ∀ i, g i ∈ S) (s : K) :
    pooled k g s = ∑ r ∈ S, contactLoad (∑ i with g i = r, k i) r s := by
  rw [pooled, ← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := g) fun i _ => hS i]
  refine sum_congr rfl fun r _ => ?_
  rw [contactLoad, sum_mul]
  exact sum_congr rfl fun i hi => by rw [contactLoad, (mem_filter.1 hi).2]

theorem pooled_eq_iff (hg : ∀ i, a ≤ g i) (hg' : ∀ j, a ≤ g' j) :
    (∀ s, a ≤ s → pooled k g s = pooled k' g' s) ↔ ∀ r, ∑ i with g i = r, k i = ∑ j with g' j = r, k' j := by
  constructor
  · intro h r
    have := stiffness_eq_zero (k := Sum.elim k fun j => -k' j) (g := Sum.elim g g') (a := a)
      (by rintro (i | j) <;> simp [hg, hg']) (fun s hs => by
        have := h s hs
        simp only [pooled, contactLoad] at this
        rw [pooled, Fintype.sum_sum_type]
        simp [contactLoad, this]) r
    rw [sum_filter, Fintype.sum_sum_type] at this
    replace this : ∑ i, (if g i = r then k i else 0) + ∑ j, (if g' j = r then -k' j else 0) = 0 := this
    have e : ∑ j, (if g' j = r then -k' j else 0) = -∑ j, if g' j = r then k' j else 0 := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    rw [sum_filter, sum_filter]
    linear_combination this
  · intro h s _
    classical
    have h1 (i : ι) : g i ∈ univ.image g ∪ univ.image g' := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have h2 (j : κ) : g' j ∈ univ.image g ∪ univ.image g' := mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    rw [pooled_eq_sum k g h1, pooled_eq_sum k' g' h2]
    exact sum_congr rfl fun r _ => by rw [h r]

theorem pooled_ext_iff : pooled k g = pooled k' g' ↔ ∀ r, ∑ i with g i = r, k i = ∑ j with g' j = r, k' j := by
  obtain ⟨m, hm⟩ := ((Set.finite_range g).union (Set.finite_range g')).bddBelow
  have h1 i : m ≤ g i := hm (.inl ⟨i, rfl⟩)
  have h2 j : m ≤ g' j := hm (.inr ⟨j, rfl⟩)
  refine ⟨fun h => (pooled_eq_iff h1 h2).1 fun s _ => congrFun h s, fun h => funext fun s => ?_⟩
  exact (pooled_eq_iff (fun i => (min_le_left m s).trans (h1 i)) fun j => (min_le_left m s).trans (h2 j)).2 h s
    (min_le_right m s)

omit [IsStrictOrderedRing K] in
private theorem range_subset (hi : g.Injective) (hi' : g'.Injective) (hk : ∀ i, k i ≠ 0)
    (h : ∀ r, ∑ i with g i = r, k i = ∑ j with g' j = r, k' j) :
    Set.range (fun i => (k i, g i)) ⊆ Set.range fun j => (k' j, g' j) := by
  rintro _ ⟨i, rfl⟩
  have h1 : ∑ i' with g i' = g i, k i' = k i := by
    rw [sum_eq_single i (fun j hj hne => absurd (hi (mem_filter.1 hj).2) hne) (by simp)]
  have h2 := (h (g i)).symm.trans h1
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (h2.trans_ne (hk i))
  have hj := (mem_filter.1 hj).2
  refine ⟨j, Prod.ext ?_ hj⟩
  rwa [sum_eq_single j (fun l hl hne => absurd (hi' ((mem_filter.1 hl).2.trans hj.symm)) hne) (by simp [hj])] at h2

theorem range_eq_of_pooled_eq (hg : ∀ i, a ≤ g i) (hg' : ∀ j, a ≤ g' j) (hi : g.Injective) (hi' : g'.Injective)
    (hk : ∀ i, k i ≠ 0) (hk' : ∀ j, k' j ≠ 0) (h : ∀ s, a ≤ s → pooled k g s = pooled k' g' s) :
    Set.range (fun i => (k i, g i)) = Set.range fun j => (k' j, g' j) := by
  have h := (pooled_eq_iff hg hg').1 h
  exact (range_subset hi hi' hk h).antisymm (range_subset hi' hi hk' fun r => (h r).symm)

theorem merged_loads_differ {s : K} (hs : a < s) :
    ∃ k k' : Fin 2 → K, (∀ i, 0 < k i ∧ 0 < k' i) ∧ pooled k (fun _ => a) = pooled k' (fun _ => a) ∧
      contactLoad (k 0) a s ≠ contactLoad (k' 0) a s := by
  refine ⟨![1, 2], ![2, 1], by simp [Fin.forall_fin_two], funext fun s => ?_, fun H => ?_⟩
  · simp only [pooled, contactLoad, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [contactLoad_of_le hs.le, contactLoad_of_le hs.le] at H
    have := mul_right_cancel₀ (sub_pos.2 hs).ne' H
    simp at this

theorem settlements_eq_iff (hg : ∀ i, a ≤ g i) (hg' : ∀ j, a ≤ g' j) (h : K) :
    (∀ u s, a ≤ s → (pooled k g s + h * s = u ↔ pooled k' g' s + h * s = u)) ↔
      ∀ r, ∑ i with g i = r, k i = ∑ j with g' j = r, k' j := by
  rw [← pooled_eq_iff hg hg']
  exact ⟨fun H s hs => (add_right_cancel ((H _ s hs).1 rfl)).symm, fun H u s hs => by rw [H s hs]⟩

end Cascade.Assembly.Ports
