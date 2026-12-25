import CascadeMemory.Organization.Occurrence.SpanMultiplicity
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Matchings and equitable classes

Members on both sides are put into classes so that how many partners a member has in a class depends only on its own
class.  Then whether the relation contains a matching depends only on the sizes of the classes and on which pairs of
classes have a related pair: it does iff the sizes can be split over those pairs, in fractions (`matching_iff_split`).
So two relations with such classes of the same sizes and the same related pairs of classes agree on the matching lift
(`matching_congr_classes`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift

open Finset

variable {U V I J : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

open Classical in
/-- How many partners a member has in a class of the other side depends only on its own class. -/
def Equitable (R : U → V → Prop) (c : U → I) (d : V → J) : Prop :=
  (∀ u u', c u = c u' → ∀ j, #{v | d v = j ∧ R u v} = #{v | d v = j ∧ R u' v}) ∧
    ∀ v v', d v = d v' → ∀ i, #{u | c u = i ∧ R u v} = #{u | c u = i ∧ R u v'}

theorem matching_of_weights {R : U → V → Prop} {w : U → V → ℚ} (h0 : ∀ u v, 0 ≤ w u v)
    (hR : ∀ u v, w u v ≠ 0 → R u v) (hr : ∀ u, ∑ v, w u v = 1) (hc : ∀ v, ∑ u, w u v = 1) :
    ∃ f : U ≃ V, ∀ u, R u (f u) := by
  classical
  have hall : ∀ s : Finset U, #s ≤ #(s.biUnion fun u => {v | R u v}) := fun s => by
    have : (#s : ℚ) ≤ #(s.biUnion fun u => {v | R u v}) := calc
      (#s : ℚ) = ∑ u ∈ s, ∑ v ∈ s.biUnion (fun u => {v | R u v}), w u v := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        refine sum_congr rfl fun u hu => ?_
        rw [sum_subset (subset_univ _) fun v _ hv => ?_, hr, Nat.cast_one]
        by_contra hn
        exact hv (mem_biUnion.2 ⟨u, hu, by simpa using hR u v hn⟩)
      _ ≤ ∑ v ∈ s.biUnion (fun u => {v | R u v}), 1 := by
        rw [sum_comm]
        exact sum_le_sum fun v _ => (sum_le_univ_sum_of_nonneg fun u => h0 u v).trans_eq (hc v)
      _ = _ := by simp
    exact_mod_cast this
  obtain ⟨f, hf, hfR⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hcard : Fintype.card U = Fintype.card V := by
    have : ∑ u, ∑ v, w u v = ∑ v, ∑ u, w u v := sum_comm
    simp only [hr, hc, sum_const, card_univ, nsmul_one] at this
    exact_mod_cast this
  exact ⟨.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩), fun u => by simpa using hfR u⟩

theorem matching_iff_split {R : U → V → Prop} {c : U → I} {d : V → J} (h : Equitable R c d) :
    Organization.Lift.Matching R Set.univ Set.univ ↔ ∃ x : I → J → ℚ, (∀ i j, 0 ≤ x i j) ∧
      (∀ i j, x i j ≠ 0 → ∃ u v, c u = i ∧ d v = j ∧ R u v) ∧
        (∀ i, ∑ j, x i j = #{u | c u = i}) ∧ ∀ j, ∑ i, x i j = #{v | d v = j} := by
  classical
  rw [Occurrence.SpanMultiplicity.matching_univ_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i j => #{u | c u = i ∧ d (f u) = j}, fun _ _ => Nat.cast_nonneg _, fun i j hn => ?_, fun i => ?_,
      fun j => ?_⟩
    · obtain ⟨u, hu⟩ := card_ne_zero.1 (Nat.cast_ne_zero.1 hn)
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨u, f u, hu.1, hu.2, hf u⟩
    · rw [card_eq_sum_card_fiberwise (f := fun u => d (f u)) (t := univ) (by simp)]
      simp [filter_filter]
    · rw [← card_map f.toEmbedding (s := {u | d (f u) = j}) |>.symm.trans (congrArg card ?_),
        card_eq_sum_card_fiberwise (f := c) (t := univ) (by simp)]
      · simp [filter_filter, and_comm]
      · ext v; simp
  · rintro ⟨x, h0, hx, hr, hc⟩
    have pos {α : Type} [Fintype α] {P : α → Prop} [DecidablePred P] {a : α} (h : P a) : (#{a | P a} : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa⟩)
    have hpq (u : U) (v : V) : (#{u' | c u' = c u} * #{v' | d v' = d v ∧ R u v'} : ℚ) =
        #{v' | d v' = d v} * #{u' | c u' = c u ∧ R u' v} := by
      have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := {u' | c u' = c u}) (t := {v' | d v' = d v}) R
      simp only [bipartiteAbove, bipartiteBelow, filter_filter] at e
      rw [sum_congr rfl fun u' hu' => h.1 u' u (by simpa using hu') (d v),
        sum_congr rfl fun v' hv' => h.2 v' v (by simpa using hv') (c u)] at e
      simp only [sum_const, smul_eq_mul] at e
      exact_mod_cast e
    refine matching_of_weights
      (w := fun u v => if R u v then x (c u) (d v) / (#{u' | c u' = c u} * #{v' | d v' = d v ∧ R u v'}) else 0)
      (fun u v => ?_) (fun u v hn => by by_contra hR; simp [hR] at hn) (fun u => ?_) fun v => ?_
    · have := h0 (c u) (d v)
      split_ifs <;> positivity
    · refine (sum_fiberwise univ d _).symm.trans ((sum_congr rfl fun j _ => ?_).trans
        ((sum_div univ (x (c u)) _).symm.trans (by rw [hr]; exact div_self (pos rfl))))
      rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], ← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      by_cases hn : x (c u) j = 0
      · simp [hn]
      obtain ⟨u', v, hu, hv, hR⟩ := hx _ _ hn
      have h1 : (#{v' | d v' = j ∧ R u v'} : ℚ) ≠ 0 := by rw [← h.1 u' u hu j]; exact pos ⟨hv, hR⟩
      field_simp
    · refine (sum_fiberwise univ c _).symm.trans ((sum_congr rfl fun i _ => ?_).trans
        ((sum_div univ (x · (d v)) _).symm.trans (by rw [hc]; exact div_self (pos rfl))))
      rw [sum_congr rfl fun u hu => by rw [hpq, (mem_filter.1 hu).2], ← sum_filter, filter_filter, sum_const,
        nsmul_eq_mul]
      by_cases hn : x i (d v) = 0
      · simp [hn]
      obtain ⟨u, v', hu, hv, hR⟩ := hx _ _ hn
      have h1 : (#{u' | c u' = i ∧ R u' v} : ℚ) ≠ 0 := by rw [← h.2 v' v hv i]; exact pos ⟨hu, hR⟩
      field_simp

theorem matching_congr_classes {U' V' : Type} [Fintype U'] [Fintype V'] {R : U → V → Prop} {R' : U' → V' → Prop}
    {c : U → I} {d : V → J} {c' : U' → I} {d' : V' → J} (h : Equitable R c d) (h' : Equitable R' c' d')
    (hc : ∀ i, #{u | c u = i} = #{u | c' u = i}) (hd : ∀ j, #{v | d v = j} = #{v | d' v = j})
    (hR : ∀ i j, (∃ u v, c u = i ∧ d v = j ∧ R u v) ↔ ∃ u v, c' u = i ∧ d' v = j ∧ R' u v) :
    Organization.Lift.Matching R Set.univ Set.univ ↔ Organization.Lift.Matching R' Set.univ Set.univ := by
  simp only [matching_iff_split h, matching_iff_split h', hc, hd, hR]

end Cascade.Organization.Lift
