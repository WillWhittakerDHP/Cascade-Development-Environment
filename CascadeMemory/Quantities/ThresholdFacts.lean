import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Named threshold facts

A measurement `f x` compared with a stipulated threshold gives a named fact `t ≤ f x` (or `t < f x`) about `x`. Finitely
many facts whose extents `U i` are nested are realised together exactly in the patterns that obey the chain law and
whose cell is inhabited (`nested_realised_iff`). The cell of a pattern lies inside the last extent that holds and
outside the first that fails. For finitely many strictly increasing thresholds with a value below them all, every
pattern that obeys the chain law is realised (`thresholds_realised_iff`).

A comparison of two positive readings with a stipulated positive proportion is a new fact about the pair: finitely many
thresholds on the separate readings determine neither it nor the ratio (`ratio_not_from_thresholds`).
-/

set_option autoImplicit false

namespace Cascade.Quantities

theorem nested_realised_iff {ι X : Type*} [LinearOrder ι] [Finite ι] {U : ι → Set X} (hU : Antitone U) (b : ι → Prop) :
    (∃ x, ∀ i, x ∈ U i ↔ b i) ↔ Antitone b ∧
      ∃ x, (∀ i, IsGreatest {i | b i} i → x ∈ U i) ∧ ∀ i, IsLeast {i | ¬ b i} i → x ∉ U i := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i j hij hj => (hx i).1 (hU hij ((hx j).2 hj)), x, fun i hi => (hx i).2 hi.1,
      fun i hi h => hi.1 ((hx i).1 h)⟩
  · rintro ⟨-, x, hin, hout⟩
    refine ⟨x, fun i => ⟨fun hx => by_contra fun hi => ?_, fun hi => ?_⟩⟩
    · obtain ⟨m, hm, hle⟩ := Set.exists_min_image {i | ¬ b i} id (Set.toFinite _) ⟨i, hi⟩
      exact hout m ⟨hm, hle⟩ (hU (hle i hi) hx)
    · obtain ⟨m, hm, hle⟩ := Set.exists_max_image {i | b i} id (Set.toFinite _) ⟨i, hi⟩
      exact hU (hle i hi) (hin m ⟨hm, hle⟩)

theorem thresholds_realised_iff {ι V : Type*} [LinearOrder ι] [Finite ι] [LinearOrder V] {t : ι → V} (ht : StrictMono t)
    {x₀ : V} (h₀ : ∀ i, x₀ < t i) (b : ι → Prop) : (∃ x, ∀ i, t i ≤ x ↔ b i) ↔ Antitone b := by
  refine (nested_realised_iff (U := fun i => Set.Ici (t i)) (fun i j h => Set.Ici_subset_Ici.2 (ht.monotone h)) b).trans
    (and_iff_left_of_imp fun hb => ?_)
  by_cases hne : {i | b i}.Nonempty
  · obtain ⟨m, hm, hle⟩ := Set.exists_max_image {i | b i} id (Set.toFinite _) hne
    exact ⟨t m, fun i hi => ht.monotone (hle i hi.1),
      fun i hi => not_le.2 (ht (not_le.1 fun h => hi.1 (hb h hm)))⟩
  · exact ⟨x₀, fun i hi => (hne ⟨i, hi.1⟩).elim, fun i _ => not_le.2 (h₀ i)⟩

theorem ratio_not_from_thresholds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (S : Finset K) {c : K}
    (hc : 0 < c) : ∃ x x' y : K, 0 < x' ∧ 0 < y ∧ (∀ s ∈ S, s < x ∧ s < x' ∧ s < y) ∧ x = c * y ∧ x' < c * y := by
  obtain ⟨M, hM⟩ := (insert 0 S).exists_le
  have h0 := hM 0 (Finset.mem_insert_self _ _)
  have hx : c * ((M + 1) * (1 + 1 / c)) = (M + 1) * (c + 1) := by field_simp
  have h1 : M + 1 < (M + 1) * (c + 1) := by nlinarith
  have h2 : M + 1 < (M + 1) * (1 + 1 / c) := by have := one_div_pos.2 hc; nlinarith
  refine ⟨_, M + 1, (M + 1) * (1 + 1 / c), by linarith, by linarith, fun s hs => ?_, rfl, hx ▸ h1⟩
  have := hM s (Finset.mem_insert_of_mem hs)
  exact ⟨by rw [hx]; linarith, by linarith, by linarith⟩

end Cascade.Quantities
