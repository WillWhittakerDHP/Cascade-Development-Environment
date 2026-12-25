import CascadeMemory.MinimalFailure.Fit.Attainment
import CascadeMemory.MinimalFailure.Fit.RateLines

/-!
# Line constraints with and without repeated lines

Lines in the plane of rate and offset have witness size 3, repeated or not (`lines_helly`), so by
`card_le_card_mul_helly` minimal failures under `m` hypotheses have at most `3m` rounds.  When the lines of each
hypothesis are pairwise distinct the bound is `max 3 m` (`lines_minFail_card_le`), and over an infinite field it is
attained for every `m ≥ 1` (`lines_sharp`).

With repeated lines `m + 1` rounds can form a minimal failure over any field, for every `m ≥ 1`
(`lines_repeated_minFail`), and for `m = 2` four can over the rationals (`rateDup_exceeds`).  There are never more than
`max 4 (m + 1)` rounds (`lines_repeated_minFail_card_le`), so `3m` is not attained for any `m ≥ 2`, and for `m ≥ 3` the
exact value is `m + 1`.  Among five or more rounds a hypothesis has at most two critical ones
(`lines_crit_card_le_two`), and when it has two or more, all its other lines coincide (`lines_eq_off_crit`).
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

variable {ι P K : Type*} [Field K]

theorem lines_helly [DecidableEq ι] (a : ι → P → K) (b : ι → K) (p : P) : HellyWitness (lineC a b) p 3 := by
  intro S hS
  by_contra! h
  obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
  · exact hS ⟨0, by simp⟩
  have h3 : ∀ j ∈ S, ∀ k ∈ S, PFits (lineC a b) p {i, j, k} := fun j hj k hk =>
    h _ (by simp [insert_subset_iff, hi, hj, hk]) card_le_three
  by_cases hd : ∀ j ∈ S, a j p = a i p
  · obtain ⟨x, hx⟩ := h3 i hi i hi
    refine hS ⟨x, fun j hj => ?_⟩
    obtain ⟨y, hy⟩ := h3 j hj j hj
    have hxi := hx i (by simp); have hyi := hy i (by simp); have hyj := hy j (by simp)
    simp only [lineC, Set.mem_setOf_eq, hd j hj] at *
    linear_combination hxi - hyi + hyj
  · push Not at hd
    obtain ⟨j, hj, hd⟩ := hd
    obtain ⟨x, hx⟩ := h3 j hj j hj
    refine hS ⟨x, fun k hk => ?_⟩
    obtain ⟨y, hy⟩ := h3 j hj k hk
    have hxi := hx i (by simp); have hxj := hx j (by simp)
    have hyi := hy i (by simp); have hyj := hy j (by simp)
    simp only [lineC, Set.mem_setOf_eq] at hxi hxj hyi hyj
    have h1 : x.1 = y.1 := mul_right_cancel₀ (sub_ne_zero.2 hd) (by linear_combination hxj - hxi - hyj + hyi)
    have : x = y := Prod.ext h1 (by rw [hxi, hyi, h1])
    exact this ▸ hy k (by simp)

theorem lines_sharp [Infinite K] {m : ℕ} (hm : 1 ≤ m) :
    ∃ (a : Fin (max 3 m) → Fin m → K) (b : Fin (max 3 m) → K), b.Injective ∧ MinFail (lineC a b) univ := by
  -- Under `p` every round but `p` passes through `(1, 0)`.
  let e := Infinite.natEmbedding K
  have he {i j : ℕ} (h : i ≠ j) : e i - e j ≠ 0 := sub_ne_zero.2 (e.injective.ne h)
  refine ⟨fun i p => if i.1 = p then e 0 else e (i + 1), fun i => e (i + 1),
    fun i j h => Fin.ext (by simpa using e.injective h), ?_, ?_⟩
  · rintro ⟨p, x, hx⟩
    have hx (i : ℕ) (hi : i < max 3 m) : x.2 = e (i + 1) - x.1 * if i = p then e 0 else e (i + 1) :=
      hx ⟨i, hi⟩ (mem_univ _)
    -- Two other rounds force `x = (1, 0)`, which round `p` misses.
    have key (i j : ℕ) (hi : i < 3) (hj : j < 3) (hip : i ≠ p) (hjp : j ≠ p) (hij : i ≠ j) : False := by
      have h1 := hx i (by omega); have h2 := hx j (by omega); have h3 := hx p (by omega)
      rw [if_neg hip] at h1
      rw [if_neg hjp] at h2
      rw [if_pos rfl] at h3
      have hx1 : x.1 = 1 := mul_right_cancel₀ (he (by omega : i + 1 ≠ j + 1)) (by linear_combination h1 - h2)
      rw [hx1] at h1 h3
      exact he (by omega : p.1 + 1 ≠ 0) (by linear_combination h1 - h3)
    by_cases h0 : p.1 = 0
    · exact key 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h1 : p.1 = 1
    · exact key 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact key 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨r, hr⟩ -
    by_cases hrm : r < m
    · refine ⟨⟨r, hrm⟩, (1, 0), fun i hi => ?_⟩
      have : i.1 ≠ r := fun h => by simp [Fin.ext_iff, h] at hi
      simp [lineC, this]
    · -- Now `r` is `1` or `2`, and the two other lines of hypothesis `0` cross.
      let s := e (3 - r + 1)
      have hs : s - e 0 ≠ 0 := he (by omega)
      refine ⟨⟨0, hm⟩, ((s - e 1) / (s - e 0), s * (1 - (s - e 1) / (s - e 0))), fun ⟨i, hi⟩ hir => ?_⟩
      have hir : i ≠ r := by simpa using hir
      obtain rfl | rfl : i = 0 ∨ i = 3 - r := by omega
      · simp only [lineC, Set.mem_setOf_eq, if_true, zero_add]
        field_simp
        ring
      · simp only [lineC, Set.mem_setOf_eq, if_neg (by omega : 3 - r ≠ 0)]
        ring

theorem lines_repeated_minFail [DecidableEq P] [Fintype P] [Nonempty P] :
    ∃ (a : Option P → P → K) (b : Option P → K), MinFail (lineC a b) univ := by
  refine ⟨fun i p => if i = none ∨ i = some p then 1 else 0, fun i => if i = none then 1 else 0, ?_, ?_⟩
  · rintro ⟨p, x, hx⟩
    have h0 := hx none (mem_univ _)
    have h1 := hx (some p) (mem_univ _)
    simp [lineC] at h0 h1
    simp [h0] at h1
  · rintro (_ | p) -
    · exact ⟨Classical.arbitrary P, 0, fun i hi => by cases i <;> simp_all [lineC]⟩
    · exact ⟨p, (1, 0), fun i hi => by cases i <;> simp_all [lineC]⟩

theorem lineC_eq_of_two_mem (a : ι → P → K) (b : ι → K) {p : P} {i j : ι} {x y : K × K} (h : x ≠ y)
    (hxi : x ∈ lineC a b p i) (hxj : x ∈ lineC a b p j) (hyi : y ∈ lineC a b p i) (hyj : y ∈ lineC a b p j) :
    a i p = a j p ∧ b i = b j := by
  simp only [lineC, Set.mem_setOf_eq] at *
  have h1 : x.1 - y.1 ≠ 0 := fun h0 => h (Prod.ext (sub_eq_zero.1 h0) (by rw [hxi, hyi, sub_eq_zero.1 h0]))
  have ha : a i p = a j p := mul_left_cancel₀ h1 (by linear_combination hxi - hxj - hyi + hyj)
  exact ⟨ha, by linear_combination hxj - hxi + x.1 * ha⟩

theorem lines_crit_card_le_two [DecidableEq ι] (a : ι → P → K) (b : ι → K) (p : P) {S : Finset ι}
    (hS : 5 ≤ S.card) : (crit (lineC a b) p S).card ≤ 2 := by
  by_contra! hc
  have h3 := crit_card_le_of_helly (lines_helly a b p) S
  obtain ⟨t, ht, htc⟩ := exists_mem_notMem_of_card_lt_card (by omega : (crit (lineC a b) p S).card < S.card)
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.1 hc
  obtain ⟨f, hf, h⟩ := exists_injective_rescue (C := lineC a b) p S
  have hm {r} (hr : r ∈ crit (lineC a b) p S) := mem_crit.1 hr
  have tne {r} (hr : r ∈ crit (lineC a b) p S) : t ≠ r := fun e => htc (e ▸ hr)
  obtain ⟨e1, e2⟩ := lineC_eq_of_two_mem a b (i := u) (j := t) (x := f ⟨v, hv⟩) (y := f ⟨w, hw⟩)
    (fun e => hvw (congrArg Subtype.val (hf e))) (h _ u (hm hu).1 huv) (h _ t ht (tne hv))
    (h _ u (hm hu).1 huw) (h _ t ht (tne hw))
  refine (hm hu).2.1 ⟨f ⟨u, hu⟩, fun i hi => ?_⟩
  by_cases hiu : i = u
  · subst hiu
    have := h ⟨i, hu⟩ t ht (tne hu)
    simpa only [lineC, Set.mem_setOf_eq, e1, e2] using this
  · exact h _ i hi hiu

theorem lines_eq_off_crit [DecidableEq ι] (a : ι → P → K) (b : ι → K) (p : P) {S : Finset ι}
    (hc : 1 < (crit (lineC a b) p S).card) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hi' : i ∉ crit (lineC a b) p S) (hj' : j ∉ crit (lineC a b) p S) :
    a i p = a j p ∧ b i = b j := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 hc
  obtain ⟨f, hf, h⟩ := exists_injective_rescue (C := lineC a b) p S
  exact lineC_eq_of_two_mem a b (x := f ⟨u, hu⟩) (y := f ⟨v, hv⟩) (fun e => huv (congrArg Subtype.val (hf e)))
    (h _ i hi fun e => hi' (e ▸ hu)) (h _ j hj fun e => hj' (e ▸ hu))
    (h _ i hi fun e => hi' (e ▸ hv)) (h _ j hj fun e => hj' (e ▸ hv))

theorem lines_repeated_minFail_card_le [DecidableEq ι] [Fintype P] (a : ι → P → K) (b : ι → K) {S : Finset ι}
    (h : MinFail (lineC a b) S) : S.card ≤ max 4 (Fintype.card P + 1) := by
  classical
  by_cases hS : 5 ≤ S.card
  swap; · omega
  refine le_max_of_le_right ?_
  have key : ∃ z, ∀ p, ((crit (lineC a b) p S).erase z).card ≤ 1 := by
    by_cases hJ : ∃ p, 1 < (crit (lineC a b) p S).card
    · obtain ⟨p, hp⟩ := hJ
      have h2 := lines_crit_card_le_two a b p hS
      obtain ⟨t, ht, htc⟩ := exists_mem_notMem_of_card_lt_card (by omega : (crit (lineC a b) p S).card < S.card)
      obtain ⟨z, hz, hzb⟩ : ∃ z ∈ S, b z ≠ b t := by
        by_contra! hall
        exact h.1 ⟨p, (0, b t), fun i hi => by simp [lineC, hall i hi]⟩
      refine ⟨z, fun q => ?_⟩
      have h2q := lines_crit_card_le_two a b q hS
      by_cases hq : 1 < (crit (lineC a b) q S).card
      · have hzq : z ∈ crit (lineC a b) q S := by
          by_contra hzq
          obtain ⟨s, hs, hsc⟩ := exists_mem_notMem_of_card_lt_card
            (lt_of_le_of_lt (card_union_le (crit (lineC a b) p S) (crit (lineC a b) q S)) (by omega : _ < S.card))
          simp only [mem_union, not_or] at hsc
          exact hzb
            ((lines_eq_off_crit a b q hq hz hs hzq hsc.2).2.trans (lines_eq_off_crit a b p hp hs ht hsc.1 htc).2)
        rw [card_erase_of_mem hzq]; omega
      · exact (card_erase_le).trans (by omega)
    · push Not at hJ
      obtain ⟨z, -⟩ := card_pos.1 (by omega : 0 < S.card)
      exact ⟨z, fun p => card_erase_le.trans (hJ p)⟩
  obtain ⟨z, hz⟩ := key
  have hsub : S.erase z ⊆ univ.biUnion fun p => (crit (lineC a b) p S).erase z := by
    intro r hr
    obtain ⟨p, hp, hrp⟩ := mem_biUnion.1 (subset_biUnion_crit h (mem_of_mem_erase hr))
    exact mem_biUnion.2 ⟨p, hp, mem_erase.2 ⟨ne_of_mem_erase hr, hrp⟩⟩
  have := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun p _ => hz p))
  have h3 := pred_card_le_card_erase (s := S) (a := z)
  simp at this
  omega

end Cascade.MinimalFailure
