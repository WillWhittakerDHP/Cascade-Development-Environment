import CascadeMemory.Form.Glue.Windows.TraceAcyclicity

/-!
# Compatible finite local sets have a common condition exactly on acyclic windows

For covering windows, `TraceAcyclicity.finite_exact_iff_traceAcyclic` says when every reading of every compatible
family of finite local sets extends to a whole.  Asking only that every compatible family of nonempty finite local sets
has some whole gives the same condition on the windows (`finite_whole_iff_traceAcyclic`), although a single family can
have a whole and not be exactly realized (`CandidateNotRealized.starred_triangle`).  Where the condition fails there are
Boolean local sets without a whole: on an induced cycle, equal values along every edge but one, and unequal along that
one; on constituents that share windows in all proper subsets but not together, at most one `true` in each window, and
exactly one in each window that misses just one of them.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.TraceAcyclicity

open JoinDependency ExactRealization
open Agreement.Rejoining.Factorization (pairwiseCompatible_of_agree)
open Histories.JointReturns.CommonHistory (Together)

variable {P ι : Type} {U : ι → Set P}

theorem exists_no_whole_of_clique {K : Finset P} (h3 : 3 ≤ K.card) (hK : ∀ i, ¬ ↑K ⊆ U i)
    (hc : ∀ a ∈ K, ∃ i, ∀ p ∈ K, p ≠ a → p ∈ U i) :
    ∃ e : ∀ i, Set (U i → Bool), PairwiseCompatible (V := fun _ => Bool) U e ∧ (∀ i, (e i).Finite) ∧
      (∀ i, (e i).Nonempty) ∧ ¬ ∃ g : P → Bool, ∀ i, res (U i) g ∈ e i := by
  classical
  let e : ∀ i, Set (U i → Bool) := fun i => {x | (∀ p q : U i, x p = true → x q = true → p = q) ∧
    (∀ p : U i, x p = true → p.1 ∈ K) ∧ ∀ a ∈ K, (∀ p ∈ K, p ≠ a → p ∈ U i) → ∃ p, x p = true}
  have other : ∀ a b, ∃ p ∈ K, p ≠ a ∧ p ≠ b := fun a b => by
    obtain ⟨p, hp, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := K)
      (Finset.card_le_two.trans_lt h3)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨p, hp, h⟩
  have mark : ∀ i (p : U i), p.1 ∈ K → (fun q => decide (q = p)) ∈ e i := fun i p hp =>
    ⟨fun q r hq hr => (of_decide_eq_true hq).trans (of_decide_eq_true hr).symm,
      fun q hq => (of_decide_eq_true hq) ▸ hp, fun _ _ _ => ⟨p, by simp⟩⟩
  refine ⟨e, pairwiseCompatible_of_agree fun i j x hx => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · by_cases h : ∃ p : U i, x p = true ∧ p.1 ∈ U j
    · obtain ⟨p, hp, hj⟩ := h
      refine ⟨_, mark j ⟨p, hj⟩ (hx.2.1 p hp), fun q hi hj => ?_⟩
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · intro h
        have h0 : q = p.1 := congrArg Subtype.val h
        subst h0
        exact hp
      · intro h
        have h0 := congrArg Subtype.val (hx.1 ⟨q, hi⟩ p h hp)
        exact Subtype.ext h0
    · push Not at h
      by_cases h' : ∃ p ∈ K, p ∈ U j ∧ p ∉ U i
      · obtain ⟨p, hp, hj, hi⟩ := h'
        refine ⟨_, mark j ⟨p, hj⟩ hp, fun q hqi hqj => ?_⟩
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        refine ⟨fun h => ?_, fun hq => absurd hqj (h _ hq)⟩
        have h' : q = p := congrArg Subtype.val h
        exact absurd (h' ▸ hqi) hi
      · push Not at h'
        refine ⟨fun _ => false, ⟨by simp, by simp, fun a ha hcov => ?_⟩, fun q hqi hqj => ?_⟩
        · obtain ⟨p, hp⟩ := hx.2.2 a ha fun p hp hpa => h' p hp (hcov p hp hpa)
          have hpa : p.1 = a := by
            by_contra hpa
            exact h p hp (hcov p (hx.2.1 p hp) hpa)
          refine (hK i fun q hq => ?_).elim
          by_cases hqa : q = a
          · rw [hqa, ← hpa]; exact p.2
          · exact h' q hq (hcov q hq hqa)
        · exact (Bool.eq_false_iff.2 fun hq => h _ hq hqj).symm
  · -- a reading is determined by the set of its marks, which lies in `K`
    refine Set.Finite.of_injOn (f := fun x => K.filter fun p => ∃ h : p ∈ U i, x ⟨p, h⟩ = true)
      (t := (K.powerset : Set (Finset P))) (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
      (fun x hx y hy hxy => ?_) (Finset.finite_toSet _)
    funext p
    have := Finset.ext_iff.1 hxy p.1
    simp only [Finset.mem_filter] at this
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => (this.1 ⟨hx.2.1 p h, p.2, h⟩).2.2, fun h => (this.2 ⟨hy.2.1 p h, p.2, h⟩).2.2⟩
  · by_cases h : ∃ p ∈ K, p ∈ U i
    · obtain ⟨p, hp, hi⟩ := h
      exact ⟨_, mark i ⟨p, hi⟩ hp⟩
    · refine ⟨fun _ => false, by simp, by simp, fun a _ hcov => ?_⟩
      obtain ⟨p, hp, hpa, -⟩ := other a a
      exact (h ⟨p, hp, hcov p hp hpa⟩).elim
  · rintro ⟨g, hg⟩
    have key : ∀ a ∈ K, ∃ p ∈ K, p ≠ a ∧ g p = true := fun a ha => by
      obtain ⟨i, hi⟩ := hc a ha
      obtain ⟨p, hp⟩ := (hg i).2.2 a ha hi
      refine ⟨p, (hg i).2.1 p hp, fun hpa => hK i fun q hq => ?_, hp⟩
      by_cases hqa : q = a
      · rw [hqa, ← hpa]; exact p.2
      · exact hi q hq hqa
    obtain ⟨a, ha⟩ : K.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp, -, hgp⟩ := key a ha
    obtain ⟨q, hq, hqp, hgq⟩ := key p hp
    obtain ⟨b, hb, hbp, hbq⟩ := other p q
    obtain ⟨i, hi⟩ := hc b hb
    exact hqp (congrArg Subtype.val ((hg i).1 ⟨q, hi q hq hbq.symm⟩ ⟨p, hi p hp hbp.symm⟩ hgq hgp))

theorem exists_no_whole_of_cycle {n : ℕ} (hn : 4 ≤ n)
    (c : SimpleGraph.cycleGraph n ↪g Together fun i p => p ∈ U i) :
    ∃ e : ∀ i, Set (U i → Bool), PairwiseCompatible (V := fun _ => Bool) U e ∧ (∀ i, (e i).Finite) ∧
      (∀ i, (e i).Nonempty) ∧ ¬ ∃ g : P → Bool, ∀ i, res (U i) g ∈ e i := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  -- the values at the ends of every edge of the cycle are equal, except at one edge
  let e : ∀ i, Set (U i → Bool) := fun i => {x | (∀ k (h : c k ∈ U i) (h' : c (k + 1) ∈ U i),
    x ⟨c (k + 1), h'⟩ = (x ⟨c k, h⟩ ^^ decide (k = 0))) ∧ ∀ p : U i, x p = true → ∃ k, c k = p}
  have adj : ∀ k l, (SimpleGraph.cycleGraph (m + 4)).Adj k l ↔ k - l = 1 ∨ l - k = 1 := fun k l =>
    SimpleGraph.cycleGraph_adj
  have sees : ∀ i k l, c k ∈ U i → c l ∈ U i → k ≠ l → k - l = 1 ∨ l - k = 1 := fun i k l hk hl hkl =>
    (adj k l).1 (c.map_rel_iff.1 ⟨c.injective.ne hkl, i, hk, hl⟩)
  have h1 : (1 : Fin (m + 4)) ≠ 0 := by simp
  have h2 : (1 + 1 : Fin (m + 4)) ≠ 0 := by simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  have h3 : (1 + 1 + 1 : Fin (m + 4)) ≠ 0 := by simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  have ne1 : ∀ k : Fin (m + 4), k + 1 ≠ k := fun k h => h1 (add_eq_left.1 h)
  have only : ∀ i k l, c k ∈ U i → c (k + 1) ∈ U i → c l ∈ U i → l = k ∨ l = k + 1 := fun i k l hk hk' hl => by
    by_contra hno
    push Not at hno
    rcases sees i l k hl hk hno.1 with h | h
    · exact hno.2 (by rw [← h]; abel)
    rcases sees i l (k + 1) hl hk' hno.2 with h' | h'
    · refine h3 ?_
      calc (1 + 1 + 1 : Fin (m + 4)) = (l - (k + 1)) + (k - l) + 1 := by rw [h, h']
        _ = 0 := by abel
    · refine hno.1 ?_
      calc l = k + 1 - (k + 1 - l) := by abel
        _ = k := by rw [h']; abel
  have edge : ∀ i k l, c k ∈ U i → c (k + 1) ∈ U i → c l ∈ U i → c (l + 1) ∈ U i → l = k :=
    fun i k l hk hk' hl hl' => by
      rcases only i k l hk hk' hl with h | rfl
      · exact h
      · rcases only i k _ hk hk' hl' with h | h
        · exact absurd (add_eq_left.1 ((add_assoc k 1 1).symm.trans h)) h2
        · exact absurd h (ne1 _)
  have build : ∀ i j, ∀ x ∈ e i, ∃ y ∈ e j, ∀ p (hi : p ∈ U i) (hj : p ∈ U j), y ⟨p, hj⟩ = x ⟨p, hi⟩ := by
    intro i j x hx
    let x' : P → Bool := fun p => if h : p ∈ U i then x ⟨p, h⟩ else false
    have hx' : ∀ p (h : p ∈ U i), x' p = x ⟨p, h⟩ := fun p h => dite_eq_left h
    have off : ∀ p, x' p = true → ∃ k, c k = p := fun p hp => by
      by_cases h : p ∈ U i
      · exact hx.2 ⟨p, h⟩ (hx' p h ▸ hp)
      · simp [x', h] at hp
    by_cases hj : ∃ k, c k ∈ U j ∧ c (k + 1) ∈ U j
    · obtain ⟨k, hk, hk'⟩ := hj
      have hne : c (k + 1) ≠ c k := c.injective.ne (ne1 k)
      let b : Bool := if c k ∈ U i then x' (c k) else (x' (c (k + 1)) ^^ decide (k = 0))
      refine ⟨fun p => if p.1 = c k then b else if p.1 = c (k + 1) then (b ^^ decide (k = 0)) else x' p,
        ⟨fun l hl hl' => ?_, fun p hp => ?_⟩, fun p hi hj => ?_⟩
      · obtain rfl := edge j k l hk hk' hl hl'
        simp only [hne, ite_true, ite_false]
      · by_cases h : p.1 = c k
        · exact ⟨k, h.symm⟩
        by_cases h' : p.1 = c (k + 1)
        · exact ⟨k + 1, h'.symm⟩
        exact off p (by simpa only [h, h', ite_false] using hp)
      · by_cases h : p = c k
        · subst h
          simp only [b, hi, ite_true, hx' _ hi]
        by_cases h' : p = c (k + 1)
        · subst h'
          by_cases hki : c k ∈ U i
          · simp only [hne, b, hki, hx' _ hki, hx.1 k hki hi, ite_true, ite_false]
          · simp only [hne, b, hki, hx' _ hi, ite_true, ite_false, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        simp only [h, h', ite_false, hx' _ hi]
    · exact ⟨fun p => x' p, ⟨fun k h h' => (hj ⟨k, h, h'⟩).elim, fun p hp => off p hp⟩, fun p hi _ => hx' p hi⟩
  refine ⟨e, pairwiseCompatible_of_agree build, fun i => ?_, fun i => ?_, ?_⟩
  · refine Set.Finite.of_injOn (f := fun x k => if h : c k ∈ U i then x ⟨c k, h⟩ else false)
      (t := Set.univ) (fun _ _ => trivial) (fun x hx y hy hxy => ?_) Set.finite_univ
    have : ∀ k (h : c k ∈ U i), x ⟨c k, h⟩ = y ⟨c k, h⟩ := fun k h => by simpa [h] using congrFun hxy k
    funext ⟨p, hp⟩
    rw [Bool.eq_iff_iff]
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := hx.2 _ h
      exact this k hp ▸ h
    · intro h
      obtain ⟨k, rfl⟩ := hy.2 _ h
      exact this k hp ▸ h
  · by_cases hi : ∃ k, c k ∈ U i ∧ c (k + 1) ∈ U i
    · obtain ⟨k, hk, hk'⟩ := hi
      have hne : c (k + 1) ≠ c k := c.injective.ne (ne1 k)
      refine ⟨fun p => if p.1 = c (k + 1) then decide (k = 0) else false, fun l hl hl' => ?_, fun p hp => ?_⟩
      · obtain rfl := edge i k l hk hk' hl hl'
        simp [hne.symm]
      · exact ⟨k + 1, by by_contra h; simp [Ne.symm h] at hp⟩
    · exact ⟨fun _ => false, fun k h h' => (hi ⟨k, h, h'⟩).elim, by simp⟩
  · rintro ⟨g, hg⟩
    have step : ∀ k, g (c (k + 1)) = (g (c k) ^^ decide (k = 0)) := fun k => by
      obtain ⟨-, i, hk, hk'⟩ : (Together fun i p => p ∈ U i).Adj (c k) (c (k + 1)) :=
        c.map_rel_iff.2 ((adj _ _).2 (.inr (by abel)))
      exact (hg i).1 k hk hk'
    let f : Fin (m + 4) → ZMod 2 := fun k => if g (c k) then 1 else 0
    have hf : ∀ k, f (k + 1) = f k + if k = 0 then 1 else 0 := fun k => by
      simp only [f, step k]
      by_cases hk : k = 0 <;> cases g (c k) <;> simp [hk]; decide
    have h := Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 4))) f
    simp only [Equiv.coe_addRight, hf, Finset.sum_add_distrib] at h
    simp at h

theorem exists_no_whole (h : ¬ ∀ F, TraceAcyclic U F) :
    ∃ e : ∀ i, Set (U i → Bool), PairwiseCompatible (V := fun _ => Bool) U e ∧ (∀ i, (e i).Finite) ∧
      (∀ i, (e i).Nonempty) ∧ ¬ ∃ g : P → Bool, ∀ i, res (U i) g ∈ e i := by
  classical
  rw [traceAcyclic_iff_cliques, not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨c⟩ := not_isEmpty_iff.1 (by simpa using h)
    exact exists_no_whole_of_cycle hn c
  · push Not at h
    obtain ⟨K, ⟨hK, hcl, hno⟩, hmin⟩ := WellFounded.has_min (measure Finset.card).wf
      {K : Finset P | (K : Set P).Nontrivial ∧ (Together fun i p => p ∈ U i).IsClique K ∧
        ∀ i, ¬ (K : Set P) ⊆ U i} h
    have h2 : 2 ≤ K.card := Finset.one_lt_card_iff_nontrivial.2 hK
    have h3 : 3 ≤ K.card := by
      by_contra hlt
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (show K.card = 2 by omega)
      obtain ⟨-, i, ha, hb⟩ := hcl (by simp) (by simp) hab
      exact hno i (by simp [Set.insert_subset_iff, ha, hb])
    refine exists_no_whole_of_clique h3 hno fun a ha => ?_
    by_contra hc
    push Not at hc
    refine hmin (K.erase a) ⟨Finset.one_lt_card_iff_nontrivial.1 (by rw [Finset.card_erase_of_mem ha]; omega),
      hcl.subset (by simp), fun i hi => ?_⟩ (Finset.card_erase_lt_of_mem ha)
    obtain ⟨p, hp, hpa, hpi⟩ := hc i
    exact hpi (hi (by simp [hp, hpa]))

theorem finite_whole_iff_traceAcyclic (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ (V : P → Type) (e : ∀ i, Set (∀ p : U i, V p)), PairwiseCompatible U e → (∀ i, (e i).Finite) →
      (∀ i, (e i).Nonempty) → ∃ g : ∀ p, V p, ∀ i, res (U i) g ∈ e i) ↔ ∀ F, TraceAcyclic U F := by
  refine ⟨fun h => by_contra fun hno => ?_, fun h V e hc hfin hne => ?_⟩
  · obtain ⟨e, hc, hfin, hne, hg⟩ := exists_no_whole hno
    exact hg (h (fun _ => Bool) e hc hfin hne)
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact ⟨fun p => (hι.false (hv p).choose).elim, fun i => (hι.false i).elim⟩
    · obtain ⟨z, hz⟩ := hne i
      obtain ⟨g, hg, -⟩ := exactlyRealized_of_traces hv h hfin hc i z hz
      exact ⟨g, hg⟩

end Cascade.Form.Glue.Windows.TraceAcyclicity
