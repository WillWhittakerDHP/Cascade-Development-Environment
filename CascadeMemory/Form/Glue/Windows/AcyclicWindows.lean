import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import CascadeMemory.Form.Glue.Windows.WeightedReports
import CascadeMemory.Histories.JointReturns.PrefixClosedRecords

/-!
# Finitely many windows on the full product glue exactly when they are acyclic

Take the full product of values, with at least two values at every place.  Finitely many windows glue exactly when
they can be ordered with running intersection (`glue_univ_iff`).  The full product satisfies the join dependency for
any windows, so without such an order it is a class with the join dependency that does not glue.  A smaller class can
glue without the order (`JoinDependency.Examples.NoRunningIntersection.diag_glue`).

**Weights.**  Let the weights come from a commutative monoid, not trivial, in which only `0 + 0` is `0`.  If finitely
supported weights on the windows have a common whole whenever each two of them have one, the windows can be ordered with
running intersection (`exists_order_of_weights`).  Two values at each place are enough, and it is enough that some whole
has marginals that vanish exactly where the given weights do (`exists_order_of_supports`).

The converse holds exactly when the monoid transports: any two nonempty finite lists with the same sum are the row sums
and the column sums of some matrix (`Transports`).  This is so already if it holds for the windows `{0, 1}`, `{1, 2}`,
`{2, 3}` on four places with natural numbers as values (`transports_tfae`).  Over such a monoid two weights with the
same marginal have a coupling (`Transports.exists_coupling`), and finitely many windows glue weights iff they have the
order (`weightsGlue_univ_iff_of_transports`), already when marginals agree on overlaps.  Cancellative
monoids that are linearly and canonically ordered transport, such as the natural numbers and the nonnegative rationals
or reals (`transports_of_linearOrder`, `weightsGlue_univ_iff`).

**Weights up to factors.**  Let the weights come from a commutative semiring without zero divisors in which `1 ≠ 0` and
only `0 + 0` is `0`, and let two weights count as the same when nonzero multiples of them are equal (`Proportional`).
Then no transport is needed: finitely many windows have common wholes, whenever each two of them have one, iff they have
the order (`wholes_up_to_factors_iff`).

**Sources.**  `Cascade.Form.Glue.Windows.AcyclicWindows.exists_order_of_weights` is Theorem 2 of A. Atserias and P. G.
Kolaitis, *Consistency of Relations over Monoids* (SRC-0325, arXiv 2312.02023v1, p. 9), with values fixed in advance
where the paper lets the attributes take any values.  The paper concludes that the windows are acyclic, which by (a) and
(c) of its Theorem 1 (pp. 8-9) says that they have a running-intersection order.
`Cascade.Form.Glue.Windows.AcyclicWindows.transports_tfae` is the equivalence of (1), (3) and (4) in its Theorem 3
(p. 18), and `Cascade.Form.Glue.Windows.AcyclicWindows.Transports.exists_coupling` the step from (1) to (2).  A monoid
that does not transport is in its Proposition 1 (p. 14).

`Cascade.Form.Glue.Windows.AcyclicWindows.glue_univ_iff` is the equivalence of (c) and (e) in Theorem 1 of SRC-0176
(arXiv 2012.12126v1, pp. 10-11), with values fixed in advance and local sets of any size.  For natural numbers as
weights `Cascade.Form.Glue.Windows.AcyclicWindows.weightsGlue_univ_iff` is the equivalence of (c) and (e) in Theorem 2
there (p. 11), again with values fixed in advance.

`Cascade.Form.Glue.Windows.AcyclicWindows.wholes_up_to_factors_iff` is Theorem 3 of SRC-0186 (arXiv 2009.09488v1,
p. 27), with values fixed in advance; `Cascade.Form.Glue.Windows.AcyclicWindows.exists_coupling_up_to_factor` and
`Cascade.Form.Glue.Windows.AcyclicWindows.exists_whole_up_to_factors` are the join of two weights and Lemma 12 there
(p. 26).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.AcyclicWindows

open JoinDependency WeightedReports Histories.JointReturns.PossibleRecords

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

theorem not_glue_of_ring [∀ p, Nontrivial (V p)] {K : Type} {c : K → P} {o : K → ι} {s t : K}
    (hr : Ring (fun i p => p ∈ U i) c o s t) : ¬ Glue (V := V) Set.univ U := by
  -- Mark one value at each place, and forbid each window that sees what `o k` sees to have its only mark at `c k`.
  -- These readings agree on overlaps, but one with its only mark at `c t` comes from no whole.
  classical
  intro hglue
  choose mark blank hmb using fun p => exists_pair_ne (V p)
  let C : K → ι → Prop := fun k i => Covers (fun i p => p ∈ U i) c (o k) i
  let e : ∀ i, Set (∀ p : U i, V p) := fun i =>
    {x | ∀ k, C k i → ¬ ∀ r (h : c r ∈ U i), x ⟨c r, h⟩ = mark (c r) ↔ r = k}
  have attain : LocallyAttainable Set.univ U e := fun i x _ =>
    ⟨fun p => if h : p ∈ U i then x ⟨p, h⟩ else blank p, trivial, funext fun p => by simp [res, p.2]⟩
  have compat : PairwiseCompatible U e := by
    refine Agreement.Rejoining.Factorization.pairwiseCompatible_of_agree fun i j x hx => ?_
    -- keep the reading on `U i` and mark the places of `E` elsewhere
    let y : Set P → ∀ p : U j, V p := fun E p =>
      if h : p.1 ∈ U i then x ⟨p, h⟩ else if p.1 ∈ E then mark p else blank p
    by_cases hb : ∃ k, C k j ∧ c k ∈ U i ∧
        ∀ r (h : c r ∈ U i), c r ∈ U j → (x ⟨c r, h⟩ = mark (c r) ↔ r = k)
    · obtain ⟨k, hk, hki, hm⟩ := hb
      have hi : ¬ C k i := fun hi => hx k hi fun r h => hm r h (hk r (hr.maximal hi r h))
      obtain ⟨r, hjr, hir, hrk, -⟩ := hr.exists_extra hk hki hi
      refine ⟨y {c r}, fun l hl h => hrk ?_, fun p hp _ => by simp [y, hp]⟩
      rw [hr.unique hk hl]
      exact (h r hjr).1 (by simp [y, hir])
    · refine ⟨y ∅, fun k hk h => hb ⟨k, hk, ?_, fun r hir hjr => ?_⟩, fun p hp _ => by simp [y, hp]⟩
      · by_contra hki
        exact hmb (c k) (by simpa [y, hki, eq_comm] using (h k (hk k (hr.sees k))).2 rfl)
      · simpa [y, hir] using h r hjr
  obtain ⟨G, -, hG⟩ := hglue e attain compat
  obtain ⟨g, hg, hgs⟩ : (fun p => if p.1 = c t then mark p else blank p : ∀ p : U (o s), V p) ∈ _ :=
    (hG (o s)).superset fun k hk h => hr.ne (((h t hr.watched).1 (by simp)).trans (hr.distinct hk))
  refine hr.stuck {r | g (c r) = mark (c r)} (fun r hgr => ?_) fun r hor => ?_
  · by_contra hno
    push Not at hno
    exact (hG (o r)).subset ⟨g, hg, rfl⟩ r (fun _ h => h) fun r' h' =>
      ⟨fun h => by_contra fun hne => hno r' h hne h', fun h => h ▸ hgr⟩
  · have := congrFun hgs ⟨c r, hor⟩
    simp only [res] at this
    simp only [Set.mem_ofPred_eq, this]
    by_cases h : r = t
    · simp [h]
    · simp [h, hr.injective.ne h, (hmb (c r)).symm]

theorem glue_univ_iff [Finite ι] [∀ p, Nontrivial (V p)] : Glue (V := V) Set.univ U ↔
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  refine ⟨fun h => by_contra fun hno => ?_, fun ⟨n, σ, hσ⟩ e hA hc => ?_⟩
  · obtain ⟨K, c, o, s, t, hr⟩ := exists_ring (A := fun i p => p ∈ U i) hno
    exact not_glue_of_ring hr h
  · obtain ⟨-, h⟩ := realized_canon_univ hσ (fun k => e (σ k)) (fun k => hA (σ k)) fun j k => hc (σ j) (σ k)
    exact ⟨_, Set.subset_univ _, σ.surjective.forall.2 h⟩

/-! ## Weights -/

section Weights

variable {M : Type} [AddCommMonoid M] [Nontrivial M] [Subsingleton (AddUnits M)]

-- Each window misses one of the parts `B a`.  Weigh on it the marks of every other part.  Any two windows have a common
-- whole, and a common whole of all marks the places so that each window sees the marks of just one of these parts.
private theorem exists_marks [Finite ι] [Nonempty ι] [∀ p, Nontrivial (V p)] {K : Type} [Finite K] [Nontrivial K]
    {B : K → Set P} {miss : ι → K} (hB : ∀ i, ∀ p ∈ U i, p ∉ B (miss i))
    (h : ∀ w : ∀ i, (∀ p : U i, V p) →₀ M,
      (∀ i j, ∃ W : (∀ p, V p) →₀ M, W.mapDomain (res (U i)) = w i ∧ W.mapDomain (res (U j)) = w j) →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, (W.mapDomain (res (U i))).support = (w i).support) :
    ∃ T : Set P, ∀ i, ∃ a ≠ miss i, ∀ p ∈ U i, p ∈ T ↔ p ∈ B a := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  choose mark blank hmb using fun p => exists_pair_ne (V p)
  let r : Set P → ∀ p, V p := fun T p => if p ∈ T then mark p else blank p
  have hr {T T' : Set P} {i} (h : ∀ p ∈ U i, p ∈ T ↔ p ∈ T') : res (U i) (r T) = res (U i) (r T') :=
    funext fun p => by simp [res, r, h p p.2]
  -- window `i` gives weight `m` to the marks of each part but the one it misses
  let w i : (∀ p : U i, V p) →₀ M := ∑ a ∈ Finset.univ.erase (miss i), .single (res (U i) (r (B a))) m
  obtain ⟨W, hW⟩ := h w fun i j => by
    by_cases hij : miss i = miss j
    · refine ⟨∑ a ∈ Finset.univ.erase (miss i), .single (r (B a)) m, ?_, ?_⟩ <;>
        simp [w, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hij]
    -- the parts missed by `i` and by `j` are marked together
    · let R := (Finset.univ.erase (miss i)).erase (miss j)
      refine ⟨.single (r (B (miss i) ∪ B (miss j))) m + ∑ a ∈ R, .single (r (B a)) m, ?_, ?_⟩ <;>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum]
      · rw [show w i = _ from
          (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ (miss j)⟩)).symm]
        simp only [Finsupp.mapDomain_single, R]
        rw [hr (T' := B (miss j)) fun p hp => by simp [hB i p hp]]
      · rw [show w j = _ from
          (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ (miss i)⟩)).symm]
        simp only [Finsupp.mapDomain_single, R]
        rw [hr (T' := B (miss i)) fun p hp => by simp [hB j p hp], Finset.erase_right_comm]
  have hw i {x} (hx : x ∈ (w i).support) : ∃ a ≠ miss i, x = res (U i) (r (B a)) := by
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    exact ⟨a, Finset.ne_of_mem_erase ha, by simpa using Finsupp.support_single_subset hx⟩
  obtain ⟨g, hg⟩ : W.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨a, ha⟩ := exists_ne (miss i)
    have h0 := DFunLike.congr_fun (Finsupp.support_eq_empty.1 ((hW i).symm.trans (by simp))) (res (U i) (r (B a)))
    simp only [Finsupp.coe_zero, Pi.zero_apply, w, Finsupp.finsetSum_apply] at h0
    exact hm (by simpa using Finset.sum_eq_zero_iff.1 h0 a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩))
  refine ⟨{p | g p = mark p}, fun i => ?_⟩
  obtain ⟨a, ha, hga⟩ := hw i (by
    rw [← hW i, Finsupp.mapDomain_support_of_subsingletonAddUnits]; exact Finset.mem_image_of_mem _ hg)
  refine ⟨a, ha, fun p hp => ?_⟩
  have : g p = r (B a) p := congrFun hga ⟨p, hp⟩
  by_cases hpa : p ∈ B a <;> simp [this, r, hpa, (hmb p).symm]

theorem exists_order_of_supports [Finite ι] [∀ p, Nontrivial (V p)]
    (h : ∀ w : ∀ i, (∀ p : U i, V p) →₀ M,
      (∀ i j, ∃ W : (∀ p, V p) →₀ M, W.mapDomain (res (U i)) = w i ∧ W.mapDomain (res (U j)) = w j) →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, (W.mapDomain (res (U i))).support = (w i).support) :
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, Equiv.equivOfIsEmpty _ _, fun k => k.elim0⟩
  refine (exists_order_iff_cliques (A := fun i p => p ∈ U i)).2 ⟨fun n hn => ⟨fun φ => ?_⟩, fun K hK hcl => ?_⟩
  -- on an induced cycle the parts are its first place, its second and all the others
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    let c : ℕ → P := fun t => φ (Fin.ofNat _ t)
    have adj {s t} (hs : s < t) (ht : t < n + 4) :
        (Histories.JointReturns.CommonHistory.Together fun i p => p ∈ U i).Adj (c s) (c t) ↔
          t = s + 1 ∨ s = 0 ∧ t = n + 3 := by
      simp only [c, φ.map_adj_iff, SimpleGraph.cycleGraph_adj', Fin.sub_def, Fin.ofNat, Fin.val_mk]
      rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hs.trans ht),
        Nat.mod_eq_of_lt (show n + 4 - t + s < n + 4 by omega),
        show n + 4 - s + t = t - s + (n + 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have ne {s t} (hs : s < t) (ht : t < n + 4) : c s ≠ c t := fun e => by
      have := congrArg Fin.val (φ.injective e)
      simp only [Fin.ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hs.trans ht)] at this
      omega
    let B : Fin 3 → Set P := ![{c 0}, {c 1}, {p | ∃ t, 2 ≤ t ∧ t < n + 4 ∧ p = c t}]
    have hB i : ∃ a, ∀ p ∈ U i, p ∉ B a := by
      by_contra hno
      push Not at hno
      obtain ⟨_, h0, rfl⟩ := hno 0
      obtain ⟨_, h1, rfl⟩ := hno 1
      obtain ⟨_, h2, t, ht, ht', rfl⟩ := hno 2
      have e0 := (adj (by omega) ht').1 ⟨ne (by omega) ht', i, h0, h2⟩
      have e1 := (adj (by omega) ht').1 ⟨ne (by omega) ht', i, h1, h2⟩
      omega
    choose miss hmiss using hB
    obtain ⟨T, hT⟩ := exists_marks hmiss h
    have b0 {t} (ht : t < n + 4) : c t ∈ B 0 ↔ t = 0 :=
      ⟨fun e => by_contra fun h => ne (Nat.pos_of_ne_zero h) ht (Eq.symm e), by rintro rfl; rfl⟩
    have b1 {t} (ht : t < n + 4) : c t ∈ B 1 ↔ t = 1 := by
      refine ⟨fun e => by_contra fun h => ?_, by rintro rfl; rfl⟩
      rcases lt_or_gt_of_ne h with h | h
      exacts [ne h (by omega) e, ne h ht (Eq.symm e)]
    have b2 {t} (ht : t < n + 4) : c t ∈ B 2 ↔ 2 ≤ t := by
      refine ⟨fun ⟨s, hs, hs', e⟩ => by_contra fun h => ne (by omega) hs' e, fun h => ⟨t, h, ht, rfl⟩⟩
    have edge {s t} (hs : s < t) (ht : t < n + 4) (h : t = s + 1 ∨ s = 0 ∧ t = n + 3) :
        (c s ∈ T ↔ c t ∈ T) ↔ 2 ≤ s := by
      obtain ⟨-, i, his, hit⟩ := (adj hs ht).2 h
      obtain ⟨a, ha, hT⟩ := hT i
      have h1 := hmiss i _ his
      have h2 := hmiss i _ hit
      rw [hT _ his, hT _ hit]
      generalize miss i = k at *
      have hs' := hs.trans ht
      fin_cases a <;> fin_cases k <;> simp [b0, b1, b2, ht, hs'] at ha h1 h2 ⊢ <;> omega
    have rest t (h2 : 2 ≤ t) : t < n + 4 → (c 2 ∈ T ↔ c t ∈ T) := by
      induction t, h2 using Nat.le_induction with
      | base => exact fun _ => Iff.rfl
      | succ t h2 ih => exact fun ht => (ih (by omega)).trans ((edge (by omega) ht (.inl rfl)).2 h2)
    have h01 := edge (s := 0) (t := 1) (by omega) (by omega) (by omega)
    have h12 := edge (s := 1) (t := 2) (by omega) (by omega) (by omega)
    have h30 := edge (s := 0) (t := n + 3) (by omega) (by omega) (by omega)
    have := rest (n + 3) (by omega) (by omega)
    norm_num at h01 h12 h30
    tauto
  -- on a clique in no window the parts are the places of a smallest such clique
  · by_contra hno
    obtain ⟨S, -, hc, hS, hone⟩ := exists_minimal_unwatched hK hcl hno
    choose miss hmiss hmiss' using hS
    have : Nontrivial S := Set.Nontrivial.coe_sort (Finset.one_lt_card_iff_nontrivial.1 (by omega))
    obtain ⟨T, hT⟩ := exists_marks (B := fun a : S => {a.1}) (miss := fun i => ⟨miss i, hmiss i⟩)
      (fun i p hp e => hmiss' i ((show p = miss i from e) ▸ hp)) h
    -- without any one place, exactly one is marked
    have one x (hx : x ∈ S) : ∃ a ∈ S, a ≠ x ∧ ∀ y ∈ S, y ≠ x → (y ∈ T ↔ y = a) := by
      obtain ⟨i, hi⟩ := hone x hx
      obtain ⟨⟨a, ha⟩, hax, h⟩ := hT i
      have e : miss i = x := by_contra fun e => hmiss' i (hi _ (hmiss i) e)
      exact ⟨a, ha, fun h => hax (Subtype.ext (h.trans e.symm)), fun y hy hyx => h y (hi y hy hyx)⟩
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hax, h1⟩ := one x hx
    obtain ⟨b, hb, hba, h2⟩ := one a ha
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b} : Finset P).card < S.card from (Finset.card_le_two).trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    obtain ⟨d, -, -, h3⟩ := one z hz
    exact hba (((h3 b hb (Ne.symm hz'.2)).1 ((h2 b hb hba).2 rfl)).trans
      ((h3 a ha (Ne.symm hz'.1)).1 ((h1 a ha hax).2 rfl)).symm)

theorem exists_order_of_weights [Finite ι] [∀ p, Nontrivial (V p)]
    (h : ∀ w : ∀ i, (∀ p : U i, V p) →₀ M,
      (∀ i j, ∃ W : (∀ p, V p) →₀ M, W.mapDomain (res (U i)) = w i ∧ W.mapDomain (res (U j)) = w j) →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, W.mapDomain (res (U i)) = w i) :
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) :=
  exists_order_of_supports fun w hw => (h w hw).imp fun _ hW i => congrArg _ (hW i)

end Weights

/-! ## Transportation -/

/-- Any two nonempty finite lists with the same sum are the row sums and the column sums of some matrix. -/
def Transports (M : Type) [AddCommMonoid M] : Prop :=
  ∀ (m n : ℕ) (b : Fin (m + 1) → M) (c : Fin (n + 1) → M), ∑ i, b i = ∑ j, c j →
    ∃ x : Fin (m + 1) → Fin (n + 1) → M, (∀ i, ∑ j, x i j = b i) ∧ ∀ j, ∑ i, x i j = c j

/-- The windows `{0, 1}`, `{1, 2}` and `{2, 3}` on four places. -/
def path (k : Fin 3) : Set (Fin 4) := {p | p = k.castSucc ∨ p = k.succ}

section Transportation

variable {M : Type} [AddCommMonoid M] [Subsingleton (AddUnits M)]

private theorem Transports.finset (h : Transports M) {α β : Type} (s : Finset α) (t : Finset β) (F : α → M) (G : β → M)
    (e : ∑ a ∈ s, F a = ∑ b ∈ t, G b) :
    ∃ x : α → β → M, (∀ a ∈ s, ∑ b ∈ t, x a b = F a) ∧ ∀ b ∈ t, ∑ a ∈ s, x a b = G b := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, fun b hb => by simpa using (Finset.sum_eq_zero_iff.1 (by simpa using e.symm) b hb).symm⟩
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨0, fun a ha => by simpa using (Finset.sum_eq_zero_iff.1 (by simpa using e) a ha).symm, by simp⟩
  let es := s.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hs.card_pos).symm
  let et := t.equivFinOfCardEq (Nat.succ_pred_eq_of_pos ht.card_pos).symm
  obtain ⟨y, h1, h2⟩ := h _ _ (fun i => F (es.symm i)) (fun j => G (et.symm j)) (by
    rw [Equiv.sum_comp es.symm fun a : s => F a, Equiv.sum_comp et.symm fun b : t => G b, Finset.sum_coe_sort,
      Finset.sum_coe_sort, e])
  refine ⟨fun a b => if h : a ∈ s ∧ b ∈ t then y (es ⟨a, h.1⟩) (et ⟨b, h.2⟩) else 0, fun a ha => ?_, fun b hb => ?_⟩
  · rw [← Finset.sum_coe_sort]
    refine (Finset.sum_congr rfl fun b _ => dite_eq_left (And.intro ha b.2)).trans ?_
    exact (Equiv.sum_comp et fun j => y (es ⟨a, ha⟩) j).trans ((h1 _).trans (by simp))
  · rw [← Finset.sum_coe_sort]
    refine (Finset.sum_congr rfl fun a _ => dite_eq_left (And.intro a.2 hb)).trans ?_
    exact (Equiv.sum_comp es fun i => y i (et ⟨b, hb⟩)).trans ((h2 _).trans (by simp))

omit [Subsingleton (AddUnits M)] in
open Classical in
private theorem mapDomain_eq_sum {α γ : Type} (f : α → γ) (F : α →₀ M) (c : γ) :
    F.mapDomain f c = ∑ a ∈ F.support with f a = c, F a := by
  simp only [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply, ← Finset.sum_filter]

omit [Subsingleton (AddUnits M)] in
open Classical in
private theorem exists_coupling_of_matrices {α β γ : Type} (f : α → γ) (g : β → γ) (F : α →₀ M) (G : β →₀ M)
    (h : ∀ c, ∃ x : α → β → M, (∀ a ∈ F.support.filter (f · = c), ∑ b ∈ G.support with g b = c, x a b = F a) ∧
      ∀ b ∈ G.support.filter (g · = c), ∑ a ∈ F.support with f a = c, x a b = G b) :
    ∃ T : α × β →₀ M, T.mapDomain Prod.fst = F ∧ T.mapDomain Prod.snd = G ∧ ∀ p ∈ T.support, f p.1 = g p.2 := by
  choose x hx hx' using h
  let T : α × β →₀ M := ∑ a ∈ F.support, ∑ b ∈ G.support with g b = f a, .single (a, b) (x (f a) a b)
  have swap : T = ∑ b ∈ G.support, ∑ a ∈ F.support with f a = g b, .single (a, b) (x (g b) a b) := by
    simp only [T, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = g b
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨T, ?_, ?_, fun p hp => ?_⟩
  · simp only [T, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, ← Finsupp.single_finsetSum]
    conv_rhs => rw [← Finsupp.sum_single F, Finsupp.sum]
    exact Finset.sum_congr rfl fun a ha => congrArg _ (hx (f a) a (Finset.mem_filter.2 ⟨ha, rfl⟩))
  · rw [swap]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, ← Finsupp.single_finsetSum]
    conv_rhs => rw [← Finsupp.sum_single G, Finsupp.sum]
    exact Finset.sum_congr rfl fun b hb => congrArg _ (hx' (g b) b (Finset.mem_filter.2 ⟨hb, rfl⟩))
  · obtain ⟨a, -, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
    obtain ⟨b, hb, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
    obtain rfl : p = (a, b) := by simpa using Finsupp.support_single_subset hp
    exact (Finset.mem_filter.1 hb).2.symm

theorem Transports.exists_coupling (h : Transports M) {α β γ : Type} (f : α → γ) (g : β → γ) (F : α →₀ M) (G : β →₀ M)
    (e : F.mapDomain f = G.mapDomain g) :
    ∃ T : α × β →₀ M, T.mapDomain Prod.fst = F ∧ T.mapDomain Prod.snd = G ∧ ∀ p ∈ T.support, f p.1 = g p.2 := by
  classical
  exact exists_coupling_of_matrices f g F G fun c => h.finset _ _ F G (by
    simpa only [mapDomain_eq_sum] using DFunLike.congr_fun e c)

theorem Transports.weightsGlue (h : Transports M) {n : ℕ} {σ : Fin n ≃ ι} (hσ : RunningIntersection fun k => U (σ k)) :
    WeightsGlue (V := V) M Set.univ U := by
  classical
  intro w hA hc
  by_cases h0 : ∀ i, w i = 0
  · exact ⟨0, by simp, fun i => by simp [h0 i]⟩
  push Not at h0
  obtain ⟨i₀, h0⟩ := h0
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.2 h0
  obtain ⟨g₀, -⟩ := hA i₀ hx₀
  suffices key : ∀ k ≤ n, ∃ W : (∀ p, V p) →₀ M, ∀ j : Fin n, j.val < k → W.mapDomain (res (U (σ j))) = w (σ j) by
    obtain ⟨W, hW⟩ := key n le_rfl
    exact ⟨W, Set.subset_univ _, σ.surjective.forall.2 fun j => hW j j.2⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    let q : Fin n := ⟨k, hk⟩
    -- `y` on the window `q` and `g` elsewhere
    let put (r : (∀ p, V p) × ∀ p : U (σ q), V p) : ∀ p, V p := fun p => if h : p ∈ U (σ q) then r.2 ⟨p, h⟩ else r.1 p
    have hput r : res (U (σ q)) (put r) = r.2 := funext fun p => dite_eq_left p.2
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · refine ⟨(w (σ q)).mapDomain fun y => put (g₀, y), fun j hj => ?_⟩
      obtain rfl : j = q := Fin.ext (Nat.lt_one_iff.1 hj)
      rw [← Finsupp.mapDomain_comp]
      exact (Finsupp.mapDomain_congr fun y _ => hput (g₀, y)).trans Finsupp.mapDomain_id
    obtain ⟨W, hW⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨m, hm, hqm⟩ := hσ q hpos
    obtain ⟨T, h1, h2, hT⟩ := h.exists_coupling (res (U (σ m) ∩ U (σ q))) (resSub Set.inter_subset_right) W
      (w (σ q)) (by
      rw [← hc, ← hW m hm, ← Finsupp.mapDomain_comp]
      rfl)
    refine ⟨T.mapDomain put, fun j hj => ?_⟩
    rw [← Finsupp.mapDomain_comp]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · rw [← hW j hj, ← h1, ← Finsupp.mapDomain_comp]
      refine Finsupp.mapDomain_congr fun r hr => funext fun p => ?_
      by_cases hp : p.1 ∈ U (σ q)
      · exact (dite_eq_left hp).trans (congrFun (hT r hr) ⟨p, hqm p hp ⟨j, hj, p.2⟩, hp⟩).symm
      · exact dite_eq_right hp
    · obtain rfl : j = q := Fin.ext hj
      rw [← h2]
      exact Finsupp.mapDomain_congr fun r _ => hput r

omit [Subsingleton (AddUnits M)] in
theorem exists_whole_of_pairs [∀ p, Nonempty (V p)] (h : WeightsGlue (V := V) M Set.univ U)
    {w : ∀ i, (∀ p : U i, V p) →₀ M}
    (hw : ∀ i j, ∃ W : (∀ p, V p) →₀ M, W.mapDomain (res (U i)) = w i ∧ W.mapDomain (res (U j)) = w j) :
    ∃ W : (∀ p, V p) →₀ M, ∀ i, W.mapDomain (res (U i)) = w i := by
  classical
  refine (h w (fun i x _ => ?_) fun i j => ?_).imp fun _ => And.right
  · obtain ⟨g⟩ : Nonempty (∀ p, V p) := inferInstance
    exact ⟨fun p => if h : p ∈ U i then x ⟨p, h⟩ else g p, trivial, funext fun p => dite_eq_left p.2⟩
  · obtain ⟨W, hi, hj⟩ := hw i j
    rw [← hi, ← hj, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

theorem running_path : RunningIntersection path := by
  intro k hk
  refine ⟨⟨k - 1, by omega⟩, Nat.sub_lt hk one_pos, fun p hp ⟨j, hj, hp'⟩ => ?_⟩
  simp only [path, Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
  omega

theorem transports_of_path (h : ∀ w : ∀ k, (path k → ℕ) →₀ M,
    (∀ i j, ∃ W : (Fin 4 → ℕ) →₀ M, W.mapDomain (res (path i)) = w i ∧ W.mapDomain (res (path j)) = w j) →
      ∃ W : (Fin 4 → ℕ) →₀ M, ∀ k, W.mapDomain (res (path k)) = w k) : Transports M := by
  classical
  intro m n b c hbc
  -- rows are read at place `0` where place `1` is `0`, and at place `3` where place `2` is `1`; columns the other way
  obtain ⟨W, hW⟩ : ∃ W : (ℕ → Fin 4 → ℕ) → (ℕ → Fin 4 → ℕ) → (Fin 4 → ℕ) →₀ M, ∀ f g, W f g =
      ∑ i : Fin (m + 1), .single (f i) (b i) + ∑ j : Fin (n + 1), .single (g j) (c j) := ⟨_, fun _ _ => rfl⟩
  let A := W (fun i => ![i, 0, 0, 0]) fun j => ![j, 1, 1, 0]
  let B := W (fun i => ![0, 1, 1, i]) fun j => ![0, 0, 0, j]
  let C := W (fun i => ![i, 0, 1, i]) fun j => ![j, 1, 0, j]
  have eq k {x y : Fin 4 → ℕ} : res (path k) x = res (path k) y ↔ x k.castSucc = y k.castSucc ∧ x k.succ = y k.succ :=
    res_eq_iff.trans (by simp [path])
  have map (k f g) : (W f g).mapDomain (res (path k)) = ∑ i : Fin (m + 1), .single (res (path k) (f i)) (b i) +
      ∑ j : Fin (n + 1), .single (res (path k) (g j)) (c j) := by
    simp [hW, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  have same k {f g f' g'} (hf : ∀ i, res (path k) (f i) = res (path k) (f' i))
      (hg : ∀ j, res (path k) (g j) = res (path k) (g' j)) :
      (W f g).mapDomain (res (path k)) = (W f' g').mapDomain (res (path k)) := by
    simp only [map, hf, hg]
  have h0 : C.mapDomain (res (path 0)) = A.mapDomain (res (path 0)) :=
    same 0 (fun i => (eq 0).2 ⟨rfl, rfl⟩) fun j => (eq 0).2 ⟨rfl, rfl⟩
  have h2 : C.mapDomain (res (path 2)) = B.mapDomain (res (path 2)) :=
    same 2 (fun i => (eq 2).2 ⟨rfl, rfl⟩) fun j => (eq 2).2 ⟨rfl, rfl⟩
  have h1 : B.mapDomain (res (path 1)) = A.mapDomain (res (path 1)) := by
    let x (e : ℕ) : Fin 4 → ℕ := ![0, e, e, 0]
    calc B.mapDomain (res (path 1)) = (W (fun _ => x 1) fun _ => x 0).mapDomain (res (path 1)) :=
          same 1 (fun i => (eq 1).2 ⟨rfl, rfl⟩) fun j => (eq 1).2 ⟨rfl, rfl⟩
      _ = (W (fun _ => x 0) fun _ => x 1).mapDomain (res (path 1)) := by
          simp only [map, ← Finsupp.single_finsetSum]
          rw [hbc, add_comm]
      _ = A.mapDomain (res (path 1)) := same 1 (fun i => (eq 1).2 ⟨rfl, rfl⟩) fun j => (eq 1).2 ⟨rfl, rfl⟩
  obtain ⟨Y, hY⟩ := h (fun k => (![A, A, C] k).mapDomain (res (path k))) fun i j => by
    fin_cases i <;> fin_cases j
    exacts [⟨A, rfl, rfl⟩, ⟨A, rfl, rfl⟩, ⟨C, h0, rfl⟩, ⟨A, rfl, rfl⟩, ⟨A, rfl, rfl⟩, ⟨B, h1, h2.symm⟩,
      ⟨C, rfl, h0⟩, ⟨B, h2.symm, h1⟩, ⟨C, rfl, rfl⟩]
  have supp k {f g} (e : Y.mapDomain (res (path k)) = (W f g).mapDomain (res (path k))) {y} (hy : y ∈ Y.support) :
      (∃ i : Fin (m + 1), res (path k) y = res (path k) (f i)) ∨
        ∃ j : Fin (n + 1), res (path k) y = res (path k) (g j) := by
    have hy : res (path k) y ∈ ((W f g).mapDomain (res (path k))).support := by
      rw [← e, Finsupp.mapDomain_support_of_subsingletonAddUnits]; exact Finset.mem_image_of_mem _ hy
    rw [map] at hy
    refine (Finset.mem_union.1 (Finsupp.support_add hy)).imp (fun h => ?_) fun h => ?_ <;>
      obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h) <;>
      exact ⟨i, by simpa using Finsupp.support_single_subset h⟩
  have key {y} (hy : y ∈ Y.support) : (y 1 = 0 ↔ y 2 = 0) ∧
      (y 1 = 0 → (∃ i : Fin (m + 1), y 0 = i) ∧ ∃ j : Fin (n + 1), y 3 = j) := by
    have s0 := supp 0 (hY 0) hy
    have s1 := supp 1 (hY 1) hy
    have s2 := supp 2 (hY 2) hy
    simp only [eq] at s0 s1 s2
    have s0 : (∃ i : Fin (m + 1), y 0 = i ∧ y 1 = 0) ∨ ∃ j : Fin (n + 1), y 0 = j ∧ y 1 = 1 := s0
    have s1 : (∃ i : Fin (m + 1), y 1 = 0 ∧ y 2 = 0) ∨ ∃ j : Fin (n + 1), y 1 = 1 ∧ y 2 = 1 := s1
    have s2 : (∃ i : Fin (m + 1), y 2 = 1 ∧ y 3 = i) ∨ ∃ j : Fin (n + 1), y 2 = 0 ∧ y 3 = j := s2
    have h12 : y 1 = 0 ↔ y 2 = 0 := by
      obtain ⟨-, h, h'⟩ | ⟨-, h, h'⟩ := s1 <;> simp [h, h']
    refine ⟨h12, fun h => ⟨?_, ?_⟩⟩
    · obtain ⟨i, h, -⟩ | ⟨-, -, h'⟩ := s0
      exacts [⟨i, h⟩, by omega]
    · obtain ⟨-, h', -⟩ | ⟨j, -, h'⟩ := s2
      exacts [by omega, ⟨j, h'⟩]
  have ext4 {y : Fin 4 → ℕ} {i j : ℕ} (h0 : i = y 0) (h1 : y 1 = 0) (h2 : y 2 = 0) (h3 : j = y 3) :
      ![i, 0, 0, j] = y := by
    funext p; fin_cases p <;> simp [*]
  refine ⟨fun i j => Y ![i, 0, 0, j], fun i => ?_, fun j => ?_⟩
  · have e := DFunLike.congr_fun (hY 0) (res (path 0) ![i.val, 0, 0, 0])
    have hr : (A.mapDomain (res (path 0))) (res (path 0) ![i.val, 0, 0, 0]) = b i := by
      simp [A, map, Finsupp.single_apply, eq, Fin.val_inj]
    refine Eq.trans ?_ (e.trans hr)
    rw [Finsupp.mapDomain_apply_eq_sum]
    refine Finset.sum_bij_ne_zero (fun j _ _ => ![i, 0, 0, j]) (fun j _ hj => ?_) (fun j _ _ j' _ _ e => ?_)
      (fun y hy _ => ?_) fun _ _ _ => rfl
    · exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hj, (eq 0).2 ⟨rfl, rfl⟩⟩
    · exact Fin.ext (congrFun e 3)
    · obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
      obtain ⟨hi, h1⟩ : y 0 = i ∧ y 1 = 0 := (eq 0).1 h
      obtain ⟨-, j, hj⟩ := (key hy).2 h1
      have := ext4 hi.symm h1 ((key hy).1.1 h1) hj.symm
      exact ⟨j, Finset.mem_univ _, (congrArg Y this).trans_ne (Finsupp.mem_support_iff.1 hy), this⟩
  · have e := DFunLike.congr_fun (hY 2) (res (path 2) ![0, 0, 0, j.val])
    have hr : (C.mapDomain (res (path 2))) (res (path 2) ![0, 0, 0, j.val]) = c j := by
      simp [C, map, Finsupp.single_apply, eq, Fin.val_inj]
    refine Eq.trans ?_ (e.trans hr)
    rw [Finsupp.mapDomain_apply_eq_sum]
    refine Finset.sum_bij_ne_zero (fun i _ _ => ![i, 0, 0, j]) (fun i _ hi => ?_) (fun i _ _ i' _ _ e => ?_)
      (fun y hy _ => ?_) fun _ _ _ => rfl
    · exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hi, (eq 2).2 ⟨rfl, rfl⟩⟩
    · exact Fin.ext (congrFun e 0)
    · obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
      obtain ⟨h2, hj⟩ : y 2 = 0 ∧ y 3 = j := (eq 2).1 h
      have h1 := (key hy).1.2 h2
      obtain ⟨⟨i, hi⟩, -⟩ := (key hy).2 h1
      have := ext4 hi.symm h1 h2 hj.symm
      exact ⟨i, Finset.mem_univ _, (congrArg Y this).trans_ne (Finsupp.mem_support_iff.1 hy), this⟩

theorem transports_tfae : List.TFAE [Transports M,
    ∀ {P ι : Type} {V : P → Type} {U : ι → Set P} (n : ℕ) (σ : Fin n ≃ ι), (RunningIntersection fun k => U (σ k)) →
      WeightsGlue (V := V) M Set.univ U,
    ∀ w : ∀ k, (path k → ℕ) →₀ M,
      (∀ i j, ∃ W : (Fin 4 → ℕ) →₀ M, W.mapDomain (res (path i)) = w i ∧ W.mapDomain (res (path j)) = w j) →
        ∃ W : (Fin 4 → ℕ) →₀ M, ∀ k, W.mapDomain (res (path k)) = w k] := by
  tfae_have 1 → 2 := fun h _ _ _ _ _ _ hσ => h.weightsGlue hσ
  tfae_have 2 → 3 := fun h _ hw => exists_whole_of_pairs (h 3 (.refl _) running_path) hw
  tfae_have 3 → 1 := transports_of_path
  tfae_finish

theorem weightsGlue_univ_iff_of_transports [Nontrivial M] (h : Transports M) [Finite ι] [∀ p, Nontrivial (V p)] :
    WeightsGlue (V := V) M Set.univ U ↔ ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) :=
  ⟨fun h => exists_order_of_weights (V := V) (M := M) fun _ hw => exists_whole_of_pairs h hw,
    fun ⟨_, _, hσ⟩ => h.weightsGlue hσ⟩

end Transportation

section Ordered

variable {M : Type} [AddCommMonoid M] [LinearOrder M] [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M]

theorem transports_of_linearOrder : Transports M :=
  transports_of_path fun _ hw => exists_whole_of_pairs (weightsGlue_of_glue (glue_of_jd running_path fun g _ =>
    ⟨g, trivial, fun _ _ => rfl⟩)) hw

theorem weightsGlue_univ_iff [Nontrivial M] [Finite ι] [∀ p, Nontrivial (V p)] :
    WeightsGlue (V := V) M Set.univ U ↔
      ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) :=
  weightsGlue_univ_iff_of_transports transports_of_linearOrder

end Ordered

/-! ## Weights up to nonzero factors -/

section Factors

variable {K : Type} [CommSemiring K]

/-- Some nonzero multiple of `F` is a nonzero multiple of `G`. -/
def Proportional {α : Type} (F G : α →₀ K) : Prop := ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a • F = b • G

theorem Proportional.symm {α : Type} {F G : α →₀ K} : Proportional F G → Proportional G F :=
  fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h.symm⟩

theorem Proportional.map {α β : Type} {F G : α →₀ K} (h : Proportional F G) (f : α → β) :
    Proportional (F.mapDomain f) (G.mapDomain f) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a, b, ha, hb, by rw [← Finsupp.mapDomain_smul, h, Finsupp.mapDomain_smul]⟩

variable [NoZeroDivisors K]

theorem Proportional.trans {α : Type} {F G H : α →₀ K} (h : Proportional F G) (h' : Proportional G H) :
    Proportional F H := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨c, d, hc, hd, h'⟩ := h'
  exact ⟨c * a, b * d, mul_ne_zero hc ha, mul_ne_zero hb hd, by rw [mul_smul, h, smul_comm, h', mul_smul]⟩

theorem Proportional.support_eq {α : Type} {F G : α →₀ K} (h : Proportional F G) : F.support = G.support := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  ext x
  have := DFunLike.congr_fun h x
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  simp only [Finsupp.mem_support_iff, ne_eq]
  rw [← mul_eq_zero_iff_left ha, this, mul_eq_zero_iff_left hb]

variable [Nontrivial K] [Subsingleton (AddUnits K)]

theorem exists_coupling_up_to_factor {α β γ : Type} (f : α → γ) (g : β → γ) (F : α →₀ K) (G : β →₀ K)
    (e : F.mapDomain f = G.mapDomain g) :
    ∃ N : K, N ≠ 0 ∧ ∃ T : α × β →₀ K,
      T.mapDomain Prod.fst = N • F ∧ T.mapDomain Prod.snd = N • G ∧ ∀ p ∈ T.support, f p.1 = g p.2 := by
  classical
  -- over the common marginal value `H c` take the products `F a * G b`, times the other values of `H`
  let H := F.mapDomain f
  let N := ∏ c ∈ H.support, H c
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => Finsupp.mem_support_iff.1 hc
  have hF : (N • F).support = F.support := Finset.ext fun a => by simp [hN]
  have hG : (N • G).support = G.support := Finset.ext fun b => by simp [hN]
  refine ⟨N, hN, exists_coupling_of_matrices f g _ _ fun c => ?_⟩
  simp only [hF, hG, Finsupp.smul_apply, smul_eq_mul]
  have sF : ∑ a ∈ F.support with f a = c, F a = H c := (mapDomain_eq_sum f F c).symm
  have sG : ∑ b ∈ G.support with g b = c, G b = H c := (mapDomain_eq_sum g G c).symm.trans (DFunLike.congr_fun e c).symm
  have hc {s : K} (h : s ≠ 0) (hs : H c = 0 → s = 0) : H c * ∏ d ∈ H.support.erase c, H d = N :=
    Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 (mt hs h))
  refine ⟨fun a b => F a * G b * ∏ d ∈ H.support.erase c, H d, fun a ha => ?_, fun b hb => ?_⟩
  · rw [← Finset.sum_mul, ← Finset.mul_sum, sG, mul_assoc, mul_comm,
      hc (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 ha).1) fun h => Finset.sum_eq_zero_iff.1 (sF.trans h) a ha]
  · rw [← Finset.sum_mul, ← Finset.sum_mul, sF, mul_right_comm,
      hc (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hb).1) fun h => Finset.sum_eq_zero_iff.1 (sG.trans h) b hb]

theorem exists_whole_up_to_factors [∀ p, Nonempty (V p)] {n : ℕ} {σ : Fin n ≃ ι}
    (hσ : RunningIntersection fun k => U (σ k)) {w : ∀ i, (∀ p : U i, V p) →₀ K}
    (hw : ∀ i j, Proportional ((w i).mapDomain (resSub (Set.inter_subset_left : U i ∩ U j ⊆ U i)))
      ((w j).mapDomain (resSub (Set.inter_subset_right : U i ∩ U j ⊆ U j)))) :
    ∃ W : (∀ p, V p) →₀ K, ∀ i, Proportional (W.mapDomain (res (U i))) (w i) := by
  classical
  obtain ⟨g₀⟩ : Nonempty (∀ p, V p) := inferInstance
  suffices key : ∀ k ≤ n, ∃ W : (∀ p, V p) →₀ K, ∀ j : Fin n, j.val < k →
      Proportional (W.mapDomain (res (U (σ j)))) (w (σ j)) by
    obtain ⟨W, hW⟩ := key n le_rfl
    exact ⟨W, σ.surjective.forall.2 fun j => hW j j.2⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    let q : Fin n := ⟨k, hk⟩
    -- `y` on the window `q` and `g` elsewhere
    let put (r : (∀ p, V p) × ∀ p : U (σ q), V p) : ∀ p, V p := fun p => if h : p ∈ U (σ q) then r.2 ⟨p, h⟩ else r.1 p
    have hput r : res (U (σ q)) (put r) = r.2 := funext fun p => dite_eq_left p.2
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · refine ⟨(w (σ q)).mapDomain fun y => put (g₀, y), fun j hj => ?_⟩
      obtain rfl : j = q := Fin.ext (Nat.lt_one_iff.1 hj)
      rw [← Finsupp.mapDomain_comp]
      exact ⟨1, 1, one_ne_zero, one_ne_zero, congrArg _
        ((Finsupp.mapDomain_congr fun y _ => hput (g₀, y)).trans Finsupp.mapDomain_id)⟩
    obtain ⟨W, hW⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨m, hm, hqm⟩ := hσ q hpos
    obtain ⟨a, b, ha, hb, e⟩ := ((hW m hm).map (resSub (Set.inter_subset_left : U (σ m) ∩ U (σ q) ⊆ _))).trans
      (hw (σ m) (σ q))
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_smul] at e
    obtain ⟨N, hN, T, h1, h2, hT⟩ := exists_coupling_up_to_factor (res (U (σ m) ∩ U (σ q)))
      (resSub Set.inter_subset_right) (a • W) (b • w (σ q)) e
    refine ⟨T.mapDomain put, fun j hj => ?_⟩
    rw [← Finsupp.mapDomain_comp]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · refine Proportional.trans ?_ (hW j hj)
      refine ⟨1, N * a, one_ne_zero, mul_ne_zero hN ha, ?_⟩
      rw [one_smul, ← Finsupp.mapDomain_smul, mul_smul, ← h1, ← Finsupp.mapDomain_comp]
      refine Finsupp.mapDomain_congr fun r hr => funext fun p => ?_
      by_cases hp : p.1 ∈ U (σ q)
      · exact (dite_eq_left hp).trans (congrFun (hT r hr) ⟨p, hqm p hp ⟨j, hj, p.2⟩, hp⟩).symm
      · exact dite_eq_right hp
    · obtain rfl : j = q := Fin.ext hj
      refine ⟨1, N * b, one_ne_zero, mul_ne_zero hN hb, ?_⟩
      rw [one_smul, mul_smul, ← h2]
      exact Finsupp.mapDomain_congr fun r _ => hput r

theorem wholes_up_to_factors_iff [Finite ι] [∀ p, Nontrivial (V p)] :
    (∀ w : ∀ i, (∀ p : U i, V p) →₀ K,
      (∀ i j, ∃ W : (∀ p, V p) →₀ K, Proportional (W.mapDomain (res (U i))) (w i) ∧
        Proportional (W.mapDomain (res (U j))) (w j)) →
      ∃ W : (∀ p, V p) →₀ K, ∀ i, Proportional (W.mapDomain (res (U i))) (w i)) ↔
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  have refl {α : Type} {F G : α →₀ K} (h : F = G) : Proportional F G := ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h]⟩
  refine ⟨fun h => exists_order_of_supports (V := V) (M := K) fun w hw => ?_, fun ⟨n, σ, hσ⟩ w hw =>
    exists_whole_up_to_factors hσ fun i j => ?_⟩
  · exact (h w fun i j => (hw i j).imp fun _ h => ⟨refl h.1, refl h.2⟩).imp fun _ hW i => (hW i).support_eq
  · obtain ⟨W, hi, hj⟩ := hw i j
    refine (hi.map (resSub Set.inter_subset_left)).symm.trans (Proportional.trans (refl ?_)
      (hj.map (resSub Set.inter_subset_right)))
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

end Factors

end Cascade.Form.Glue.Windows.AcyclicWindows
