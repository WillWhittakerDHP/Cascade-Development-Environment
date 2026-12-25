import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# When the possible records of several observers combine

Of each of finitely many observers a set `R i` of possible records is given.  They agree in pairs when every possible
record of one observer agrees, on what both watch, with some possible record of any other (`PossiblePairwise`); they
combine when every possible record belongs to one history compatible with everybody (`PossibleCombine`).

**The criterion.**  Possible records that agree in pairs always combine exactly when the observers can be ordered so
that each shares with the earlier ones only kinds watched by a single earlier one (`possiblePairsSuffice_iff`): running
intersection (`Form.Glue.Windows.JoinDependency.RunningIntersection`).  Otherwise there are finite nonempty sets of
possible records that agree in pairs and leave no history compatible with everybody (`exists_no_history`), so the
criterion is the same if every `R i` is finite (`possiblePairsSuffice_iff_finite`).

**By kinds.**  Join two kinds when some observer watches both (`Together`).  Running intersection holds for some
order exactly when this graph has no induced cycle of length at least 4 and any two or more kinds that are
pairwise watched together are all watched by one observer (`exists_order_iff_cliques`): the theorem of Beeri,
Fagin, Maier and Yannakakis (1983) that a hypergraph is acyclic exactly when it is chordal and conformal.
`exists_simplicial` is Dirac's lemma on graphs with no induced cycle of length at least 4.

**Known records.**  Possible records that agree in pairs always combine exactly when known records that agree in pairs
always have a common history (`pairwise_suffices_iff`) and any four or more kinds pairwise watched together are
watched whole by one observer (`possiblePairsSuffice_iff_known`).  For `n ≥ 4` observers, each watching all but one of
`n` kinds, a different one each, known records that agree in pairs have a common history
(`Examples.pairwise_suffices_missing_one`) and possible records that agree in pairs need not combine
(`Examples.not_possiblePairsSuffice_missing_one`); `Examples.FourRecords` shows this for `n = 4` with two possible
records each.  With three observers the two criteria agree (`Examples.possiblePairsSuffice_three`).  A further
observer can make the criterion hold (`Examples.possiblePairsSuffice_triangle_with_witness`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.PossibleRecords

open CommonHistory OrderedCuts
open Form.Glue.Windows.JoinDependency (RunningIntersection)

variable {L ι : Type}

/-- `R i` consists of records observer `i` can make: they contain only kinds it watches. -/
def PossibleWithin (A : ι → L → Prop) (R : ι → Set (List L)) : Prop :=
  ∀ i, ∀ u ∈ R i, ∀ x ∈ u, A i x

/-- Every possible record of one observer agrees, on what both watch, with some possible record of
any other. -/
def PossiblePairwise (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (R : ι → Set (List L)) : Prop :=
  ∀ i j, ∀ u ∈ R i, ∃ v ∈ R j, proj (A j) u = proj (A i) v

/-- Every possible record of any observer belongs to a history all the observers could have
recorded. -/
def PossibleCombine (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (R : ι → Set (List L)) : Prop :=
  ∀ i, ∀ u ∈ R i, ∃ w, proj (A i) w = u ∧ ∀ j, proj (A j) w ∈ R j

/-- Possible records that agree in pairs always combine. -/
def PossiblePairsSuffice (A : ι → L → Prop) [∀ i, DecidablePred (A i)] : Prop :=
  ∀ R, PossibleWithin A R → PossiblePairwise A R → PossibleCombine A R

/-- The kinds each observer watches, as sets. -/
abbrev watched (A : ι → L → Prop) (i : ι) : Set L := {x | A i x}

/-! ## Running intersection suffices -/

section Enough

theorem exists_extend {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {e k : ι} {S : Set ι}
    (hk : k ∈ S) (hear : ∀ j ∈ S, ∀ x, A e x → A j x → A k x) {w t : List L}
    (hw : ∀ x ∈ w, ∃ j ∈ S, A j x) (ht : ∀ x ∈ t, A e x)
    (h : proj (A e) (proj (A k) w) = proj (A k) t) :
    ∃ w', (∀ x ∈ w', A e x ∨ ∃ j ∈ S, A j x) ∧ proj (A e) w' = t ∧
      ∀ j ∈ S, proj (A j) w' = proj (A j) w := by
  classical
  let U : L → Prop := fun x => ∃ j ∈ S, A j x
  have agree : proj (A e) w = proj U t := by
    rw [proj_congr U (A k) fun x hx =>
      ⟨fun ⟨j, hj, hx'⟩ => hear j hj x (ht x hx) hx', fun hx' => ⟨k, hk, hx'⟩⟩, ← h]
    refine (proj_proj_of_imp _ _ fun x hx he => ?_).symm
    obtain ⟨j, hj, hx'⟩ := hw x hx
    exact hear j hj x he hx'
  obtain ⟨m, hmU, hme⟩ := (exists_merge_iff U (A e) w t hw ht).2 agree
  let V : L → Prop := fun x => A e x ∨ U x
  refine ⟨proj V m, fun x hx => ((mem_proj _).1 hx).2, ?_, fun j hj => ?_⟩
  · rw [proj_proj_of_imp _ _ fun x _ hx => Or.inl hx, hme]
  · rw [proj_proj_of_imp _ _ fun x _ hx => Or.inr ⟨j, hj, hx⟩, ← hmU,
      proj_proj_of_imp _ _ fun x _ hx => ⟨j, hj, hx⟩]

theorem exists_history_before {n : ℕ} {A : Fin n → L → Prop} [∀ i, DecidablePred (A i)]
    {R : Fin n → Set (List L)} (hA : RunningIntersection (watched A)) (hR : PossibleWithin A R)
    (hp : PossiblePairwise A R) : ∀ k ≤ n, ∀ i : Fin n, i.val < k → ∀ u ∈ R i,
      ∃ w, (∀ x ∈ w, ∃ j ∈ {j : Fin n | j.val < k}, A j x) ∧ proj (A i) w = u ∧
        ∀ j ∈ {j : Fin n | j.val < k}, proj (A j) w ∈ R j := by
  intro k
  induction k with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro hkn i hi u hu
    let K : Fin n := ⟨k, hkn⟩
    have split : ∀ j : Fin n, j.val < k + 1 → j = K ∨ j.val < k := fun j hj =>
      (Nat.lt_succ_iff_lt_or_eq.1 hj).symm.imp_left Fin.ext
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have only : ∀ j : Fin n, j.val < k + 1 → j = i := fun j hj => Fin.ext (by omega)
      have hw := proj_of_all (A i) (hR i u hu)
      exact ⟨u, fun x hx => ⟨i, hi, hR i u hu x hx⟩, hw, fun j hj => by
        rw [only j hj, hw]; exact hu⟩
    obtain ⟨m, hm, hmem⟩ := hA K hk0
    have hear : ∀ j ∈ {j : Fin n | j.val < k}, ∀ x, A K x → A j x → A m x :=
      fun j hj x hx hjx => hmem x hx ⟨j, hj, hjx⟩
    -- merge a record of `K` into a history of the earlier observers
    have finish : ∀ w, (∀ x ∈ w, ∃ j ∈ {j : Fin n | j.val < k}, A j x) →
        (∀ j ∈ {j : Fin n | j.val < k}, proj (A j) w ∈ R j) → ∀ t ∈ R K,
        proj (A K) (proj (A m) w) = proj (A m) t →
        ∃ w', (∀ x ∈ w', ∃ j ∈ {j : Fin n | j.val < k + 1}, A j x) ∧ proj (A K) w' = t ∧
          (∀ j ∈ {j : Fin n | j.val < k}, proj (A j) w' = proj (A j) w) ∧
          ∀ j ∈ {j : Fin n | j.val < k + 1}, proj (A j) w' ∈ R j := by
      intro w hwl hwR t ht h
      obtain ⟨w', h1, h2, h3⟩ := exists_extend hm hear hwl (hR K t ht) h
      refine ⟨w', fun x hx => ?_, h2, h3, fun j hj => ?_⟩
      · rcases h1 x hx with hx | ⟨j, hj, hx⟩
        · exact ⟨K, Nat.lt_succ_self k, hx⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
      · rcases split j hj with rfl | hj
        · rwa [h2]
        · rw [h3 j hj]; exact hwR j hj
    rcases split i hi with rfl | hi
    · obtain ⟨v, hv, huv⟩ := hp K m u hu
      obtain ⟨w, hwl, hwm, hwR⟩ := ih (Nat.le_of_succ_le hkn) m hm v hv
      obtain ⟨w', h1, h2, -, h4⟩ := finish w hwl hwR u hu (by rw [hwm, huv])
      exact ⟨w', h1, h2, h4⟩
    · obtain ⟨w, hwl, hwi, hwR⟩ := ih (Nat.le_of_succ_le hkn) i hi u hu
      obtain ⟨t, ht, hmt⟩ := hp m K _ (hwR m hm)
      obtain ⟨w', h1, -, h3, h4⟩ := finish w hwl hwR t ht hmt
      exact ⟨w', h1, (h3 i hi).trans hwi, h4⟩

theorem possiblePairsSuffice_of_runningIntersection {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {n : ℕ}
    (σ : Fin n ≃ ι) (hA : RunningIntersection fun k => watched A (σ k)) : PossiblePairsSuffice A := by
  intro R hR hp i u hu
  obtain ⟨k, rfl⟩ := σ.surjective i
  obtain ⟨w, -, h1, h2⟩ := exists_history_before (A := fun k => A (σ k)) (R := fun k => R (σ k))
    hA (fun k => hR (σ k)) (fun a b => hp (σ a) (σ b)) n le_rfl k k.isLt u hu
  refine ⟨w, h1, fun j => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective j
  exact h2 j j.isLt

end Enough

/-! ## Adding observers last -/

section Ears

variable {A : ι → L → Prop}

theorem runningIntersection_snoc {n : ℕ} {U : Fin (n + 1) → Set L}
    (h : RunningIntersection fun k : Fin n => U k.castSucc) {m : Fin n}
    (hm : ∀ j : Fin n, ∀ x ∈ U (Fin.last n), x ∈ U j.castSucc → x ∈ U m.castSucc) :
    RunningIntersection U := by
  intro k hk
  induction k using Fin.lastCases with
  | last =>
    refine ⟨m.castSucc, m.isLt, fun x hx ⟨j, hj, hjx⟩ => ?_⟩
    exact hm ⟨j.val, hj⟩ x hx hjx
  | cast k =>
    obtain ⟨m', hm', hmem⟩ := h k hk
    refine ⟨m'.castSucc, hm', fun x hx ⟨j, hj, hjx⟩ => hmem x hx ⟨⟨j.val, ?_⟩, hj, hjx⟩⟩
    exact lt_trans hj k.isLt

theorem exists_order_of_ears {P : Finset ι → Prop} [DecidableEq ι]
    (ear : ∀ s, P s → s.Nontrivial → ∃ i ∈ s, ∃ k ∈ s, k ≠ i ∧ ∀ j ∈ s, j ≠ i → ∀ x, A i x → A j x → A k x)
    (erase : ∀ s, P s → ∀ i, ∀ k ∈ s, k ≠ i → (∀ j ∈ s, j ≠ i → ∀ x, A i x → A j x → A k x) → P (s.erase i)) :
    ∀ s, P s → ∃ (n : ℕ) (e : Fin n → ι), Function.Injective e ∧ (∀ i, i ∈ s ↔ ∃ k, e k = i) ∧
      RunningIntersection fun k => watched A (e k) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro h
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, Fin.elim0, fun a => a.elim0, by simp, fun k => k.elim0⟩
    rcases hne.exists_eq_singleton_or_nontrivial with ⟨i, rfl⟩ | hs
    · exact ⟨1, fun _ => i, fun _ _ _ => Subsingleton.elim _ _, by simp [eq_comm],
        fun k hk => absurd k.isLt (by omega)⟩
    obtain ⟨i, hi, k, hk, hki, hear⟩ := ear s h hs
    obtain ⟨n, e, he, hes, hrun⟩ := ih _ (Finset.erase_ssubset hi) (erase s h i k hk hki hear)
    have hmem : ∀ a, e a ∈ s ∧ e a ≠ i := fun a =>
      (Finset.mem_erase.1 ((hes _).2 ⟨a, rfl⟩)).symm
    obtain ⟨m, rfl⟩ := (hes k).1 (Finset.mem_erase.2 ⟨hki, hk⟩)
    refine ⟨n + 1, Fin.snoc e i, Fin.snoc_injective_iff.2 ⟨he, fun ⟨a, ha⟩ => (hmem a).2 ha⟩,
      fun j => ?_, runningIntersection_snoc (m := m) (by simpa using hrun) ?_⟩
    · rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hes, Finset.mem_erase]
      by_cases hji : j = i
      · simp [hji, hi]
      · simp [hji, Ne.symm hji]
    · intro j x hx hjx
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hx hjx ⊢
      exact hear (e j) (hmem j).1 (hmem j).2 x hx hjx

theorem exists_test_kinds [Finite ι] (A : ι → L → Prop) : ∃ V : Finset L,
    ∀ i j k, (∀ x ∈ V, A i x → A j x → A k x) → ∀ x, A i x → A j x → A k x := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ t : ι × ι × ι, ∃ F : Finset L, (∀ x ∈ F, A t.1 x → A t.2.1 x → A t.2.2 x) →
      ∀ x, A t.1 x → A t.2.1 x → A t.2.2 x := fun t => by
    by_cases ht : ∀ x, A t.1 x → A t.2.1 x → A t.2.2 x
    · exact ⟨∅, fun _ => ht⟩
    · push Not at ht
      obtain ⟨x, h1, h2, h3⟩ := ht
      exact ⟨{x}, fun h => absurd (h x (Finset.mem_singleton_self x) h1 h2) h3⟩
  choose F hF using h
  exact ⟨Finset.univ.biUnion F, fun i j k h => hF (i, j, k) fun x hx =>
    h x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)⟩

end Ears

/-! ## An observer of all shared kinds; known records -/

section Consequences

variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)]

theorem possiblePairsSuffice_of_hub [Finite ι] (k : ι)
    (hk : ∀ i j, i ≠ j → ∀ x, A i x → A j x → A k x) : PossiblePairsSuffice A := by
  classical
  have := Fintype.ofFinite ι
  let σ := (Fintype.equivFin ι).symm
  have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨k⟩
  -- put `k` first, in any order
  refine possiblePairsSuffice_of_runningIntersection
    ((Equiv.swap ⟨0, h0⟩ (σ.symm k)).trans σ) fun a ha => ⟨⟨0, h0⟩, ha, ?_⟩
  rintro x hx ⟨j, hj, hjx⟩
  have := hk _ _ (fun e => hj.ne' (congrArg Fin.val (Equiv.injective _ e))) x hx hjx
  simpa using this

theorem PossiblePairsSuffice.known (h : PossiblePairsSuffice A) :
    ∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ := by
  intro u hu ha
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨[], fun j => isEmptyElim j⟩
  · obtain ⟨w, -, hw⟩ := h (fun i => {u i}) (by rintro i _ rfl; exact hu i)
      (by rintro i j _ rfl; exact ⟨_, rfl, ha i j⟩) i _ rfl
    exact ⟨w, fun j _ => hw j⟩

end Consequences

/-! ## The graph of kinds watched together

Running intersection as a condition on the graph `Together A`. -/

section Simplicial
variable {G : SimpleGraph L} {N : L → Prop} {x y : L}

/-- `n` steps along edges of `G` from `x` to `y`, all intermediate places in `N`. -/
private def Path (G : SimpleGraph L) (N : L → Prop) (x y : L) (n : ℕ) (p : ℕ → L) : Prop :=
  p 0 = x ∧ p n = y ∧ (∀ t < n, G.Adj (p t) (p (t + 1))) ∧ ∀ t, 0 < t → t < n → N (p t)

private theorem Path.shortcut {n : ℕ} {p : ℕ → L} (h : Path G N x y n p) {i j : ℕ} (hij : i + 1 < j)
    (hj : j ≤ n) (hadj : G.Adj (p i) (p j)) : ∃ m < n, ∃ q, Path G N x y m q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨n - (j - i - 1), by omega, fun t => if t ≤ i then p t else p (t + (j - i - 1)), by simp [h0], ?_,
    fun t ht => ?_, fun t ht ht' => ?_⟩
  · simp only [show ¬ n - (j - i - 1) ≤ i by omega, ite_false]
    rwa [show n - (j - i - 1) + (j - i - 1) = n by omega]
  · rcases lt_trichotomy t i with h | rfl | h
    · simpa only [h.le, Nat.succ_le_iff.2 h, ite_true] using h2 t (by omega)
    · simpa [show t + 1 + (j - t - 1) = j by omega] using hadj
    · simpa only [show ¬ t ≤ i by omega, show ¬ t + 1 ≤ i by omega, ite_false,
        show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega] using h2 (t + (j - i - 1)) (by omega)
  · dsimp only
    split
    · exact h3 t ht (by omega)
    · exact h3 _ (by omega) (by omega)

private theorem Path.snoc {n : ℕ} {p : ℕ → L} (h : Path G N x y n p) (hy : N y) {z : L} (hz : G.Adj y z) :
    ∃ m q, Path G N x z m q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨n + 1, fun t => if t ≤ n then p t else z, by simp [h0], by simp, fun t ht => ?_, fun t ht ht' => ?_⟩
  · rcases (Nat.lt_succ_iff.1 ht).eq_or_lt with rfl | h
    · simpa [h1] using hz
    · simpa only [h.le, Nat.succ_le_iff.2 h, ite_true] using h2 t h
  · simp only [Nat.lt_succ_iff.1 ht', ite_true]
    rcases (Nat.lt_succ_iff.1 ht').eq_or_lt with rfl | h
    · rwa [h1]
    · exact h3 t ht h

private theorem exists_induced_cycle {u : L} (hN : ∀ a, N a → a ≠ u ∧ ¬ G.Adj u a) (hx : G.Adj u x)
    (hy : G.Adj u y) (hxy : x ≠ y) (hna : ¬ G.Adj x y) (h : ∃ n p, Path G N x y n p) :
    ∃ n ≥ 4, Nonempty (SimpleGraph.cycleGraph n ↪g G) := by
  classical
  obtain ⟨p, hp⟩ := Nat.find_spec h
  have hmin : ∀ m < Nat.find h, ¬ ∃ q, Path G N x y m q := fun m hm => Nat.find_min h hm
  generalize Nat.find h = n at *
  have short : ∀ i j, i + 1 < j → j ≤ n → ¬ G.Adj (p i) (p j) := fun i j hij hj ha => by
    obtain ⟨m, hm, hq⟩ := hp.shortcut hij hj ha
    exact hmin m hm hq
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hn : 2 ≤ n := by
    by_contra hlt
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact hxy (h0.symm.trans h1)
    · exact hna (by simpa [h0, h1] using h2 0 one_pos)
  have hu : ∀ t ≤ n, p t ≠ u ∧ (G.Adj u (p t) ↔ t = 0 ∨ t = n) := fun t ht => by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp [h0, hx, hx.ne']
    rcases ht.eq_or_lt with rfl | h'
    · simp [h1, hy, hy.ne']
    · have := hN _ (h3 t h h')
      exact ⟨this.1, iff_of_false this.2 (by omega)⟩
  have inj : ∀ i j, i < j → j ≤ n → p i ≠ p j := fun i j hij hj e => by
    rcases hj.eq_or_lt with rfl | hj
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hxy (h0.symm.trans (e.trans h1))
      · exact (hN _ (h3 i hi hij)).2 (e ▸ h1 ▸ hy)
    · exact short i (j + 1) (by omega) hj (e ▸ h2 j hj)
  let c : ℕ → L := fun t => if t ≤ n then p t else u
  have cinj : ∀ i j, i < j → j < n + 2 → c i ≠ c j := fun i j hij hj => by
    by_cases h : j ≤ n
    · simpa [c, h, hij.le.trans h] using inj i j hij h
    · simpa [c, h, show i ≤ n by omega] using (hu i (by omega)).1
  have cadj : ∀ i j, i < j → j < n + 2 → (G.Adj (c i) (c j) ↔ j = i + 1 ∨ i = 0 ∧ j = n + 1) :=
    fun i j hij hj => by
      by_cases h : j ≤ n
      · simp only [c, h, hij.le.trans h, ite_true]
        refine ⟨fun ha => Or.inl ?_, ?_⟩
        · by_contra hne
          exact short i j (by omega) h ha
        · rintro (rfl | h')
          · exact h2 i h
          · omega
      · simp only [c, h, show i ≤ n by omega, ite_true, ite_false]
        rw [SimpleGraph.adj_comm, (hu i (by omega)).2]
        omega
  have cyc : ∀ i j : Fin (n + 2), i.val < j.val →
      ((SimpleGraph.cycleGraph (n + 2)).Adj i j ↔ j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = n + 1) := by
    intro i j hij
    have := i.isLt; have := j.isLt
    rw [SimpleGraph.cycleGraph_adj']
    simp only [Fin.sub_def]
    rw [Nat.mod_eq_of_lt (show n + 2 - j.val + i.val < n + 2 by omega),
      show n + 2 - i.val + j.val = j.val - i.val + (n + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hinj : Function.Injective fun i : Fin (n + 2) => c i := fun i j e => by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd e (cinj i j h j.isLt)
    · exact Fin.ext h
    · exact absurd e.symm (cinj j i h i.isLt)
  refine ⟨n + 2, by omega, ⟨⟨⟨_, hinj⟩, fun {i j} => ?_⟩⟩⟩
  change G.Adj (c i) (c j) ↔ _
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [cadj i j h j.isLt, cyc i j h]
  · obtain rfl := Fin.ext h
    simp
  · rw [SimpleGraph.adj_comm, cadj j i h i.isLt, SimpleGraph.adj_comm, cyc j i h]

theorem exists_simplicial (hG : ∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g G)) (V : Finset L) :
    ∀ u ∈ V, (∃ w ∈ V, w ≠ u ∧ ¬ G.Adj u w) →
      ∃ v ∈ V, v ≠ u ∧ ¬ G.Adj u v ∧ G.IsClique {x | x ∈ V ∧ G.Adj v x} := by
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
    rintro u hu ⟨w, hw, hwu, huw⟩
    -- the part `C` of `w` away from `u` and its neighbours, and the border `S` between them
    let N : L → Prop := fun a => a ∈ V ∧ a ≠ u ∧ ¬ G.Adj u a
    let r : L → L → Prop := fun a b => G.Adj a b ∧ N a ∧ N b
    let C : L → Prop := Relation.ReflTransGen r w
    have hCN : ∀ c, C c → N c := fun c hc => by
      rcases Relation.ReflTransGen.cases_tail hc with rfl | ⟨_, -, h⟩
      · exact ⟨hw, hwu, huw⟩
      · exact h.2.2
    let S : L → Prop := fun s => s ∈ V ∧ G.Adj u s ∧ ∃ c, C c ∧ G.Adj c s
    have hnext : ∀ c, C c → ∀ x ∈ V, G.Adj c x → C x ∨ S x := fun c hc x hx hcx => by
      by_cases h : G.Adj u x
      · exact Or.inr ⟨hx, h, c, hc, hcx⟩
      · exact Or.inl (hc.tail ⟨hcx, hCN c hc, hx, fun e => (hCN c hc).2.2 (e ▸ hcx.symm), h⟩)
    have hS : ∀ x y, S x → S y → x ≠ y → G.Adj x y := by
      rintro x y ⟨-, hux, a, ha, hax⟩ ⟨-, huy, b, hb, hby⟩ hxy
      by_contra hna
      have : Std.Symm r := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      have hab : Relation.ReflTransGen r a b := (symm ha).trans hb
      have hpath : ∃ n p, Path G N x b n p := by
        clear hb hby
        induction hab with
        | refl =>
          exact ⟨1, fun t => if t = 0 then x else a, by simp, by simp, fun t ht => by
            obtain rfl : t = 0 := by omega
            simpa using hax.symm, fun t h h' => by omega⟩
        | tail _ hbc ih =>
          obtain ⟨n, p, hp⟩ := ih
          exact hp.snoc hbc.2.1 hbc.1
      obtain ⟨n, p, hp⟩ := hpath
      obtain ⟨n, hn, h⟩ := exists_induced_cycle (fun a ha => ha.2) hux huy hxy hna (hp.snoc (hCN b hb) hby)
      exact (hG n hn).false h.some
    -- a vertex of `C` that is simplicial in `C ∪ S` is simplicial in the whole
    let V' := V.filter fun x => C x ∨ S x
    have hV' : ∀ {x}, x ∈ V' ↔ C x ∨ S x := fun {x} => by
      simp only [V', Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => h.elim (fun h => (hCN x h).1) fun h => h.1
    have lift : ∀ v, C v → G.IsClique {x | x ∈ V' ∧ G.Adj v x} →
        ∃ v ∈ V, v ≠ u ∧ ¬ G.Adj u v ∧ G.IsClique {x | x ∈ V ∧ G.Adj v x} := fun v hv h =>
      ⟨v, (hCN v hv).1, (hCN v hv).2.1, (hCN v hv).2.2,
        fun x hx y hy => h ⟨hV'.2 (hnext v hv x hx.1 hx.2), hx.2⟩ ⟨hV'.2 (hnext v hv y hy.1 hy.2), hy.2⟩⟩
    have hsub : V' ⊂ V := Finset.filter_ssubset.2 ⟨u, hu, fun h => h.elim
      (fun h => (hCN u h).2.1 rfl) fun h => G.irrefl h.2.1⟩
    by_cases hall : ∀ a ∈ V', ∀ b ∈ V', a ≠ b → G.Adj a b
    · exact lift w Relation.ReflTransGen.refl fun a ha b hb => hall a ha.1 b hb.1
    push Not at hall
    obtain ⟨a, ha, b, hb, hab, hna⟩ := hall
    -- take the vertex not joined to all others on the border if possible
    obtain ⟨a, ha, ⟨b, hb, hab, hna⟩, hS'⟩ : ∃ a ∈ V', (∃ b ∈ V', b ≠ a ∧ ¬ G.Adj a b) ∧
        ∀ v ∈ V', v ≠ a → ¬ G.Adj a v → C v := by
      by_cases h : ∃ s ∈ V', S s ∧ ∃ b ∈ V', b ≠ s ∧ ¬ G.Adj s b
      · obtain ⟨s, hs, hs', h⟩ := h
        exact ⟨s, hs, h, fun v hv hvs hna => (hV'.1 hv).resolve_right fun h => hna (hS s v hs' h hvs.symm)⟩
      · push Not at h
        exact ⟨a, ha, ⟨b, hb, hab.symm, hna⟩, fun v hv hva hna => (hV'.1 hv).resolve_right fun hv' =>
          hna (h v hv hv' a ha hva.symm).symm⟩
    obtain ⟨v, hv, hva, hnv, hcl⟩ := ih V' hsub a ha ⟨b, hb, hab, hna⟩
    exact lift v (hS' v hv hva hnv) hcl

end Simplicial

section Covered
variable {A : ι → L → Prop}

/-- The kinds watched together by observers of `s` form no induced cycle of length at least 4, and every
clique of at least two of them is watched whole by one observer of `s`. -/
private def Covered (A : ι → L → Prop) (s : Finset ι) : Prop :=
  (∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together fun i : s => A i)) ∧
    ∀ K : Set L, K.Nontrivial → (Together fun i : s => A i).IsClique K → ∃ i ∈ s, ∀ x ∈ K, A i x

private theorem Covered.exists_ear [Finite ι] {s : Finset ι} (h : Covered A s) (hs : s.Nontrivial) :
    ∃ i ∈ s, ∃ k ∈ s, k ≠ i ∧ ∀ j ∈ s, j ≠ i → ∀ x, A i x → A j x → A k x := by
  classical
  obtain ⟨V, htest⟩ := exists_test_kinds A
  suffices H : ∀ V : Finset L, ∃ i ∈ s, ∃ k ∈ s, k ≠ i ∧ ∀ j ∈ s, j ≠ i → ∀ x ∈ V, A i x → A j x → A k x by
    obtain ⟨i, hi, k, hk, hki, H⟩ := H V
    exact ⟨i, hi, k, hk, hki, fun j hj hji => htest i j k (H j hj hji)⟩
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · obtain ⟨i, hi, k, hk, hik⟩ := hs
      exact ⟨i, hi, k, hk, hik.symm, by simp⟩
    -- a kind `v` whose neighbours in `V` are pairwise watched together
    obtain ⟨v, hv, hcl⟩ : ∃ v ∈ V, (Together fun i : s => A i).IsClique
        {x | x ∈ V ∧ (Together fun i : s => A i).Adj v x} := by
      by_cases hall : ∀ a ∈ V, ∀ b ∈ V, b ≠ a → (Together fun i : s => A i).Adj a b
      · exact ⟨u, hu, fun a ha b hb hab => hall a ha.1 b hb.1 hab.symm⟩
      · push Not at hall
        obtain ⟨a, ha, h'⟩ := hall
        obtain ⟨v, hv, -, -, hcl⟩ := exists_simplicial h.1 V a ha h'
        exact ⟨v, hv, hcl⟩
    -- one observer `e` watches everything in `V` that is watched together with `v`
    by_cases hw : ∃ e ∈ s, A e v
    · obtain ⟨e, he, hev, hK⟩ : ∃ e ∈ s, A e v ∧ ∀ j ∈ s, A j v → ∀ x ∈ V, A j x → A e x := by
        obtain ⟨e, he, hev⟩ := hw
        by_cases hsing : ∀ j ∈ s, A j v → ∀ x ∈ V, A j x → x = v
        · exact ⟨e, he, hev, fun j hj hjv x hx hjx => hsing j hj hjv x hx hjx ▸ hev⟩
        push Not at hsing
        obtain ⟨j, hj, hjv, x, hx, hjx, hxv⟩ := hsing
        obtain ⟨e, he, hK⟩ := h.2 (insert v {x | x ∈ V ∧ (Together fun i : s => A i).Adj v x})
          ⟨v, by simp, x, Or.inr ⟨hx, hxv.symm, ⟨j, hj⟩, hjv, hjx⟩, hxv.symm⟩
          (hcl.insert fun b hb _ => hb.2)
        refine ⟨e, he, hK v (by simp), fun j hj hjv x hx hjx => ?_⟩
        by_cases hxv : x = v
        · exact hxv ▸ hK v (by simp)
        · exact hK x (Or.inr ⟨hx, Ne.symm hxv, ⟨j, hj⟩, hjv, hjx⟩)
      by_cases hj : ∃ j ∈ s, j ≠ e ∧ A j v
      · obtain ⟨j, hj, hje, hjv⟩ := hj
        exact ⟨j, hj, e, he, hje.symm, fun _ _ _ x hx hjx _ => hK j hj hjv x hx hjx⟩
      · push Not at hj
        obtain ⟨i, hi, k, hk, hki, H⟩ := ih _ (Finset.erase_ssubset hv)
        refine ⟨i, hi, k, hk, hki, fun j hjs hji x hx hix hjx => ?_⟩
        by_cases hxv : x = v
        · subst hxv
          by_cases hie : i = e
          · exact absurd hjx (hj j hjs (hie ▸ hji))
          · exact absurd hix (hj i hi hie)
        · exact H j hjs hji x (Finset.mem_erase.2 ⟨hxv, hx⟩) hix hjx
    · push Not at hw
      obtain ⟨i, hi, k, hk, hki, H⟩ := ih _ (Finset.erase_ssubset hv)
      refine ⟨i, hi, k, hk, hki, fun j hjs hji x hx hix hjx => H j hjs hji x (Finset.mem_erase.2 ⟨?_, hx⟩) hix hjx⟩
      rintro rfl
      exact hw i hi hix

private theorem Covered.erase [DecidableEq ι] {s : Finset ι} (h : Covered A s) {i k : ι} (hk : k ∈ s)
    (hki : k ≠ i) (hear : ∀ j ∈ s, j ≠ i → ∀ x, A i x → A j x → A k x) : Covered A (s.erase i) := by
  have up : ∀ {x y}, (Together fun i : s.erase i => A i).Adj x y → (Together fun i : s => A i).Adj x y :=
    fun ⟨hne, ⟨j, hj⟩, h1, h2⟩ => ⟨hne, ⟨j, Finset.mem_of_mem_erase hj⟩, h1, h2⟩
  -- what `i` shares with the others `k` watches, so on kinds of the others nothing is lost
  have low : ∀ {x}, (∃ j ∈ s.erase i, A j x) → A i x → A k x := fun ⟨j, hj, hjx⟩ hix =>
    hear j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) _ hix hjx
  have hk' := Finset.mem_erase.2 ⟨hki, hk⟩
  have down : ∀ {x y}, (∃ j ∈ s.erase i, A j x) → (∃ j ∈ s.erase i, A j y) →
      (Together fun i : s => A i).Adj x y → (Together fun i : s.erase i => A i).Adj x y := by
    rintro x y hx hy ⟨hne, ⟨j, hj⟩, h1, h2⟩
    by_cases hji : j = i
    · subst hji
      exact ⟨hne, ⟨k, hk'⟩, low hx h1, low hy h2⟩
    · exact ⟨hne, ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩⟩, h1, h2⟩
  refine ⟨fun n hn => ⟨fun φ => (h.1 n hn).false ⟨φ.toEmbedding, fun {a b} => ?_⟩⟩, fun K hK hcl => ?_⟩
  · have hw : ∀ a, ∃ j ∈ s.erase i, A j (φ a) := fun a => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨-, ⟨j, hj⟩, h1, -⟩ := φ.map_rel_iff.2
        (SimpleGraph.cycleGraph_adj.2 (Or.inr (by simp)) : (SimpleGraph.cycleGraph (m + 2)).Adj a (a + 1))
      exact ⟨j, hj, h1⟩
    exact ⟨fun h => φ.map_rel_iff.1 (down (hw a) (hw b) h), fun h => up (φ.map_rel_iff.2 h)⟩
  · obtain ⟨j, hj, hjK⟩ := h.2 K hK fun x hx y hy hne => up (hcl hx hy hne)
    by_cases hji : j = i
    · subst hji
      refine ⟨k, hk', fun x hx => low ?_ (hjK x hx)⟩
      obtain ⟨y, hy, hyx⟩ := hK.exists_ne x
      obtain ⟨-, ⟨j, hj⟩, h1, -⟩ := hcl hx hy hyx.symm
      exact ⟨j, hj, h1⟩
    · exact ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, hjK⟩

theorem exists_watcher_of_runningIntersection {n : ℕ} {A : Fin n → L → Prop}
    (hA : RunningIntersection (watched A)) {K : Set L} (hK : K.Nontrivial)
    (h : (Together A).IsClique K) : ∃ i, ∀ x ∈ K, A i x := by
  suffices H : ∀ k ≤ n, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ i : Fin n, i.val < k ∧ A i x ∧ A i y) →
      ∃ i, ∀ x ∈ K, A i x from
    H n le_rfl fun x hx y hy hne => let ⟨_, i, h⟩ := h hx hy hne; ⟨i, i.isLt, h⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨x, hx, y, hy, hne⟩ := hK
    exact fun _ h => absurd (h x hx y hy hne) (by simp)
  | succ k ih =>
    intro hkn h
    let e : Fin n := ⟨k, hkn⟩
    by_cases hall : ∀ x ∈ K, A e x
    · exact ⟨e, hall⟩
    push Not at hall
    obtain ⟨y, hy, hey⟩ := hall
    have before : ∀ i : Fin n, i.val < k + 1 → i ≠ e → i.val < k := fun i hi hie =>
      lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h => hie (Fin.ext h)
    -- a kind of `K` that `e` watches is also watched, with `y`, by an earlier observer
    have early : ∀ x ∈ K, A e x → ∃ i : Fin n, i.val < k ∧ A i x := fun x hx hex => by
      obtain ⟨i, hi, hix, hiy⟩ := h x hx y hy fun e => hey (e ▸ hex)
      exact ⟨i, before i hi fun hie => hey (hie ▸ hiy), hix⟩
    refine ih (Nat.le_of_succ_le hkn) fun x hx z hz hne => ?_
    obtain ⟨i, hi, hix, hiz⟩ := h x hx z hz hne
    by_cases hie : i = e
    · subst hie
      obtain ⟨j, hj, -⟩ := early x hx hix
      obtain ⟨m, hm, hmem⟩ := hA e (Nat.zero_lt_of_lt hj)
      exact ⟨m, hm, hmem x hix (early x hx hix), hmem z hiz (early z hz hiz)⟩
    · exact ⟨i, before i hi hie, hix, hiz⟩

end Covered

section Cliques
variable {A : ι → L → Prop}

theorem exists_minimal_unwatched [Finite ι] {K : Set L} (hK : K.Nontrivial) (hcl : (Together A).IsClique K)
    (h : ¬ ∃ i, ∀ x ∈ K, A i x) : ∃ W : Finset L, ↑W ⊆ K ∧ 3 ≤ W.card ∧ (∀ i, ∃ x ∈ W, ¬ A i x) ∧
      ∀ x ∈ W, ∃ i, ∀ y ∈ W, y ≠ x → A i y := by
  classical
  have := Fintype.ofFinite ι
  push Not at h
  choose c hcK hc using h
  obtain ⟨a, ha, b, hb, hab⟩ := hK
  let P : Finset L → Prop := fun W => ↑W ⊆ K ∧ 2 ≤ W.card ∧ ∀ i, ∃ x ∈ W, ¬ A i x
  have h0 : P (insert a (insert b (Finset.univ.image c))) := by
    refine ⟨?_, ?_, fun i => ⟨c i, by simp, hc i⟩⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_insert_iff,
        Set.mem_range] at hx
      rcases hx with rfl | rfl | ⟨i, rfl⟩
      exacts [ha, hb, hcK i]
    · exact Finset.one_lt_card.2 ⟨a, by simp, b, by simp, hab⟩
  obtain ⟨W, -, ⟨hWK, h2, hW⟩, hmin⟩ := exists_minimal_le_of_wellFoundedLT P _ h0
  have h3 : 3 ≤ W.card := by
    by_contra hlt
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (show W.card = 2 by omega)
    obtain ⟨-, i, hx, hy⟩ := hcl (hWK (by simp)) (hWK (by simp)) hxy
    obtain ⟨z, hz, hiz⟩ := hW i
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hiz hx
    · exact hiz (Finset.mem_singleton.1 hz ▸ hy)
  refine ⟨W, hWK, h3, hW, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hcard := Finset.card_erase_of_mem hx
  have := hmin (y := W.erase x) ⟨fun y hy => hWK (Finset.mem_of_mem_erase hy), by omega, fun i => by
    obtain ⟨y, hy, hyx, hiy⟩ := hcon i
    exact ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, hiy⟩⟩ (Finset.erase_subset x W)
  exact Finset.notMem_erase x W (this hx)

theorem exists_order_iff_cliques [Finite ι] :
    (∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => watched A (σ k)) ↔
      (∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A)) ∧
      ∀ K : Set L, K.Nontrivial → (Together A).IsClique K → ∃ i, ∀ x ∈ K, A i x := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨n, σ, hσ⟩
    refine ⟨(pairwise_suffices_iff.1 (possiblePairsSuffice_of_runningIntersection σ hσ).known).1,
      fun K hK hcl => ?_⟩
    obtain ⟨k, hk⟩ := exists_watcher_of_runningIntersection (A := fun k => A (σ k)) hσ hK
      fun x hx y hy hne => by
        obtain ⟨hne, i, h⟩ := hcl hx hy hne
        obtain ⟨k, rfl⟩ := σ.surjective i
        exact ⟨hne, k, h⟩
    exact ⟨σ k, hk⟩
  · intro h
    have hT : (Together fun i : (Finset.univ : Finset ι) => A i) = Together A := by
      ext x y; simp [Together]
    obtain ⟨n, e, he, hes, hrun⟩ := exists_order_of_ears (P := Covered A) (fun _ h => h.exists_ear)
      (fun _ h _ _ hk hki hear => h.erase hk hki hear) Finset.univ
      (by unfold Covered; rw [hT]; exact ⟨h.1, fun K hK hcl => by simpa using h.2 K hK hcl⟩)
    exact ⟨n, Equiv.ofBijective e ⟨he, fun i => (hes i).1 (Finset.mem_univ i)⟩, hrun⟩

end Cliques

/-! ## Running intersection is needed -/

section Needed

variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)]

/-- The word showing each kind `x` of `V` repeated `f x` times. -/
def tally (V : List L) (f : L → ℕ) : List L := V.flatMap fun x => List.replicate (f x) x

theorem proj_tally_congr {P : L → Prop} [DecidablePred P] {V : List L} {f g : L → ℕ}
    (h : ∀ x, P x → f x = g x) : proj P (tally V f) = proj P (tally V g) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    simp only [tally, List.flatMap_cons, proj_append] at ih ⊢
    rw [ih]
    by_cases ha : P a
    · rw [h a ha]
    · simp [proj, ha]

theorem count_tally [DecidableEq L] {V : List L} (hV : V.Nodup) (f : L → ℕ) {x : L} (hx : x ∈ V) :
    (tally V f).count x = f x := by
  induction V with
  | nil => simp at hx
  | cons a V ih =>
    obtain ⟨ha, hV⟩ := List.nodup_cons.1 hV
    simp only [tally, List.flatMap_cons, List.count_append, List.count_replicate] at ih ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · have : (V.flatMap fun x => List.replicate (f x) x).count x = 0 := by
        refine List.count_eq_zero.2 fun h => ?_
        obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 h
        exact ha (List.eq_of_mem_replicate hxy ▸ hy)
      simp [this]
    · have : a ≠ x := fun h => ha (h ▸ hx)
      simp [ih hV hx, this]

theorem exists_finite_no_history_of_missing_one {W : Finset L} (hc : 3 ≤ W.card) (hW : ∀ i, ∃ x ∈ W, ¬ A i x)
    (hmiss : ∀ x ∈ W, ∃ i, ∀ y ∈ W, y ≠ x → A i y) :
    ∃ R, (∀ i, (R i).Finite) ∧ PossibleWithin A R ∧ PossiblePairwise A R ∧ (∀ i, (R i).Nonempty) ∧
      ¬ ∃ w, ∀ j, proj (A j) w ∈ R j := by
  -- The possible records of an observer show each kind fewer than `|W| - 1` times, those of an observer watching all
  -- of `W` but `x` having total length `0` modulo `|W| - 1`, except `1` for one chosen `x`.  Two different observers
  -- leave a count free on which to adjust the total, so the records agree in pairs.  In a common history the lengths,
  -- added over `x`, count every kind of `W` exactly `|W| - 1` times, so `0 = 1` modulo `|W| - 1`.
  classical
  obtain ⟨d, hd⟩ : ∃ d, W.card = d + 1 := ⟨W.card - 1, by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha⟩ : W.Nonempty := Finset.card_pos.1 (by omega)
  let goal : L → ZMod d := fun x => if x = a then 1 else 0
  let Most : ι → L → Prop := fun i x => x ∈ W ∧ ∀ y ∈ W, y ≠ x → A i y
  have most : ∀ {i x y}, Most i x → y ∈ W → ¬ A i y → y = x := fun {i x y} h hy hiy =>
    by_contra fun hne => hiy (h.2 y hy hne)
  let Ok : ι → (L → ZMod d) → Prop := fun i f => ∀ x, Most i x → ∑ y ∈ W.erase x, f y = goal x
  let rec' : ι → (L → ZMod d) → List L := fun i f => proj (A i) (tally W.toList fun x => (f x).val)
  -- one free count is enough to get the total right
  have fix : ∀ (j : ι) (f : L → ZMod d), ∀ z ∈ W, ¬ Most j z → ∃ g, Ok j g ∧ ∀ y, y ≠ z → g y = f y := by
    intro j f z hz hjz
    by_cases hx : ∃ x, Most j x
    · obtain ⟨x, hx⟩ := hx
      refine ⟨f + Pi.single z (goal x - ∑ y ∈ W.erase x, f y), fun x' hx' => ?_, fun y hy => by simp [hy]⟩
      obtain ⟨p, hp, hjp⟩ := hW j
      obtain rfl : x' = x := (most hx' hp hjp).symm.trans (most hx hp hjp)
      have hzx : z ∈ W.erase x' := Finset.mem_erase.2 ⟨fun e => hjz (e ▸ hx), hz⟩
      simp [Finset.sum_add_distrib, Finset.sum_pi_single', hzx]
    · push Not at hx
      exact ⟨f, fun x h => absurd h (hx x), fun _ _ => rfl⟩
  refine ⟨fun i => {u | ∃ f, Ok i f ∧ u = rec' i f}, fun i => ?_, ?_, fun i j u hu => ?_, fun i => ?_, ?_⟩
  · refine (Set.finite_range fun g : W → ZMod d => rec' i fun x => if h : x ∈ W then g ⟨x, h⟩ else 0).subset ?_
    rintro _ ⟨f, -, rfl⟩
    refine ⟨fun x => f x, congrArg (proj (A i)) (List.flatMap_congr fun x hx => ?_)⟩
    simp [Finset.mem_toList.1 hx]
  · rintro i _ ⟨f, -, rfl⟩ x hx
    exact ((mem_proj _).1 hx).2
  · obtain ⟨f, hf, rfl⟩ := hu
    -- change `f` only at a kind `i` does not watch
    obtain ⟨g, hg, hfg⟩ : ∃ g, Ok j g ∧ ∀ y, A i y → g y = f y := by
      by_cases h : ∃ z ∈ W, ¬ A i z ∧ ¬ Most j z
      · obtain ⟨z, hz, hiz, hjz⟩ := h
        obtain ⟨g, hg, h⟩ := fix j f z hz hjz
        exact ⟨g, hg, fun y hy => h y fun e => hiz (e ▸ hy)⟩
      · push Not at h
        refine ⟨f, fun x hx => hf x ⟨hx.1, fun y hy hne => ?_⟩, fun _ _ => rfl⟩
        by_contra hiy
        obtain ⟨p, hp, hjp⟩ := hW j
        exact hne ((most (h y hy hiy) hp hjp).symm.trans (most hx hp hjp))
    refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
    rw [show rec' i f = rec' i g from proj_tally_congr fun x hx => by rw [hfg x hx]]
    exact proj_proj (A i) (A j) _
  · obtain ⟨z, hz, hiz⟩ : ∃ z ∈ W, ¬ Most i z := by
      by_contra hall
      push Not at hall
      obtain ⟨p, hp, hip⟩ := hW i
      have : W ⊆ {p} := fun z hz => Finset.mem_singleton.2 (most (hall z hz) hp hip).symm
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨g, hg, -⟩ := fix i 0 z hz hiz
    exact ⟨_, g, hg, rfl⟩
  · rintro ⟨w, hw⟩
    have total : ∀ x ∈ W, ∑ y ∈ W.erase x, (w.count y : ZMod d) = goal x := fun x hx => by
      obtain ⟨i, hi⟩ := hmiss x hx
      obtain ⟨f, hf, hwf⟩ := hw i
      rw [← hf x ⟨hx, hi⟩]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
      have h := congrArg (List.count y) hwf
      rw [count_proj _ (hi y hy hyx), count_proj _ (hi y hy hyx),
        count_tally (Finset.nodup_toList W) _ (Finset.mem_toList.2 hy)] at h
      rw [h, ZMod.natCast_zmod_val]
    have h1 : ∑ x ∈ W, goal x = 1 := by simp [goal, ha]
    have h0 : ∑ x ∈ W, ∑ y ∈ W.erase x, (w.count y : ZMod d) = 0 := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_erase_eq_sub (f := fun y => (w.count y : ZMod d)) hx,
        Finset.sum_sub_distrib, Finset.sum_const, hd]
      simp
    exact zero_ne_one (h0.symm.trans ((Finset.sum_congr rfl total).trans h1))

theorem PossibleCombine.exists_history {R : ι → Set (List L)} (h : PossibleCombine A R)
    (hne : ∀ i, (R i).Nonempty) : ∃ w, ∀ j, proj (A j) w ∈ R j := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨[], fun j => isEmptyElim j⟩
  · obtain ⟨u, hu⟩ := hne i
    obtain ⟨w, -, hw⟩ := h i u hu
    exact ⟨w, hw⟩

theorem exists_no_history_of_no_order [Finite ι]
    (h : ¬ ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => watched A (σ k)) :
    ∃ R, (∀ i, (R i).Finite) ∧ PossibleWithin A R ∧ PossiblePairwise A R ∧ (∀ i, (R i).Nonempty) ∧
      ¬ ∃ w, ∀ j, proj (A j) w ∈ R j := by
  by_cases hk : ∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ
  · rw [exists_order_iff_cliques, not_and] at h
    have hK := h (pairwise_suffices_iff.1 hk).1
    push Not at hK
    obtain ⟨K, hK, hcl, hno⟩ := hK
    obtain ⟨W, -, hc, hW, hmiss⟩ := exists_minimal_unwatched hK hcl
      fun ⟨i, hi⟩ => let ⟨x, hx, hix⟩ := hno i; hix (hi x hx)
    exact exists_finite_no_history_of_missing_one hc hW hmiss
  · push Not at hk
    obtain ⟨u, hu, ha, hno⟩ := hk
    exact ⟨fun i => {u i}, fun i => Set.finite_singleton _, by rintro i _ rfl; exact hu i,
      by rintro i j _ rfl; exact ⟨_, rfl, ha i j⟩, fun i => Set.singleton_nonempty _,
      fun ⟨w, hw⟩ => hno ⟨w, fun i _ => hw i⟩⟩

end Needed

/-! ## The characterization -/

section Characterization

variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)]

theorem possiblePairsSuffice_iff_exists_order [Finite ι] :
    PossiblePairsSuffice A ↔ ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => watched A (σ k) := by
  refine ⟨fun h => ?_, fun ⟨_, σ, hσ⟩ => possiblePairsSuffice_of_runningIntersection σ hσ⟩
  by_contra hno
  obtain ⟨R, -, hR, hp, hne, hw⟩ := exists_no_history_of_no_order hno
  exact hw ((h R hR hp).exists_history hne)

theorem possiblePairsSuffice_iff {n : ℕ} {A : Fin n → L → Prop} [∀ i, DecidablePred (A i)] :
    PossiblePairsSuffice A ↔ ∃ σ : Fin n ≃ Fin n, RunningIntersection fun k => watched A (σ k) := by
  refine possiblePairsSuffice_iff_exists_order.trans ⟨?_, fun ⟨σ, hσ⟩ => ⟨n, σ, hσ⟩⟩
  rintro ⟨m, σ, hσ⟩
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨σ⟩
  exact ⟨σ, hσ⟩

theorem possiblePairsSuffice_iff_cliques [Finite ι] :
    PossiblePairsSuffice A ↔ (∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A)) ∧
      ∀ K : Set L, K.Nontrivial → (Together A).IsClique K → ∃ i, ∀ x ∈ K, A i x :=
  possiblePairsSuffice_iff_exists_order.trans exists_order_iff_cliques

theorem possiblePairsSuffice_iff_known [Finite ι] :
    PossiblePairsSuffice A ↔
      (∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ) ∧
      ∀ K : Finset L, 4 ≤ K.card → (Together A).IsClique (K : Set L) → ∃ i, ∀ x ∈ K, A i x := by
  classical
  refine ⟨fun h => ⟨h.known, fun K hK hcl => (possiblePairsSuffice_iff_cliques.1 h).2 K
    (Finset.one_lt_card_iff_nontrivial.1 (by omega)) hcl⟩, fun ⟨h, h4⟩ => ?_⟩
  obtain ⟨hcyc, h3⟩ := pairwise_suffices_iff.1 h
  refine possiblePairsSuffice_iff_cliques.2 ⟨hcyc, fun K hK hcl => ?_⟩
  by_contra hno
  obtain ⟨W, hWK, hc, hW, -⟩ := exists_minimal_unwatched hK hcl hno
  obtain ⟨i, hi⟩ : ∃ i, ∀ x ∈ W, A i x := by
    rcases hc.eq_or_lt with hc | hc
    · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc.symm
      obtain ⟨i, hx, hy, hz⟩ := h3 x y z (hcl (hWK (by simp)) (hWK (by simp)) hxy)
        (hcl (hWK (by simp)) (hWK (by simp)) hyz) (hcl (hWK (by simp)) (hWK (by simp)) hxz.symm)
      exact ⟨i, by simp [hx, hy, hz]⟩
    · exact h4 W hc (hcl.subset hWK)
  obtain ⟨x, hx, hix⟩ := hW i
  exact hix (hi x hx)

theorem exists_no_history [Finite ι] (h : ¬ PossiblePairsSuffice A) :
    ∃ R, (∀ i, (R i).Finite) ∧ PossibleWithin A R ∧ PossiblePairwise A R ∧ (∀ i, (R i).Nonempty) ∧
      ¬ ∃ w, ∀ j, proj (A j) w ∈ R j :=
  exists_no_history_of_no_order (mt possiblePairsSuffice_iff_exists_order.2 h)

theorem possiblePairsSuffice_iff_finite [Finite ι] :
    PossiblePairsSuffice A ↔ ∀ R, (∀ i, (R i).Finite) → PossibleWithin A R → PossiblePairwise A R →
      PossibleCombine A R := by
  refine ⟨fun h R _ => h R, fun h => ?_⟩
  by_contra hno
  obtain ⟨R, hfin, hR, hp, hne, hw⟩ := exists_no_history hno
  exact hw ((h R hfin hR hp).exists_history hne)

end Characterization

/-! ## Small arrangements -/

namespace Examples

theorem possiblePairsSuffice_of_isEmpty [IsEmpty ι] (A : ι → L → Prop) [∀ i, DecidablePred (A i)] :
    PossiblePairsSuffice A := fun _ _ _ i => isEmptyElim i

theorem possiblePairsSuffice_two (A : Fin 2 → L → Prop) [∀ i, DecidablePred (A i)] : PossiblePairsSuffice A :=
  possiblePairsSuffice_of_hub 0 fun i j hij x hi hj => by
    fin_cases i <;> fin_cases j <;> simp_all

theorem possiblePairsSuffice_of_disjoint [Finite ι] (A : ι → L → Prop) [∀ i, DecidablePred (A i)]
    (h : ∀ i j, i ≠ j → ∀ x, A i x → ¬ A j x) : PossiblePairsSuffice A := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨k⟩⟩
  · exact possiblePairsSuffice_of_isEmpty A
  · exact possiblePairsSuffice_of_hub k fun i j hij x hi hj => absurd hj (h i j hij x hi)

theorem not_possiblePairsSuffice_missing_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ PossiblePairsSuffice (fun i x : Fin n => x ≠ i) := by
  intro h
  obtain ⟨R, -, hR, hp, hne, hw⟩ := exists_finite_no_history_of_missing_one (A := fun i x : Fin n => x ≠ i)
    (W := Finset.univ) (by simpa using hn) (fun i => ⟨i, by simp⟩) fun x _ => ⟨x, fun _ _ h => h⟩
  exact hw ((h R hR hp).exists_history hne)

theorem pairwise_suffices_missing_one {n : ℕ} (hn : 4 ≤ n) (u : Fin n → List (Fin n))
    (hu : RecordsWithin (fun i x : Fin n => x ≠ i) u) (ha : PairwiseAgree (fun i x : Fin n => x ≠ i) u) :
    HasCommonHistory (fun i x : Fin n => x ≠ i) u Set.univ := by
  have h3 : ∀ x y z : Fin n, ∃ i, x ≠ i ∧ y ≠ i ∧ z ≠ i := fun x y z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, y, z}) (t := Finset.univ)
      (Finset.card_le_three.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact ⟨i, Ne.symm hi.1, Ne.symm hi.2.1, Ne.symm hi.2.2⟩
  have htog : ∀ x y : Fin n, x ≠ y → (Together fun i x : Fin n => x ≠ i).Adj x y := fun x y h =>
    ⟨h, let ⟨i, hx, hy, _⟩ := h3 x y y; ⟨i, hx, hy⟩⟩
  refine pairwise_suffices_iff.2 ⟨fun k hk => ⟨fun φ => ?_⟩, fun x y z _ _ _ => h3 x y z⟩ u hu ha
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  -- the kinds at places `0` and `2` of the cycle would be neighbours
  have h : (SimpleGraph.cycleGraph (m + 4)).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
    φ.map_rel_iff.1 (htog _ _ fun e => absurd (congrArg Fin.val (φ.injective e)) (by simp))
  rw [SimpleGraph.cycleGraph_adj'] at h
  simp only [Fin.sub_def] at h
  rw [Nat.mod_eq_of_lt (by omega), show m + 4 - 0 + 2 = 2 + (m + 4) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem possiblePairsSuffice_triangle_with_witness :
    PossiblePairsSuffice (fun (i : Option (Fin 3)) (x : Fin 3) => ∀ j ∈ i, x ≠ j) :=
  possiblePairsSuffice_of_hub none fun _ _ _ _ _ _ => by simp

theorem possiblePairsSuffice_three {A : Fin 3 → L → Prop} [∀ i, DecidablePred (A i)] :
    (PossiblePairsSuffice A ↔
      ∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ) ∧
    (PossiblePairsSuffice A ↔ ∃ m, ∀ i j, i ≠ j → ∀ x, A i x → A j x → A m x) := by
  suffices H : (∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ) →
      ∃ m, ∀ i j, i ≠ j → ∀ x, A i x → A j x → A m x from
    ⟨⟨PossiblePairsSuffice.known, fun h => let ⟨m, hm⟩ := H h; possiblePairsSuffice_of_hub m hm⟩,
      ⟨fun h => H h.known, fun ⟨m, hm⟩ => possiblePairsSuffice_of_hub m hm⟩⟩
  intro h
  have hm : ∃ m a b : Fin 3, (∀ i, i = m ∨ i = a ∨ i = b) ∧ ∀ x, A a x → A b x → A m x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, x1, x2, x0⟩ := hcon 0 1 2 (by decide)
    obtain ⟨y, y2, y0, y1⟩ := hcon 1 2 0 (by decide)
    obtain ⟨z, z0, z1, z2⟩ := hcon 2 0 1 (by decide)
    obtain ⟨i, a, b, c⟩ := (pairwise_suffices_iff.1 h).2 x y z ⟨fun e => x0 (e ▸ y0), 2, x2, y2⟩
      ⟨fun e => y1 (e ▸ z1), 0, y0, z0⟩ ⟨fun e => z2 (e ▸ x2), 1, z1, x1⟩
    fin_cases i
    exacts [x0 a, y1 b, z2 c]
  obtain ⟨m, a, b, hall, hab⟩ := hm
  refine ⟨m, fun i j hij x hi hj => ?_⟩
  rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
    first
      | exact hi
      | exact hj
      | exact hab x hi hj
      | exact hab x hj hi
      | exact absurd rfl hij

namespace FourRecords

/-- Of four kinds, observer `i` watches the three other than `i`. -/
def Watches (i x : Fin 4) : Prop := x ≠ i

instance (i : Fin 4) : DecidablePred (Watches i) := fun x => inferInstanceAs (Decidable (x ≠ i))

/-- Each kind occurs once, and each observer knows only which of the three kinds it watches came in the
middle. -/
def middle : Fin 4 → List (List (Fin 4)) :=
  ![[[1, 2, 3], [3, 2, 1]], [[2, 3, 0], [0, 3, 2]], [[3, 0, 1], [1, 0, 3]], [[0, 1, 2], [2, 1, 0]]]

theorem middle_pairwise_no_history : PossibleWithin Watches (fun i => {u | u ∈ middle i}) ∧
    PossiblePairwise Watches (fun i => {u | u ∈ middle i}) ∧
    ¬ ∃ w, ∀ i, proj (Watches i) w ∈ middle i := by
  refine ⟨by unfold PossibleWithin; simp only [Set.mem_ofPred_eq]; decide,
    by unfold PossiblePairwise; simp only [Set.mem_ofPred_eq]; decide, ?_⟩
  rintro ⟨w, hw⟩
  cases w with
  | nil => exact absurd (hw 0) (by decide)
  | cons x t =>
    have h := hw (x + 2)
    rw [proj_cons_pos _ ((by unfold Watches; decide : ∀ y : Fin 4, Watches (y + 2) y) x)] at h
    exact (by decide : ∀ x : Fin 4, ∀ v ∈ middle (x + 2), v.head? ≠ some x) x _ h rfl

end FourRecords

end Examples

end Cascade.Histories.JointReturns.PossibleRecords
