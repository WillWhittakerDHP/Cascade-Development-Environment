import Mathlib
import CascadeMemory.Histories.JointReturns.SharedOccurrences

/-!
# A common history for several records

Observers `i` each record, in order, every occurrence of the kinds in `A i` and nothing else, so an occurrence of a
watched kind that is absent from the record did not happen.  A common history exists exactly when each record contains
only kinds its observer watches, observers of a kind recorded it equally often, finitely many kinds occur, and the
orders of the records, taken together, have no cycle (`hasCommonHistory_iff`); there may be infinitely many observers.
For finitely many observers `Cascade.Histories.JointReturns.CommonHistory.hasCommonHistory_iff` is Proposition 1.4 of C.
Duboc, *On some equations in free partially commutative monoids*, Theoret. Comput. Sci. 46 (1986), 159-174, as reported
by SRC-0329, arXiv 2607.08841v2, Proposition 15 (p. 34), with acyclicity of the orders of the records in place of that
of the occurrence graph.  Two records are the case of `exists_merge_iff`. `Examples.ThreeRecords` agree in pairs and
have no common history.

**Records that may omit occurrences.**  If each record is only a sublist of the history, a history without repetition
contains them all exactly when finitely many kinds occur and the relation "some record has `x` before `y`" has no
cycle (`exists_nodup_sublists_iff`); a repetition within a record is a cycle of length one.

**Agreement in small groups**, for finitely many observers.  Join two kinds when some observer watches both
(`Together`).  Records that agree in pairs always have a common history exactly when this graph has no induced cycle
of length at least 4 and every triangle is watched by one observer (`pairwise_suffices_iff`).  For groups of `k ≥ 3`
the condition is that no induced cycle is longer than `k` (`locally_common_suffices_iff`).
`locally_common_suffices_iff_circuit` states both, for `k ≥ 2`, by `Circuit`s: a circuit of length 3 is a triangle
that no observer watches whole (`circuit_three_iff`), and one of length at least 4 is an induced cycle
(`circuit_iff_induced_cycle`).  Along a circuit longer than `k` there are records without repetition, of at most two
occurrences each, of which every `k` have a common history and the whole has none (`Circuit.short_records`).  The
criterion fails for `k = 1` (`Examples.SameKind.two_le_needed`) and for infinitely many
observers (`finite_needed`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory

open OrderedCuts (mem_proj proj_congr proj_proj_of_imp)

variable {L : Type} {ι : Type*}

/-- Each record contains only kinds its observer watches. -/
def RecordsWithin (A : ι → L → Prop) (u : ι → List L) : Prop := ∀ i, ∀ x ∈ u i, A i x

/-- One history from which every observer in `S` would have made its record.  An observer misses no occurrence of a
kind it watches: what is absent from `u i` did not happen. -/
def HasCommonHistory (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (u : ι → List L) (S : Set ι) :
    Prop :=
  ∃ w : List L, ∀ i ∈ S, proj (A i) w = u i

/-- Each two records agree, in order, on the kinds both observers watch. -/
def PairwiseAgree (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (u : ι → List L) : Prop :=
  ∀ i j, proj (A j) (u i) = proj (A i) (u j)

/-- The occurrence `(x, n)` is the `n`-th `x`, counted from `0`.  Both occur in `w`, `p` before `q`: some
beginning of `w` contains `p` and not yet `q`. -/
def Before [DecidableEq L] (w : List L) (p q : L × ℕ) : Prop :=
  ∃ s, s <+: w ∧ p.2 < s.count p.1 ∧ s.count q.1 ≤ q.2 ∧ q.2 < w.count q.1

/-- Some record has `p` before `q`. -/
def Precedes [DecidableEq L] (u : ι → List L) (p q : L × ℕ) : Prop := ∃ i, Before (u i) p q

/-- Two kinds are joined when one observer watches both. -/
def Together (A : ι → L → Prop) : SimpleGraph L where
  Adj x y := x ≠ y ∧ ∃ i, A i x ∧ A i y
  symm := ⟨fun _ _ ⟨h, i, a, b⟩ => ⟨h.symm, i, b, a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A circle of `n` kinds: each neighbouring pair is watched by a common observer, and nobody watches
more of the circle than one neighbouring pair.  For `n ≥ 3` it is a triangle nobody watches whole, or an induced
cycle of length at least 4 (`circuit_three_iff`, `circuit_iff_induced_cycle`).  Below 3 it is not a cycle of
kinds: a circuit of length 2 is any two kinds watched together, one of length 1 any kind somebody watches. -/
structure Circuit (A : ι → L → Prop) (n : ℕ) (c : ZMod n → L) : Prop where
  injective : Function.Injective c
  linked : ∀ t, ∃ i, A i (c t) ∧ A i (c (t + 1))
  narrow : ∀ i, ∃ e, ∀ t, A i (c t) → t = e ∨ t = e + 1

section Before
variable [DecidableEq L] {w : List L} {p q r : L × ℕ}

theorem Before.left (h : Before w p q) : p.2 < w.count p.1 := by
  obtain ⟨s, hs, h1, -, -⟩ := h
  exact h1.trans_le (hs.sublist.count_le _)

theorem Before.right (h : Before w p q) : q.2 < w.count q.1 := by
  obtain ⟨s, -, -, -, h⟩ := h; exact h

theorem mem_of_lt_count (h : p.2 < w.count p.1) : p.1 ∈ w :=
  List.count_pos_iff.1 (Nat.zero_lt_of_lt h)

theorem not_before_self : ¬ Before w p p := by
  rintro ⟨s, -, h1, h2, -⟩; omega

theorem Before.trans (h : Before w p q) (h' : Before w q r) : Before w p r := by
  obtain ⟨s, hs, h1, h2, -⟩ := h
  obtain ⟨t, ht, h3, h4, h5⟩ := h'
  rcases List.prefix_or_prefix_of_prefix hs ht with hst | hts
  · exact ⟨t, ht, h1.trans_le (hst.sublist.count_le _), h4, h5⟩
  · have := hts.sublist.count_le q.1
    omega

theorem not_transGen_before : ¬ Relation.TransGen (Before w) p p := by
  have : ∀ {q}, Relation.TransGen (Before w) p q → Before w p q := by
    intro q h
    induction h with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  exact fun h => not_before_self (this h)

theorem before_or_before (hp : p.2 < w.count p.1) (hq : q.2 < w.count q.1) (hne : p ≠ q) :
    Before w p q ∨ Before w q p := by
  induction w using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton w a ih =>
    have up : ∀ {p q}, Before w p q → Before (w ++ [a]) p q := fun ⟨s, hs, h1, h2, h3⟩ =>
      ⟨s, hs.trans (List.prefix_append _ _), h1, h2, h3.trans_le (by simp)⟩
    by_cases hp' : p.2 < w.count p.1 <;> by_cases hq' : q.2 < w.count q.1
    · exact (ih hp' hq').imp up up
    · exact Or.inl ⟨w, List.prefix_append _ _, hp', by omega, hq⟩
    · exact Or.inr ⟨w, List.prefix_append _ _, hq', by omega, hp⟩
    · exfalso
      obtain ⟨x, n⟩ := p
      obtain ⟨y, m⟩ := q
      simp only [List.count_append, List.count_singleton, beq_iff_eq] at hp hq hp' hq'
      split_ifs at hp hq with hx hy
      · subst hx; subst hy
        exact hne (Prod.ext rfl (by dsimp only; omega))
      all_goals omega

theorem count_proj {P : L → Prop} [DecidablePred P] {x : L} (s : List L) (hx : P x) :
    (proj P s).count x = s.count x := List.count_filter (by simpa using hx)

theorem before_proj {P : L → Prop} [DecidablePred P] (hp : P p.1) (hq : P q.1) :
    Before (proj P w) p q ↔ Before w p q := by
  have hc : ∀ {x} (s : List L), P x → (proj P s).count x = s.count x := count_proj
  constructor
  · rintro ⟨s, ⟨t, ht⟩, h1, h2, h3⟩
    obtain ⟨s', t', rfl, rfl, -⟩ := List.filter_eq_append_iff.1 ht.symm
    exact ⟨s', List.prefix_append _ _, (hc s' hp) ▸ h1, (hc s' hq) ▸ h2, (hc _ hq) ▸ h3⟩
  · rintro ⟨s, ⟨t, rfl⟩, h1, h2, h3⟩
    exact ⟨proj P s, ⟨proj P t, (proj_append P s t).symm⟩, (hc s hp).symm ▸ h1, (hc s hq).symm ▸ h2,
      (hc _ hq).symm ▸ h3⟩

theorem Before.cons (x : L) (h : Before w p q) :
    Before (x :: w) (p.1, p.2 + if x == p.1 then 1 else 0) (q.1, q.2 + if x == q.1 then 1 else 0) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := h
  refine ⟨x :: s, (List.prefix_cons_inj x).2 hs, ?_, ?_, ?_⟩ <;> simp only [List.count_cons] <;> omega

theorem eq_of_count_of_before : ∀ {l m : List L} (s : List L),
    (∀ x, (s ++ l).count x = (s ++ m).count x) →
    (∀ p q, Before (s ++ l) p q → ¬ Before (s ++ m) q p) → l = m
  | [], [], _, _, _ => rfl
  | [], b :: m, s, h, _ => by have := h b; simp at this
  | a :: l, [], s, h, _ => by have := h a; simp at this
  | a :: l, b :: m, s, h, h' => by
    by_cases e : a = b
    · subst e
      rw [eq_of_count_of_before (l := l) (m := m) (s ++ [a]) (by simpa using h) (by simpa using h')]
    · exfalso
      refine h' (a, s.count a) (b, s.count b) ⟨s ++ [a], ⟨l, by simp⟩, by simp, ?_, ?_⟩
        ⟨s ++ [b], ⟨m, by simp⟩, by simp, ?_, ?_⟩
      · simp [List.count_append, e]
      · rw [h]; simp
      · simp [List.count_append, Ne.symm e]
      · rw [← h]; simp

end Before

variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {u : ι → List L}

theorem HasCommonHistory.mono {S T : Set ι} (h : S ⊆ T) :
    HasCommonHistory A u T → HasCommonHistory A u S :=
  fun ⟨w, hw⟩ => ⟨w, fun i hi => hw i (h hi)⟩

theorem hasCommonHistory_pair_iff (hu : RecordsWithin A u) (i j : ι) :
    HasCommonHistory A u {i, j} ↔ proj (A j) (u i) = proj (A i) (u j) := by
  rw [← exists_merge_iff (A i) (A j) (u i) (u j) (hu i) (hu j)]
  simp [HasCommonHistory]

section
variable [DecidableEq L]

theorem before_iff_of_agree (hu : RecordsWithin A u) (ha : PairwiseAgree A u) {i j : ι} {p q : L × ℕ}
    (h : Before (u i) p q) (hp : A j p.1) (hq : A j q.1) : Before (u j) p q := by
  have hpi := hu i _ (mem_of_lt_count h.left)
  have hqi := hu i _ (mem_of_lt_count h.right)
  rw [← before_proj hpi hqi, ← ha i j, before_proj hp hq]
  exact h

theorem HasCommonHistory.not_transGen (hu : RecordsWithin A u) {S : Set ι} (h : HasCommonHistory A u S)
    (p : L × ℕ) : ¬ Relation.TransGen (fun p q => ∃ i ∈ S, Before (u i) p q) p p := by
  obtain ⟨w, hw⟩ := h
  refine fun hc => not_transGen_before (w := w) (Relation.TransGen.mono ?_ _ _ hc)
  rintro p q ⟨i, hi, h⟩
  have hp := hu i _ (mem_of_lt_count h.left)
  have hq := hu i _ (mem_of_lt_count h.right)
  rwa [← hw i hi, before_proj hp hq] at h

private theorem exists_next [Finite ι] (ha : PairwiseAgree A u)
    (hc : ∀ p, ¬ Relation.TransGen (Precedes u) p p) (hne : ∃ i, u i ≠ []) :
    ∃ x, (∃ i t, u i = x :: t) ∧ ∀ j, A j x → ∃ t, u j = x :: t := by
  let H : Set L := {x | ∃ i t, u i = x :: t}
  have hfin : H.Finite := by
    refine (Set.finite_range fun i => (u i).head?).preimage (f := some)
      (Option.some_injective L).injOn |>.subset ?_
    rintro x ⟨i, t, h⟩
    exact ⟨i, by simp [h]⟩
  have : Finite H := hfin
  let R : H → H → Prop := fun y x => Relation.TransGen (Precedes u) (y.1, 0) (x.1, 0)
  have : IsTrans H R := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl R := ⟨fun x => hc _⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨y, t, hy⟩ := List.exists_cons_of_ne_nil hi
  obtain ⟨⟨x, i, t, hx⟩, -, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ ⟨⟨y, i, t, hy⟩, trivial⟩
  refine ⟨x, ⟨i, t, hx⟩, fun j hj => ?_⟩
  have hmem : x ∈ u j := by
    have : x ∈ proj (A i) (u j) := by
      rw [← ha i j]; simp [proj, hx, hj]
    exact (List.mem_filter.1 this).1
  obtain ⟨z, t', hz⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  by_cases hzx : z = x
  · exact ⟨t', hzx ▸ hz⟩
  · refine absurd (Relation.TransGen.single ⟨j, [z], ?_, ?_, ?_, ?_⟩) (hmin ⟨z, j, t', hz⟩ trivial)
    · simp [hz]
    · simp
    · simp [hzx]
    · exact List.count_pos_iff.2 hmem

private theorem exists_of_finite [Finite ι] (hu : RecordsWithin A u) (ha : PairwiseAgree A u)
    (hc : ∀ p, ¬ Relation.TransGen (Precedes u) p p) : HasCommonHistory A u Set.univ := by
  have := Fintype.ofFinite ι
  induction hN : ∑ i, (u i).length using Nat.strong_induction_on generalizing u with
  | _ N ih =>
    by_cases hne : ∃ i, u i ≠ []
    swap
    · push Not at hne
      exact ⟨[], fun i _ => (hne i).symm⟩
    obtain ⟨x, ⟨i₀, t₀, h₀⟩, hx⟩ := exists_next ha hc hne
    have hA₀ : A i₀ x := hu i₀ x (by simp [h₀])
    let v : ι → List L := fun i => if A i x then (u i).tail else u i
    have hv : ∀ i, A i x → u i = x :: v i := fun i hi => by
      obtain ⟨t, ht⟩ := hx i hi
      simp [v, hi, ht]
    have hv' : ∀ i, ¬ A i x → u i = v i := fun i hi => by simp [v, hi]
    have hvu : RecordsWithin A v := fun i y hy => hu i y (by
      by_cases hi : A i x
      · rw [hv i hi]; exact List.mem_cons_of_mem _ hy
      · rwa [hv' i hi])
    obtain ⟨w, hw⟩ := ih (∑ i, (v i).length) (by
        rw [← hN]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · by_cases hi : A i x
          · rw [hv i hi]; simp
          · rw [hv' i hi]
        · rw [hv i₀ hA₀]; simp) hvu (fun i j => by
        have h := ha i j
        by_cases hi : A i x <;> by_cases hj : A j x
        · rw [hv i hi, hv j hj, proj_cons_pos _ hj, proj_cons_pos _ hi] at h
          exact (List.cons.inj h).2
        · rwa [hv i hi, hv' j hj, proj_cons_neg _ hj] at h
        · rwa [hv' i hi, hv j hj, proj_cons_neg _ hi] at h
        · rwa [hv' i hi, hv' j hj] at h) (fun p hp => by
        refine hc (p.1, p.2 + if x == p.1 then 1 else 0) ?_
        refine Relation.TransGen.lift
          (fun p : L × ℕ => (p.1, p.2 + if x == p.1 then 1 else 0)) ?_ _ _ hp
        rintro p q ⟨i, h⟩
        refine ⟨i, ?_⟩
        by_cases hi : A i x
        · rw [hv i hi]; exact h.cons x
        · have hp' : x ≠ p.1 := fun e => hi (e ▸ hvu i _ (mem_of_lt_count h.left))
          have hq' : x ≠ q.1 := fun e => hi (e ▸ hvu i _ (mem_of_lt_count h.right))
          rw [hv' i hi]
          simpa [hp', hq'] using h) rfl
    refine ⟨x :: w, fun i _ => ?_⟩
    by_cases hi : A i x
    · rw [proj_cons_pos _ hi, hw i trivial, ← hv i hi]
    · rw [proj_cons_neg _ hi, hw i trivial, ← hv' i hi]

private theorem agree_of_count (hu : RecordsWithin A u)
    (hn : ∀ i j x, A i x → A j x → (u i).count x = (u j).count x)
    (hc : ∀ p, ¬ Relation.TransGen (Precedes u) p p) : PairwiseAgree A u := by
  have hzero : ∀ i j x, ¬ (A i x ∧ A j x) → (proj (A j) (u i)).count x = 0 := fun i j x h =>
    List.count_eq_zero.2 fun hx => h ⟨hu i x ((mem_proj _).1 hx).1, ((mem_proj _).1 hx).2⟩
  refine fun i j => eq_of_count_of_before [] (fun x => ?_) (fun p q h1 h2 => ?_)
  · by_cases h : A i x ∧ A j x
    · simpa [count_proj _ h.1, count_proj _ h.2] using hn i j x h.1 h.2
    · simpa [hzero i j x h] using (hzero j i x fun h' => h h'.symm).symm
  · simp only [List.nil_append] at h1 h2
    have m1 := (mem_proj _).1 (mem_of_lt_count h1.left)
    have m2 := (mem_proj _).1 (mem_of_lt_count h1.right)
    rw [before_proj m1.2 m2.2] at h1
    rw [before_proj (hu i _ m2.1) (hu i _ m1.1)] at h2
    exact hc p ((Relation.TransGen.single ⟨i, h1⟩).tail ⟨j, h2⟩)

theorem hasCommonHistory_iff : HasCommonHistory A u Set.univ ↔
    RecordsWithin A u ∧ {x | ∃ i, x ∈ u i}.Finite ∧
    (∀ i j x, A i x → A j x → (u i).count x = (u j).count x) ∧
    ∀ p, ¬ Relation.TransGen (Precedes u) p p := by
  classical
  constructor
  · intro h
    have hu : RecordsWithin A u := fun i x hx => by
      obtain ⟨w, hw⟩ := h
      rw [← hw i trivial] at hx
      exact ((mem_proj _).1 hx).2
    refine ⟨hu, ?_, fun i j x hi hj => ?_, fun p hp => h.not_transGen hu p
      (Relation.TransGen.mono (fun _ _ ⟨i, hi⟩ => ⟨i, trivial, hi⟩) _ _ hp)⟩ <;> obtain ⟨w, hw⟩ := h
    · refine (List.finite_toSet w).subset ?_
      rintro x ⟨i, hx⟩
      rw [← hw i trivial] at hx
      exact ((mem_proj _).1 hx).1
    · rw [← hw i trivial, ← hw j trivial, count_proj _ hi, count_proj _ hj]
  · rintro ⟨hu, hf, hn, hc⟩
    have ha := agree_of_count hu hn hc
    -- observers who watch the same kinds among those that occur have the same record: keep one of each
    let seen : Set L := {x | ∃ i, x ∈ u i}
    let g : ι → Set L := fun i => {x | x ∈ seen ∧ A i x}
    have : Finite (Set.range g) := hf.finite_subsets.subset (by
      rintro _ ⟨i, rfl⟩; exact fun x hx => hx.1)
    choose r hr using fun s : Set.range g => s.2
    obtain ⟨w, hw⟩ := exists_of_finite (A := fun s => A (r s)) (u := fun s => u (r s))
      (fun s => hu (r s)) (fun s t => ha _ _)
      fun p hp => hc p (Relation.TransGen.mono (fun _ _ ⟨i, hi⟩ => ⟨r i, hi⟩) _ _ hp)
    refine ⟨proj (· ∈ seen) w, fun i _ => ?_⟩
    let s : Set.range g := ⟨g i, i, rfl⟩
    have hs : ∀ x ∈ seen, (A i x ↔ A (r s) x) := fun x hx => by
      have := congrArg (x ∈ ·) (hr s)
      simp only [g, s, Set.mem_ofPred_eq, hx, true_and, eq_iff_iff] at this
      exact this.symm
    rw [proj_congr (A i) (A (r s)) fun x hx => hs x ((mem_proj _).1 hx).2, proj_proj, hw s trivial,
      proj_of_all _ fun x hx => ⟨_, hx⟩]
    calc u (r s) = proj (A i) (u (r s)) :=
          (proj_of_all _ fun x hx => (hs x ⟨_, hx⟩).2 (hu _ x hx)).symm
      _ = proj (A (r s)) (u i) := ha _ _
      _ = u i := proj_of_all _ fun x hx => (hs x ⟨_, hx⟩).1 (hu _ x hx)

end

/-! ### Records that may omit occurrences -/

theorem exists_nodup_sublists_iff {u : ι → List L} : (∃ w : List L, w.Nodup ∧ ∀ i, (u i).Sublist w) ↔
    {x | ∃ i, x ∈ u i}.Finite ∧ ∀ x, ¬ Relation.TransGen (fun x y => ∃ i, [x, y].Sublist (u i)) x x := by
  classical
  let r : L → L → Prop := fun x y => ∃ i, [x, y].Sublist (u i)
  constructor
  · rintro ⟨w, hw, hu⟩
    refine ⟨(List.finite_toSet w).subset fun x ⟨i, hx⟩ => (hu i).subset hx, fun x hx => ?_⟩
    have key {x y} (h : Relation.TransGen r x y) : w.idxOf x < w.idxOf y := by
      have step {x y} : r x y → w.idxOf x < w.idxOf y := fun ⟨i, h⟩ => by
        obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 (h.trans (hu i))
        have h0 := hf ⟨0, by simp⟩
        have h1 := hf ⟨1, by simp⟩
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
        rw [h0, h1, hw.idxOf_getElem, hw.idxOf_getElem]
        exact f.strictMono (by simp)
      induction h with
      | single h => exact step h
      | tail _ h ih => exact ih.trans (step h)
    exact (key hx).false
  · rintro ⟨hf, hc⟩
    have hu i : (u i).Nodup := List.nodup_iff_sublist.2 fun x hx => hc x (.single ⟨i, hx⟩)
    have : IsPartialOrder L (Relation.ReflTransGen r) :=
      { refl := fun _ => .refl
        trans := fun _ _ _ => .trans
        antisymm := fun x y h h' => by
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with e | h
          · exact e.symm
          · exact (hc x (h.trans_left h')).elim }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder (Relation.ReflTransGen r)
    refine ⟨hf.toFinset.sort s, Finset.sort_nodup _ _, fun i => ?_⟩
    refine List.sublist_of_subperm_of_pairwise (r := s) ((hu i).subperm fun x hx => ?_) ?_ (Finset.pairwise_sort _ _)
    · exact (Finset.mem_sort _).2 (hf.mem_toFinset.2 ⟨i, hx⟩)
    · exact List.pairwise_iff_forall_sublist.2 fun h => hrs _ _ (.single ⟨i, h⟩)

/-! ### Circuits of kinds -/

section Cycles
variable {O : Type} {r : O → O → Prop}

private theorem cycle_of_path {n : ℕ} (hn : 0 < n) (h : ℕ → O) (hr : ∀ t < n, r (h t) (h (t + 1)))
    (he : h n = h 0) : ∃ f : ZMod n → O, ∀ t, r (f t) (f (t + 1)) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun t => h t.val, fun t => ?_⟩
  have ht := ZMod.val_lt t
  have hv : (t + 1).val = (t.val + 1) % n := by
    rw [← ZMod.val_natCast n (t.val + 1)]; simp
  have := hr _ ht
  simp only [hv]
  rcases Nat.lt_or_ge (t.val + 1) n with hlt | hge
  · rwa [Nat.mod_eq_of_lt hlt]
  · have e : t.val + 1 = n := by omega
    rw [e, Nat.mod_self, ← he]
    rwa [e] at this

private theorem path_of_transGen {p q : O} (h : Relation.TransGen r p q) :
    ∃ n > 0, ∃ g : ℕ → O, g 0 = p ∧ g n = q ∧ ∀ t < n, r (g t) (g (t + 1)) := by
  induction h with
  | @single q h =>
    exact ⟨1, one_pos, fun t => if t = 0 then p else q, by simp, by simp, fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa using h⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn, g, h0, h1, hg⟩ := ih
    refine ⟨n + 1, by omega, fun t => if t ≤ n then g t else c, by simp [h0], by simp, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t n with hlt | hge
    · simpa [hlt.le, Nat.succ_le_iff.2 hlt] using hg t hlt
    · obtain rfl : t = n := by omega
      simpa [h1] using hbc

private theorem transGen_of_cycle {n : ℕ} (hn : 0 < n) {f : ZMod n → O}
    (hf : ∀ t, r (f t) (f (t + 1))) : Relation.TransGen r (f 0) (f 0) := by
  have : ∀ m : ℕ, Relation.TransGen r (f 0) (f ((m + 1 : ℕ) : ZMod n)) := by
    intro m
    induction m with
    | zero => simpa using Relation.TransGen.single (hf 0)
    | succ m ih => exact ih.tail (by simpa using hf ((m + 1 : ℕ) : ZMod n))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [ZMod.natCast_self] using this m

private theorem exists_shortest_cycle {p : O} (h : Relation.TransGen r p p) :
    ∃ n > 0, ∃ f : ZMod n → O, (∀ t, r (f t) (f (t + 1))) ∧
      ∀ (s : ZMod n) (j : ℕ), 2 ≤ j → j + 2 ≤ n →
        f s ≠ f (s + j) ∧ ¬ r (f s) (f (s + j)) ∧ ¬ r (f (s + j)) (f s) := by
  classical
  have hex : ∃ n, 0 < n ∧ ∃ f : ZMod n → O, ∀ t, r (f t) (f (t + 1)) := by
    obtain ⟨n, hn, g, h0, h1, hg⟩ := path_of_transGen h
    exact ⟨n, hn, cycle_of_path hn g hg (h1.trans h0.symm)⟩
  obtain ⟨hn, f, hf⟩ := Nat.find_spec hex
  have hmin : ∀ m, 0 < m → m < Nat.find hex → ¬ ∃ f : ZMod m → O, ∀ t, r (f t) (f (t + 1)) :=
    fun m hm hlt hc => Nat.find_min hex hlt ⟨hm, hc⟩
  generalize Nat.find hex = n at *
  have step : ∀ (s : ZMod n) (t : ℕ), r (f (s + t)) (f (s + (t + 1 : ℕ))) := fun s t => by
    simpa [add_assoc] using hf (s + t)
  refine ⟨n, hn, f, hf, fun s j hj hjn => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩⟩
  · exact hmin j (by omega) (by omega) (cycle_of_path (by omega) (fun t => f (s + t))
      (fun t _ => step s t) (by simpa using e.symm))
  · refine hmin (n - j + 1) (by omega) (by omega) (cycle_of_path (by omega)
      (fun t => if t = 0 then f s else f (s + (j + (t - 1) : ℕ))) (fun t ht => ?_) ?_)
    · rcases Nat.eq_zero_or_pos t with rfl | h0
      · simpa using e
      · have := step s (j + (t - 1))
        rw [show j + (t - 1) + 1 = j + (t + 1 - 1) by omega] at this
        simpa only [h0.ne', ite_false, Nat.succ_ne_zero] using this
    · have : j + (n - j + 1 - 1) = n := by omega
      simp only [Nat.succ_ne_zero, ite_false, ite_true, this]
      simp
  · refine hmin (j + 1) (by omega) (by omega) (cycle_of_path (by omega)
      (fun t => if t ≤ j then f (s + t) else f s) (fun t ht => ?_) (by simp))
    rcases Nat.lt_or_ge t j with hlt | hge
    · simpa only [hlt.le, Nat.succ_le_iff.2 hlt, ite_true] using step s t
    · obtain rfl : t = j := by omega
      simpa using e

end Cycles

private theorem around {n : ℕ} (hn : 3 ≤ n) (s t : ZMod n) :
    t = s ∨ t = s + 1 ∨ t + 1 = s ∨ ∃ j : ℕ, 2 ≤ j ∧ j + 2 ≤ n ∧ t = s + j := by
  have : NeZero n := ⟨by omega⟩
  have hlt := ZMod.val_lt (t - s)
  have ht : t = s + ((t - s).val : ℕ) := by simp
  generalize (t - s).val = j at *
  subst ht
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j <;> simp
  · rcases Nat.lt_or_ge n (j + 2) with h' | h'
    · right; right; left
      have : ((j + 1 : ℕ) : ZMod n) = 0 := by
        rw [show j + 1 = n by omega]; simp
      rw [add_assoc]; simpa using this
    · exact Or.inr (Or.inr (Or.inr ⟨j, h, h', rfl⟩))

theorem recordsWithin_of_locally_common {u : ι → List L} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) : RecordsWithin A u := fun i x hx => by
  obtain ⟨w, hw⟩ := h {i} (by simpa using hk)
  rw [← hw i (by simp)] at hx
  exact ((mem_proj _).1 hx).2

private theorem proj_eq_of_sublist {P : L → Prop} [DecidablePred P] {l w : List L} (h : l.Sublist w)
    (hw : w.Nodup) (hP : ∀ x ∈ w, P x → x ∈ l) : proj P w = proj P l :=
  ((h.filter _).eq_of_length_le ((hw.filter _).subperm fun x hx => by
    have := (mem_proj P).1 hx
    exact (mem_proj P).2 ⟨hP x this.1 this.2, this.2⟩).length_le).symm

theorem Circuit.short_records {n k : ℕ} {c : ZMod n → L} (h : Circuit A n c) (hk : 2 ≤ k)
    (hn : k < n) : ∃ u : ι → List L, {x | ∃ i, x ∈ u i}.Finite ∧ (∀ i, (u i).Nodup ∧ (u i).length ≤ 2) ∧
      (∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) ∧ ¬ HasCommonHistory A u Set.univ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  choose e he using h.narrow
  have hne : ∀ t, c t ≠ c (t + 1) := fun t hh => by simpa using h.injective hh
  -- `i` watches both ends of a link only if it is the link at `e i`
  have hend : ∀ i t, A i (c t) → A i (c (t + 1)) → t = e i := fun i t h1 h2 => by
    rcases he i t h1 with h1 | rfl
    · exact h1
    · rcases he i _ h2 with h2 | h2
      · have h0 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h2
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact absurd (Nat.le_of_dvd two_pos h0) (by omega)
      · simp at h2
  refine ⟨fun i => proj (A i) [c (e i), c (e i + 1)], (Set.finite_range c).subset ?_, fun i => ⟨?_, ?_⟩,
    fun S hS => ?_, fun ⟨w, hw⟩ => ?_⟩
  · rintro x ⟨i, hx⟩
    have := ((mem_proj _).1 hx).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> exact ⟨_, rfl⟩
  · exact List.Nodup.filter _ (by simpa using hne _)
  · exact List.length_filter_le _ _
  · obtain ⟨t, ht⟩ : ∃ t, ∀ i ∈ S, ¬ (A i (c t) ∧ A i (c (t + 1))) := by
      by_contra hcon
      push Not at hcon
      choose g hg using hcon
      have := Finset.card_le_card_of_injOn (s := Finset.univ) g (fun t _ => (hg t).1) fun a _ b _ hab => by
        rw [hend _ a (hg a).2.1 (hg a).2.2, hend _ b (hg b).2.1 (hg b).2.2, hab]
      simp only [Finset.card_univ, ZMod.card] at this
      omega
    -- the circle read from `t + 1` round to `t`
    let f : ℕ → L := fun m => c (t + 1 + m)
    have hw : ((List.range n).map f).Nodup := List.Nodup.map_on (fun a ha b hb hab => by
      have := congrArg ZMod.val (add_left_cancel (h.injective hab))
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 ha),
        Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this) List.nodup_range
    have hsub : ∀ {a b}, a < b → b < n → [f a, f b].Sublist ((List.range n).map f) := fun {a b} hab hb => by
      have h1 : [a, b].Sublist (List.range (b + 1)) := by
        rw [List.range_succ]
        exact (List.singleton_sublist.2 (List.mem_range.2 hab)).append (.refl [b])
      exact (h1.trans (List.range_sublist.2 hb)).map f
    have honly : ∀ i, ∀ x ∈ (List.range n).map f, A i x → x = c (e i) ∨ x = c (e i + 1) := fun i x hx hi => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      exact (he i _ hi).imp (congrArg c) (congrArg c)
    refine ⟨(List.range n).map f, fun i hi => ?_⟩
    obtain ⟨m, hm, hem⟩ : ∃ m < n, e i = t + 1 + (m : ℕ) := ⟨(e i - (t + 1)).val, ZMod.val_lt _, by simp⟩
    rcases Nat.lt_or_ge (m + 1) n with hlt | hge
    · have e1 : f m = c (e i) := by simp [f, hem]
      have e2 : f (m + 1) = c (e i + 1) := by simp [f, hem, add_assoc]
      have := hsub (Nat.lt_succ_self m) hlt
      rw [e1, e2] at this
      exact proj_eq_of_sublist this hw fun x hx hi => by simpa using honly i x hx hi
    · have hmn : ((m : ℕ) : ZMod n) + 1 = 0 := by
        rw [← Nat.cast_succ, show m.succ = n by omega, ZMod.natCast_self]
      have het : e i = t := by rw [hem]; linear_combination hmn
      have e1 : f 0 = c (e i + 1) := by simp [f, het]
      have e2 : f m = c (e i) := by simp [f, hem]
      have := hsub (show 0 < m by omega) hm
      rw [e1, e2] at this
      rw [proj_eq_of_sublist this hw fun x hx hi => by simpa [or_comm] using honly i x hx hi]
      have := ht i hi
      rw [← het] at this
      by_cases h1 : A i (c (e i))
      · have h2 := fun h2 => this ⟨h1, h2⟩
        simp only [proj_cons_neg _ h2, proj_cons_pos _ h1]
      · simp [proj, List.filter_cons, h1]
  · -- on the circle some kind would come last
    let r : ZMod n → ZMod n → Prop := fun s t => Before w (c t, 0) (c s, 0)
    have : IsTrans _ r := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl r := ⟨fun _ => not_before_self⟩
    obtain ⟨t, -, ht⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ ⟨0, trivial⟩
    obtain ⟨i, h1, h2⟩ := h.linked t
    refine ht (t + 1) trivial ((before_proj (P := A i) h1 h2).1 ?_)
    obtain rfl := hend i t h1 h2
    rw [hw i trivial]
    refine ⟨[c (e i)], ?_, ?_, ?_, ?_⟩ <;> simp [proj, h1, h2, hne]

theorem locally_common_suffices_iff_circuit [Finite ι] {k : ℕ} (hk : 2 ≤ k) :
    (∀ u, RecordsWithin A u → (∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) →
      HasCommonHistory A u Set.univ) ↔
      ∀ n > k, ¬ ∃ c, Circuit A n c := by
  classical
  constructor
  · rintro h n hn ⟨c, hc⟩
    obtain ⟨u, -, -, h1, h2⟩ := hc.short_records hk hn
    exact h2 (h u (recordsWithin_of_locally_common (by omega) h1) h1)
  · intro hno u hu hloc
    have ha : PairwiseAgree A u := fun i j => (hasCommonHistory_pair_iff hu i j).1 <| by
      simpa using hloc {i, j} (Finset.card_le_two.trans hk)
    by_contra hcom
    obtain ⟨p, hp⟩ : ∃ p, Relation.TransGen (Precedes u) p p := by
      by_contra hcon
      push Not at hcon
      exact hcom (exists_of_finite hu ha hcon)
    obtain ⟨n, hn, f, hf, hshort⟩ := exists_shortest_cycle hp
    have : NeZero n := ⟨hn.ne'⟩
    choose o ho using hf
    have hA : ∀ t, A (o t) (f t).1 := fun t => hu _ _ (mem_of_lt_count (ho t).left)
    have hA' : ∀ t, A (o t) (f (t + 1)).1 := fun t => hu _ _ (mem_of_lt_count (ho t).right)
    have hkn : k < n := by
      by_contra hle
      have hS : (Finset.univ.image o).card ≤ k :=
        Finset.card_image_le.trans (by simpa [ZMod.card] using hle)
      refine (hloc _ hS).not_transGen hu (f 0) (transGen_of_cycle hn fun t => ?_)
      exact ⟨o t, by simp, ho t⟩
    have hcount : ∀ i t, A i (f t).1 → (f t).2 < (u i).count (f t).1 := fun i t hi => by
      rw [← count_proj _ (hA t), ← ha, count_proj _ hi]
      exact (ho t).left
    have hfar : ∀ i s (j : ℕ), 2 ≤ j → j + 2 ≤ n → A i (f s).1 → ¬ A i (f (s + j)).1 := by
      intro i s j h2 hj h h'
      obtain ⟨hne, h3, h4⟩ := hshort s j h2 hj
      rcases before_or_before (hcount i s h) (hcount i _ h') hne with hb | hb
      · exact h3 ⟨i, hb⟩
      · exact h4 ⟨i, hb⟩
    have hthree : ∀ i s, A i (f s).1 → A i (f (s + 1)).1 → ¬ A i (f (s + 1 + 1)).1 := by
      intro i s h0 h1 h2
      have e2 : s + 1 + 1 = s + ((2 : ℕ) : ZMod n) := by push_cast; ring
      rcases Nat.lt_or_ge n 4 with h | h
      · obtain rfl : n = 3 := by omega
        have hall : ∀ t, A i (f t).1 := fun t => by
          have : t = s ∨ t = s + 1 ∨ t = s + 1 + 1 := by
            clear * -; revert s t; decide
          rcases this with rfl | rfl | rfl <;> assumption
        exact not_transGen_before (transGen_of_cycle hn fun t =>
          before_iff_of_agree hu ha (ho t) (hall t) (hall (t + 1)))
      · exact hfar i s 2 le_rfl h h0 (e2 ▸ h2)
    have hnext : ∀ s, (f s).1 ≠ (f (s + 1)).1 := fun s e =>
      hthree (o (s + 1)) s (e ▸ hA (s + 1)) (hA (s + 1)) (hA' (s + 1))
    refine hno n hkn ⟨fun t => (f t).1, ⟨fun s t e => ?_, fun t => ⟨o t, hA t, hA' t⟩, fun i => ?_⟩⟩
    · change (f s).1 = (f t).1 at e
      rcases around (by omega) s t with h | rfl | rfl | ⟨j, h2, hj, rfl⟩
      · exact h.symm
      · exact absurd e (hnext s)
      · exact absurd e.symm (hnext t)
      · exact absurd (e ▸ hA s) (hfar (o s) s j h2 hj (hA s))
    · by_cases hs : ∃ s, A i (f s).1
      · obtain ⟨s, hs⟩ := hs
        by_cases hs1 : A i (f (s + 1)).1
        · refine ⟨s, fun t ht => ?_⟩
          rcases around (by omega) s t with h | h | rfl | ⟨j, h2, hj, rfl⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hs1 (hthree i t ht hs)
          · exact absurd ht (hfar i s j h2 hj hs)
        · refine ⟨s - 1, fun t ht => ?_⟩
          rcases around (by omega) s t with h | rfl | rfl | ⟨j, h2, hj, rfl⟩
          · exact Or.inr (by simpa using h)
          · exact absurd ht hs1
          · exact Or.inl (by simp)
          · exact absurd ht (hfar i s j h2 hj hs)
      · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hs⟩

theorem pairwise_suffices_iff_circuit [Finite ι] :
    (∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ) ↔
      ∀ n ≥ 3, ¬ ∃ c, Circuit A n c := by
  classical
  refine Iff.trans ?_ (locally_common_suffices_iff_circuit (A := A) le_rfl)
  refine forall_congr' fun u => forall_congr' fun hu => imp_congr_left ⟨fun ha S hS => ?_, fun h i j => ?_⟩
  · have hpair : ∀ i j, HasCommonHistory A u {i, j} := fun i j =>
      (hasCommonHistory_pair_iff hu i j).2 (ha i j)
    obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    · obtain rfl := Finset.card_eq_zero.1 h
      exact ⟨[], by simp⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
      simpa using hpair i i
    · obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.1 h
      simpa using hpair i j
  · exact (hasCommonHistory_pair_iff hu i j).1 (by simpa using h {i, j} Finset.card_le_two)

/-! ### The graph of kinds watched together -/

theorem circuit_iff_induced_cycle (A : ι → L → Prop) {n : ℕ} (hn : 4 ≤ n) :
    (∃ c, Circuit A n c) ↔ Nonempty (SimpleGraph.cycleGraph n ↪g Together A) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 + 2 := ⟨n - 4, by omega⟩
  have hadj0 : ∀ s t : Fin (m + 2 + 2),
      (SimpleGraph.cycleGraph (m + 2 + 2)).Adj s t ↔ t = s + 1 ∨ s = t + 1 := by
    intro s t
    rw [SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · exact Or.inr (sub_eq_iff_eq_add'.1 h)
      · exact Or.inl (sub_eq_iff_eq_add'.1 h)
    · rintro (h | h)
      · exact Or.inr (sub_eq_iff_eq_add'.2 h)
      · exact Or.inl (sub_eq_iff_eq_add'.2 h)
  have hadj : ∀ s t : ZMod (m + 2 + 2),
      (SimpleGraph.cycleGraph (m + 2 + 2)).Adj s t ↔ t = s + 1 ∨ s = t + 1 := hadj0
  have : Fact (1 < m + 2 + 2) := ⟨by omega⟩
  have ne1 : ∀ s : ZMod (m + 2 + 2), s ≠ s + 1 := fun s h => by simp at h
  have small : ∀ j : ℕ, 0 < j → j < 4 → ((j : ℕ) : ZMod (m + 2 + 2)) ≠ 0 := fun j h0 h4 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨⟨c, hc.injective⟩, fun {s t} => ?_⟩⟩
    refine Iff.trans ?_ (hadj s t).symm
    constructor
    · rintro ⟨hne, i, h1, h2⟩
      have hst : s ≠ t := fun e => hne (congrArg c e)
      obtain ⟨e, he⟩ := hc.narrow i
      rcases he s h1 with rfl | rfl <;> rcases he t h2 with rfl | rfl
      · exact absurd rfl hst
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hst
    · rintro (rfl | rfl)
      · exact ⟨fun e => ne1 _ (hc.injective e), hc.linked s⟩
      · obtain ⟨i, a, b⟩ := hc.linked t
        exact ⟨fun e => ne1 _ (hc.injective e).symm, i, b, a⟩
  · rintro ⟨φ₀⟩
    let φ : ZMod (m + 2 + 2) ↪ L := φ₀.toEmbedding
    have hφ : ∀ s t : ZMod (m + 2 + 2), (Together A).Adj (φ s) (φ t) ↔ t = s + 1 ∨ s = t + 1 :=
      fun s t => (φ₀.map_rel_iff (a := s) (b := t)).trans (hadj s t)
    refine ⟨fun t => φ t, φ.injective, fun t => ((hφ t (t + 1)).2 (Or.inl rfl)).2, fun i => ?_⟩
    have near : ∀ s t : ZMod (m + 2 + 2), A i (φ s) → A i (φ t) → t = s ∨ t = s + 1 ∨ s = t + 1 := by
      intro s t h1 h2
      by_cases e : t = s
      · exact Or.inl e
      · exact Or.inr ((hφ s t).1 ⟨fun h => e (φ.injective h).symm, i, h1, h2⟩)
    by_cases hs : ∃ s : ZMod (m + 2 + 2), A i (φ s) ∧ A i (φ (s + 1))
    · obtain ⟨s, h0, h1⟩ := hs
      refine ⟨s, fun t ht => ?_⟩
      rcases near s t h0 ht with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · subst h
        rcases near _ _ h1 ht with h | h | h
        · exact absurd (by push_cast; linear_combination -h) (small 2 (by omega) (by omega))
        · exact absurd (by push_cast; linear_combination -h) (small 3 (by omega) (by omega))
        · exact Or.inr (by exact absurd (by push_cast; linear_combination h) (small 1 (by omega) (by omega)))
    · push Not at hs
      by_cases h : ∃ s : ZMod (m + 2 + 2), A i (φ s)
      · obtain ⟨s, h0⟩ := h
        refine ⟨s, fun t ht => ?_⟩
        rcases near s t h0 ht with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ h0) (hs t ht)
      · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ h⟩

theorem circuit_three_iff (A : ι → L → Prop) :
    (∃ c, Circuit A 3 c) ↔ ∃ x y z, (Together A).Adj x y ∧ (Together A).Adj y z ∧ (Together A).Adj z x ∧
      ∀ i, ¬ (A i x ∧ A i y ∧ A i z) := by
  constructor
  · rintro ⟨c, hc⟩
    have hd : ∀ s t, s ≠ t → c s ≠ c t := fun s t h e => h (hc.injective e)
    refine ⟨c 0, c 1, c 2, ⟨hd _ _ (by decide), hc.linked 0⟩, ⟨hd _ _ (by decide), hc.linked 1⟩,
      ⟨hd _ _ (by decide), hc.linked 2⟩, fun i ⟨h0, h1, h2⟩ => ?_⟩
    obtain ⟨e, he⟩ := hc.narrow i
    have a := he 0 h0; have b := he 1 h1; have d := he 2 h2
    clear * - a b d
    revert e; decide
  · rintro ⟨x, y, z, ⟨xy, h1⟩, ⟨yz, h2⟩, ⟨zx, h3⟩, h⟩
    let c : ZMod 3 → L := (![x, y, z] : Fin 3 → L)
    have c0 : c 0 = x := rfl
    have c1 : c 1 = y := rfl
    have c2 : c 2 = z := rfl
    have all : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    refine ⟨c, fun s t e => ?_, fun t => ?_, fun i => ?_⟩
    · rcases all s with rfl | rfl | rfl <;> rcases all t with rfl | rfl | rfl <;>
        first
          | rfl
          | exact absurd e xy
          | exact absurd e yz
          | exact absurd e zx
          | exact absurd e.symm xy
          | exact absurd e.symm yz
          | exact absurd e.symm zx
    · rcases all t with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    · by_cases a : A i x
      · by_cases b : A i y
        · refine ⟨0, fun t ht => ?_⟩
          rcases all t with rfl | rfl | rfl
          · decide
          · decide
          · exact absurd ⟨a, b, ht⟩ (h i)
        · refine ⟨2, fun t ht => ?_⟩
          rcases all t with rfl | rfl | rfl
          · decide
          · exact absurd ht b
          · decide
      · refine ⟨1, fun t ht => ?_⟩
        rcases all t with rfl | rfl | rfl
        · exact absurd ht a
        · decide
        · decide

theorem locally_common_suffices_iff [Finite ι] {A : ι → L → Prop} [∀ i, DecidablePred (A i)]
    {k : ℕ} (hk : 3 ≤ k) :
    (∀ u, RecordsWithin A u → (∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) →
      HasCommonHistory A u Set.univ) ↔
      ∀ n > k, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A) := by
  rw [locally_common_suffices_iff_circuit (by omega)]
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  rw [circuit_iff_induced_cycle A (by omega), not_nonempty_iff]

theorem pairwise_suffices_iff [Finite ι] {A : ι → L → Prop} [∀ i, DecidablePred (A i)] :
    (∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ) ↔
      (∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A)) ∧
      ∀ x y z, (Together A).Adj x y → (Together A).Adj y z → (Together A).Adj z x →
        ∃ i, A i x ∧ A i y ∧ A i z := by
  rw [pairwise_suffices_iff_circuit]
  constructor
  · refine fun h => ⟨fun n hn => ?_, fun x y z h1 h2 h3 => ?_⟩
    · rw [← not_nonempty_iff, ← circuit_iff_induced_cycle A hn]; exact h n (by omega)
    · by_contra hcon
      push Not at hcon
      exact h 3 le_rfl ((circuit_three_iff A).2 ⟨x, y, z, h1, h2, h3, fun i ⟨a, b, d⟩ => hcon i a b d⟩)
  · rintro ⟨h, h'⟩ n hn hc
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · obtain rfl : n = 3 := by omega
      obtain ⟨x, y, z, h1, h2, h3, h5⟩ := (circuit_three_iff A).1 hc
      obtain ⟨i, hi⟩ := h' x y z h1 h2 h3
      exact h5 i hi
    · exact (h n h4).false ((circuit_iff_induced_cycle A h4).1 hc).some

namespace Examples.ThreeRecords

/-- Of three kinds, observer `i` watches the two other than `i`. -/
def Watches (i x : Fin 3) : Prop := x ≠ i

instance (i : Fin 3) : DecidablePred (Watches i) := fun x => inferInstanceAs (Decidable (x ≠ i))

/-- `1` before `2`, `2` before `0`, `0` before `1`. -/
def record : Fin 3 → List (Fin 3) := ![[1, 2], [2, 0], [0, 1]]

theorem agree_no_common : RecordsWithin Watches record ∧ PairwiseAgree Watches record ∧
    ¬ HasCommonHistory Watches record Set.univ := by
  have hu : RecordsWithin Watches record := by unfold RecordsWithin Watches record; decide
  refine ⟨hu, by unfold PairwiseAgree; decide, fun h => ?_⟩
  have h0 : Before (record 0) (1, 0) (2, 0) := ⟨[1], by decide⟩
  have h1 : Before (record 1) (2, 0) (0, 0) := ⟨[2], by decide⟩
  have h2 : Before (record 2) (0, 0) (1, 0) := ⟨[0], by decide⟩
  exact h.not_transGen hu (1, 0)
    (((Relation.TransGen.single ⟨0, trivial, h0⟩).tail ⟨1, trivial, h1⟩).tail ⟨2, trivial, h2⟩)

end Examples.ThreeRecords

namespace Examples.SameKind

/-- Two observers of one and the same kind. -/
abbrev Watches (_ : Fin 2) (_ : Unit) : Prop := True

/-- One recorded it once, the other never. -/
def record : Fin 2 → List Unit := ![[()], []]

theorem two_le_needed : (∀ n > 1, ¬ ∃ c, Circuit Watches n c) ∧ RecordsWithin Watches record ∧
    (∀ S : Finset (Fin 2), S.card ≤ 1 → HasCommonHistory Watches record S) ∧
    ¬ HasCommonHistory Watches record Set.univ := by
  refine ⟨fun n hn ⟨c, hc⟩ => ?_, fun _ _ _ => trivial, fun S hS => ?_, fun ⟨w, hw⟩ => ?_⟩
  · have : Fact (1 < n) := ⟨hn⟩
    exact absurd (hc.injective (Subsingleton.elim (c 0) (c 1))) zero_ne_one
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
    · obtain rfl := Finset.card_eq_zero.1 h
      exact ⟨[], by simp⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨record i, by simp [proj]⟩
  · exact absurd ((hw 0 trivial).symm.trans (hw 1 trivial)) (by simp [record])

end Examples.SameKind

namespace Examples.InfinitelyMany

theorem finite_needed :
    (∀ S : Finset ℕ, HasCommonHistory (fun i x => x = i) (fun i : ℕ => [i]) S) ∧
    Together (fun i x : ℕ => x = i) = ⊥ ∧
    ¬ HasCommonHistory (fun i x => x = i) (fun i : ℕ => [i]) Set.univ := by
  refine ⟨fun S => ⟨S.toList, fun i hi => ?_⟩, ?_, fun h => ?_⟩
  · have h : proj (fun x => x = i) S.toList = List.replicate (S.toList.count i) i := by
      rw [← List.filter_beq]; exact List.filter_congr fun x _ => by simp [beq_eq_decide]
    rw [h, List.count_eq_one_of_mem S.nodup_toList (by simpa using hi)]; rfl
  · ext x y
    simp only [Together, SimpleGraph.bot_adj, iff_false]
    rintro ⟨hne, i, rfl, rfl⟩
    exact hne rfl
  · exact Set.infinite_univ ((hasCommonHistory_iff.1 h).2.1.subset fun i _ => ⟨i, by simp⟩)

end Examples.InfinitelyMany

end Cascade.Histories.JointReturns.CommonHistory
