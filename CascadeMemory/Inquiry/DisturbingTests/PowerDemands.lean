import CascadeMemory.Assembly.Ports.ConstantPowerLoads
import CascadeMemory.Inquiry.DisturbingTests.AffineLoadings

/-!
# Which readings settle whether a supply admits a demand

A supply gives the value `f i` at the flow `i`, and it admits the demand `P` if it has an operating state with a load
of constant power `P` (`Cascade.Assembly.Ports.Admits`).  Demands are positive and readings are exact throughout.

**Nonincreasing supplies.**  Here a reading is the value `f j` at a flow `j` of our choice.  The supplies held possible
form a class `C` of nonincreasing functions that contains every nonincreasing Lipschitz function, with any constant: all
nonincreasing functions, the continuous ones, or the Lipschitz ones.  The answers are the same for each such class.  A
class with one given Lipschitz constant is not covered.

Finitely many readings show that `P` is admitted iff one of them, at a positive flow, delivers at least `P`
(`admission_certified_iff`).  They exclude `P` iff at each positive flow some reading at no larger flow bounds the power
below `P` (`exclusion_certified_iff`), which is a finite check: some reading has a value `≤ 0`, and for each reading at
a flow `c > 0` there is one at a smaller flow whose value times `c` is at most `P` (`exclusion_certified_iff_next`).
That takes a reading at no positive flow and a reading of no positive value (`ends_of_exclusion`).  So readings that are
all at positive flows, or all of positive value, never exclude a demand, however many they are
(`exists_admits_through`); readings under proportional loads of positive conductance, at positive value, are both.

Two numbers `L ≤ U`, with `U` possibly infinite, are enough to keep from the readings while the demand changes and no
further reading is taken: the readings show that `P` is admitted iff `P ≤ L`, exclude it iff `U ≤ P`, and leave it open
in between.  `L` is the greatest power read at a positive flow, or `0` (`later_demands`).

For one given supply `f`, some finite set of readings settles `P` iff `f` admits `P`, or `f` takes a value `≤ 0` and for
each flow `c > 0` some reading below `c` bounds the power at `c` by `P` (`settled_iff`).  If `f` is continuous at
positive flows, the last condition follows from refusal: some finite set of readings settles `P` iff `f` admits `P` or
takes a value `≤ 0` (`continuous_settled_iff`).  So a continuous supply of positive values only is settled exactly on
the demands it admits.  Without continuity, a refused demand is settled if some `p < P` bounds the power at all positive
flows and `f` takes a value `≤ 0` (`excluded_of_margin`).  Such a margin is not necessary (`excluded_without_margin`),
and refusal with a value `≤ 0` is not sufficient (`refused_not_settled`).

If the readings taken do not settle the demand, no terminating inquiry is certain to decide it for every supply of `C`
through them, whatever flows it may choose (`inquiry_decides_iff`).  This is not because some supply cannot be settled.
Of the continuous nonincreasing supplies with the value `V ≥ 0` at the flow `0` and the value `0` at a given flow
`c > 0`, each is settled by finitely many readings, yet one inquiry decides `P` for them all only if `V * c ≤ P`, and
then the readings at `0` and `c` already exclude it (`settled_without_plan`, `exclusion_certified_iff_next`).

**Affine supplies** `v = E - R * i` with `E, R > 0`.  Here a reading is the value `v` under a proportional load of
conductance `g ≥ 0`, and it delivers the power `g * v ^ 2`.  Readings under finitely many loads settle the demand iff
two of the loads differ or one reading delivers at least `P` (`affine_certified_iff`).  So one reading settles exactly
the demands up to the power it delivered and excludes none, while two different loads settle every demand.  That
rests on the readings being exact and on the supply being known to have this form, whose two parameters they then
determine: for a supply known only to be nonincreasing, readings of positive value under loads exclude no demand
(`exists_admits_through`).  A further load is certain to settle the demand, whatever it reads, iff it makes two
different loads or the demand is settled already (`affine_next_test_iff`).  The power delivered at the first reading is not enough to keep for
use with a further one: two supplies deliver the same power under different loads, have the same value without load, and
differ on a demand (`power_does_not_suffice`).

Let the resistance be known to lie in `[a, b]` with `0 < a`, and take one reading `v > 0` at the flow `i ≥ 0`.  It
excludes the demand iff the supplies through it with the two extreme resistances refuse it
(`resistance_range_excludes_iff`).  It shows the demand to be admitted iff the supply with resistance `a` admits it, when
`v ≤ a * i`; iff the supply with resistance `b` admits it, when `b * i ≤ v`; and iff `P ≤ v * i` when
`a * i < v < b * i`, so that the resistance of the load lies strictly inside the range (`resistance_range_admits_iff`).
In that last case the two extremes can both admit a demand that a supply between them refuses (`extremes_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.PowerDemands

open Assembly.Ports (Admits admits_iff admits_of_le affine_admits_iff)
open Assembly.Ports.AffineWriterReader (Cons opPoint_mem)
open BoundedDisturbance (Tree)

variable {f : ℝ → ℝ} {P i : ℝ} {S : Finset ℝ} {C : Set (ℝ → ℝ)}

/-! ## Nonincreasing supplies -/

private theorem exists_bound_lt {g : ℝ → ℝ} (hP : 0 < P) (h : ∀ j ∈ S, g j < P) :
    ∃ p, 0 < p ∧ p < P ∧ ∀ j ∈ S, g j ≤ p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨P / 2, by linarith, by linarith, by simp⟩
  | insert a S _ ih =>
    obtain ⟨p, h0, h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    refine ⟨max p (g a), lt_max_of_lt_left h0, max_lt h1 (h a (by simp)), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact le_max_right _ _
    · exact (h2 j hj).trans (le_max_left _ _)

private theorem exists_lipschitz_through (hf : Antitone f) (S : Finset ℝ) :
    ∃ (g : ℝ → ℝ) (K : NNReal), Antitone g ∧ LipschitzWith K g ∧ ∀ j ∈ S, g j = f j := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · exact ⟨fun _ => 0, 0, antitone_const, LipschitzWith.const 0, by simp⟩
  obtain ⟨M, hM⟩ := ((S ×ˢ S).image fun p => (f p.1 - f p.2) / (p.2 - p.1)).exists_le
  have hslope (j : ℝ) (hj : j ∈ S) (k : ℝ) (hk : k ∈ S) : f j - max M 0 * max 0 (k - j) ≤ f k := by
    rcases le_or_gt k j with h | h
    · linarith [hf h, mul_nonneg (le_max_right M 0) (le_max_left 0 (k - j))]
    · have h1 := (div_le_iff₀ (sub_pos.2 h)).1 ((hM _ (Finset.mem_image.2
        ⟨(j, k), Finset.mk_mem_product hj hk, rfl⟩)).trans (le_max_left M 0))
      rw [max_eq_right (sub_pos.2 h).le]
      linarith
  refine ⟨fun x => S.sup' hne fun j => f j - max M 0 * max 0 (x - j), (max M 0).toNNReal, fun x y hxy => ?_,
    LipschitzWith.of_le_add_mul _ fun x y => ?_, fun k hk => ?_⟩
  · exact Finset.sup'_mono_fun fun j _ => sub_le_sub_left
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (le_max_right _ _)) _
  · rw [Real.coe_toNNReal _ (le_max_right _ _), Real.dist_eq]
    refine Finset.sup'_le _ _ fun j hj => ?_
    have h1 := Finset.le_sup' (fun j => f j - max M 0 * max 0 (y - j)) hj
    have h2 : max 0 (y - j) ≤ max 0 (x - j) + |x - y| :=
      max_le (add_nonneg (le_max_left _ _) (abs_nonneg _))
        (by linarith [le_max_right 0 (x - j), neg_abs_le (x - y)])
    have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right M 0)
    rw [mul_add] at h3
    beta_reduce at h1
    linarith
  · exact le_antisymm (Finset.sup'_le _ _ fun j hj => hslope j hj k hk)
      (le_trans (by simp) (Finset.le_sup' (fun j => f j - max M 0 * max 0 (k - j)) hk))

private theorem exists_refusing_through (hf : Antitone f) (hP : 0 < P) (h : ∀ j ∈ S, 0 < j → f j * j < P) :
    ∃ (g : ℝ → ℝ) (K : NNReal), Antitone g ∧ LipschitzWith K g ∧ (∀ j ∈ S, g j = f j) ∧ ∀ x, 0 < x → g x * x < P := by
  obtain ⟨p, hp0, hpP, hp⟩ := exists_bound_lt (S := S.filter (0 < ·)) (g := fun j => f j * j) hP
    fun j hj => h j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
  obtain ⟨e, he0, he⟩ : ∃ e, 0 < e ∧ ∀ j ∈ S, f j * e ≤ p := by
    obtain ⟨M, hM⟩ := (S.image f).exists_le
    have h1 : 0 < max M 1 := lt_max_of_lt_right one_pos
    refine ⟨p / max M 1, div_pos hp0 h1, fun j hj => ?_⟩
    rw [mul_div_assoc', div_le_iff₀ h1, mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM _ (Finset.mem_image_of_mem f hj)).trans (le_max_left _ _)) hp0.le
  obtain ⟨g, K, hg, hK, hgS⟩ := exists_lipschitz_through hf S
  have hm (x : ℝ) : 0 < max x e := lt_max_of_lt_right he0
  -- cap the supply so that it nowhere delivers more than `p`
  have hcap : LipschitzWith (p / e ^ 2).toNNReal fun x => p / max x e := LipschitzWith.of_le_add_mul _ fun x y => by
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have h1 : p / max x e - p / max y e = p / (max x e * max y e) * (max y e - max x e) := by
      have := (hm x).ne'
      have := (hm y).ne'
      field_simp
    have h2 : max y e - max x e ≤ |x - y| := by
      have : max y e ≤ max x e + |x - y| :=
        max_le (by linarith [le_max_left x e, neg_abs_le (x - y)]) (by linarith [le_max_right x e, abs_nonneg (x - y)])
      linarith
    have h3 : p / (max x e * max y e) ≤ p / e ^ 2 := by
      refine div_le_div_of_nonneg_left hp0.le (by positivity) ?_
      rw [sq]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) he0.le (hm x).le
    have h4 := mul_le_mul_of_nonneg_left h2 (div_pos hp0 (mul_pos (hm x) (hm y))).le
    have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (x - y))
    linarith
  refine ⟨fun x => min (g x) (p / max x e), _, fun x y hxy => ?_, hK.min hcap, fun j hj => ?_, fun x hx => ?_⟩
  · exact min_le_min (hg hxy) (div_le_div_of_nonneg_left hp0.le (hm x) (max_le_max hxy le_rfl))
  · beta_reduce
    rw [hgS j hj]
    refine min_eq_left ((le_div_iff₀ (hm j)).2 ?_)
    rcases le_total j e with hje | hje
    · rw [max_eq_right hje]
      exact he j hj
    · rw [max_eq_left hje]
      exact hp j (Finset.mem_filter.2 ⟨hj, he0.trans_le hje⟩)
  · refine lt_of_le_of_lt ?_ hpP
    calc min (g x) (p / max x e) * x ≤ p / max x e * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
      _ ≤ p := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hm x)]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hp0.le

private theorem antitone_raise (hf : Antitone f) (i v : ℝ) :
    Antitone fun x => if x ≤ i then max (f x) v else f x := fun x y hxy => by
  beta_reduce
  split_ifs with h1 h2 h2
  · exact max_le_max (hf hxy) le_rfl
  · exact absurd (hxy.trans h1) h2
  · exact (hf hxy).trans (le_max_left _ _)
  · exact hf hxy

theorem admission_certified_iff (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (hP : 0 < P) :
    (∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → Admits f' P) ↔ ∃ j ∈ S, 0 < j ∧ P ≤ f j * j := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨g, K, hg, hK, hgS, hlt⟩ := exists_refusing_through hf hP hn
    obtain ⟨x, hx, he⟩ := admits_iff.1 (h g (hL g K hg hK) hgS)
    exact (hlt x hx).ne he
  · rintro ⟨j, hj, hj0, h⟩ f' hf' he
    exact admits_of_le (hC f' hf') hP hj0 (by rwa [he j hj])

theorem exclusion_certified_iff (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (hP : 0 < P) :
    (∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → ¬ Admits f' P) ↔ ∀ i, 0 < i → ∃ j ∈ S, j ≤ i ∧ f j * i < P := by
  constructor
  · intro h i hi
    by_contra! hn
    -- a supply through the readings that delivers at least `P` at `i`
    have hr := antitone_raise hf i (P / i)
    obtain ⟨g, K, hg, hK, hgS⟩ := exists_lipschitz_through hr (insert i S)
    refine h g (hL g K hg hK) (fun j hj => ?_) (admits_of_le hg hP hi ?_)
    · rw [hgS j (Finset.mem_insert_of_mem hj)]
      split_ifs with hji
      · exact max_eq_left ((div_le_iff₀ hi).2 (hn j hj hji))
      · rfl
    · rw [hgS i (Finset.mem_insert_self _ _), ite_eq_left le_rfl]
      exact (div_le_iff₀ hi).1 (le_max_right _ _)
  · intro h f' hf' he ha
    obtain ⟨i, hi, hiP⟩ := admits_iff.1 ha
    obtain ⟨j, hj, hji, hlt⟩ := h i hi
    have := mul_le_mul_of_nonneg_right (hC f' hf' hji) hi.le
    rw [he j hj] at this
    linarith

private theorem bounded_iff_next (hP : 0 < P) :
    (∀ i, 0 < i → ∃ j ∈ S, j ≤ i ∧ f j * i < P) ↔
      (∃ j ∈ S, f j ≤ 0) ∧ ∀ c ∈ S, 0 < c → ∃ j ∈ S, j < c ∧ f j * c ≤ P := by
  constructor
  · refine fun h => ⟨?_, fun c _ hc => ?_⟩
    · by_contra! hn
      have hsum : ∀ j ∈ S, P / f j ≤ ∑ j ∈ S, P / f j := fun j hj =>
        Finset.single_le_sum (f := fun j => P / f j) (fun j hj => (div_pos hP (hn j hj)).le) hj
      have h0 : 0 ≤ ∑ j ∈ S, P / f j := Finset.sum_nonneg fun j hj => (div_pos hP (hn j hj)).le
      obtain ⟨j, hj, -, hlt⟩ := h (∑ j ∈ S, P / f j + 1) (by linarith)
      have := (div_le_iff₀ (hn j hj)).1 (hsum j hj)
      nlinarith [hn j hj]
    · by_contra! hn
      have hpos (j : ℝ) (hj : j ∈ S) (hjc : j < c) : 0 < f j := pos_of_mul_pos_left (hP.trans (hn j hj hjc)) hc.le
      obtain ⟨q, hq0, hqc, hq⟩ := exists_bound_lt (S := S.filter (· < c)) (g := fun j => max j (P / f j)) hc
        fun j hj => by
          obtain ⟨hj, hjc⟩ := Finset.mem_filter.1 hj
          exact max_lt hjc ((div_lt_iff₀ (hpos j hj hjc)).2 (by linarith [hn j hj hjc, mul_comm c (f j)]))
      obtain ⟨j, hj, hjq, hlt⟩ := h q hq0
      have hjc := hjq.trans_lt hqc
      have := (div_le_iff₀ (hpos j hj hjc)).1 ((le_max_right _ _).trans (hq j (Finset.mem_filter.2 ⟨hj, hjc⟩)))
      linarith [mul_comm q (f j)]
  · rintro ⟨⟨z, hz, hz0⟩, h⟩ i hi
    rcases (S.filter (i < ·)).eq_empty_or_nonempty with he | he
    · refine ⟨z, hz, ?_, (mul_nonpos_of_nonpos_of_nonneg hz0 hi.le).trans_lt hP⟩
      by_contra! hlt
      exact absurd (Finset.mem_filter.2 ⟨hz, hlt⟩) (by rw [he]; exact Finset.notMem_empty _)
    · obtain ⟨hc, hic⟩ := Finset.mem_filter.1 (Finset.min'_mem _ he)
      obtain ⟨j, hj, hjc, hle⟩ := h _ hc (hi.trans hic)
      refine ⟨j, hj, ?_, ?_⟩
      · by_contra! hij
        exact hjc.not_ge (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hj, hij⟩))
      · rcases le_or_gt (f j) 0 with h0 | h0
        · exact (mul_nonpos_of_nonpos_of_nonneg h0 hi.le).trans_lt hP
        · exact (mul_lt_mul_of_pos_left hic h0).trans_le hle

theorem exclusion_certified_iff_next (hC : ∀ g ∈ C, Antitone g)
    (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C) (hf : Antitone f) (hP : 0 < P) :
    (∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → ¬ Admits f' P) ↔
      (∃ j ∈ S, f j ≤ 0) ∧ ∀ c ∈ S, 0 < c → ∃ j ∈ S, j < c ∧ f j * c ≤ P :=
  (exclusion_certified_iff hC hL hf hP).trans (bounded_iff_next hP)

theorem ends_of_exclusion (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (hP : 0 < P) (h : ∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → ¬ Admits f' P) :
    (∃ j ∈ S, j ≤ 0) ∧ ∃ j ∈ S, f j ≤ 0 := by
  obtain ⟨⟨z, hz, hz0⟩, h⟩ := (exclusion_certified_iff_next hC hL hf hP).1 h
  refine ⟨?_, z, hz, hz0⟩
  by_contra! hn
  have hm := S.min'_mem ⟨z, hz⟩
  obtain ⟨j, hj, hlt, -⟩ := h _ hm (hn _ hm)
  exact hlt.not_ge (S.min'_le j hj)

theorem exists_admits_through (hf : Antitone f) (hP : 0 < P) (hS : (∀ j ∈ S, 0 < j) ∨ ∀ j ∈ S, 0 < f j) :
    ∃ f', Antitone f' ∧ (∃ K, LipschitzWith K f') ∧ (∀ j ∈ S, f' j = f j) ∧ Admits f' P := by
  by_contra! h
  obtain ⟨⟨j, hj, h1⟩, k, hk, h2⟩ := ends_of_exclusion (C := {g | Antitone g ∧ ∃ K, LipschitzWith K g})
    (fun _ h => h.1) (fun _ K h hK => ⟨h, K, hK⟩) hf hP fun f' hf' => h f' hf'.1 hf'.2
  exact hS.elim (fun hS => (hS j hj).not_ge h1) fun hS => (hS k hk).not_ge h2

theorem later_demands (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (S : Finset ℝ) :
    ∃ (L : ℝ) (U : WithTop ℝ), IsGreatest (insert 0 ((fun j => f j * j) '' {j | j ∈ S ∧ 0 < j})) L ∧ L ≤ U ∧
      ∀ P : ℝ, 0 < P →
        ((∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → Admits f' P) ↔ P ≤ L) ∧
          ((∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → ¬ Admits f' P) ↔ U ≤ P) := by
  have hfin : {j | j ∈ S ∧ 0 < j}.Finite := S.finite_toSet.subset fun _ h => h.1
  obtain ⟨L, hLm, hLmax⟩ := Set.exists_max_image (insert 0 ((fun j => f j * j) '' {j | j ∈ S ∧ 0 < j})) id
    ((hfin.image _).insert 0) (Set.insert_nonempty _ _)
  have hadm (P : ℝ) (hP : 0 < P) : (∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → Admits f' P) ↔ P ≤ L := by
    rw [admission_certified_iff hC hL hf hP]
    constructor
    · rintro ⟨j, hj, hj0, h⟩
      exact h.trans (hLmax _ (.inr ⟨j, ⟨hj, hj0⟩, rfl⟩))
    · intro h
      rcases hLm with rfl | ⟨j, ⟨hj, hj0⟩, rfl⟩
      · exact absurd h hP.not_ge
      · exact ⟨j, hj, hj0, h⟩
  let A : Set ℝ := Set.Ici 0 ∩ ⋂ c ∈ S, ⋂ (_ : 0 < c), ⋃ j ∈ S.filter (· < c), Set.Ici (f j * c)
  have hA (P : ℝ) : P ∈ A ↔ 0 ≤ P ∧ ∀ c ∈ S, 0 < c → ∃ j ∈ S, j < c ∧ f j * c ≤ P := by
    simp [A, and_assoc]
  by_cases hU : (∃ j ∈ S, f j ≤ 0) ∧ A.Nonempty
  · have hcl : IsClosed A := isClosed_Ici.inter (isClosed_biInter fun c _ => isClosed_iInter fun _ =>
      (S.filter (· < c)).finite_toSet.isClosed_biUnion fun _ _ => isClosed_Ici)
    have hbdd : BddBelow A := ⟨0, fun _ h => h.1⟩
    have hmin := (hA _).1 (hcl.csInf_mem hU.2 hbdd)
    have hexc (P : ℝ) (hP : 0 < P) : (∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → ¬ Admits f' P) ↔ sInf A ≤ P := by
      rw [exclusion_certified_iff_next hC hL hf hP, and_iff_right hU.1]
      refine ⟨fun h => csInf_le hbdd ((hA P).2 ⟨hP.le, h⟩), fun h c hc hc0 => ?_⟩
      exact (hmin.2 c hc hc0).imp fun j hj => ⟨hj.1, hj.2.1, hj.2.2.trans h⟩
    refine ⟨L, (sInf A : ℝ), ⟨hLm, hLmax⟩, WithTop.coe_le_coe.2 ?_, fun P hP =>
      ⟨hadm P hP, (hexc P hP).trans WithTop.coe_le_coe.symm⟩⟩
    by_contra! hlt
    have hpos := hmin.1.trans_lt hlt
    obtain ⟨g, K, hg, hK, hgS⟩ := exists_lipschitz_through hf S
    exact (hexc L hpos).2 hlt.le g (hL g K hg hK) hgS ((hadm L hpos).2 le_rfl g (hL g K hg hK) hgS)
  · refine ⟨L, ⊤, ⟨hLm, hLmax⟩, le_top, fun P hP => ⟨hadm P hP, ?_⟩⟩
    rw [exclusion_certified_iff_next hC hL hf hP]
    exact iff_of_false (fun h => hU ⟨h.1, P, (hA P).2 ⟨hP.le, h.2⟩⟩) (by simp)

theorem settled_iff (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (hP : 0 < P) :
    (∃ S : Finset ℝ, ∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → (Admits f' P ↔ Admits f P)) ↔
      Admits f P ∨ (∃ i, f i ≤ 0) ∧ ∀ c, 0 < c → ∃ j < c, f j * c ≤ P := by
  constructor
  · rintro ⟨S, h⟩
    refine or_iff_not_imp_left.2 fun hn => ?_
    have hex (c : ℝ) := (exclusion_certified_iff_next (S := insert c S) hC hL hf hP).1 fun f' hf' he ha =>
      hn ((h f' hf' fun j hj => he j (Finset.mem_insert_of_mem hj)).1 ha)
    refine ⟨(hex 0).1.imp fun _ h => h.2, fun c hc => ?_⟩
    exact ((hex c).2 c (Finset.mem_insert_self _ _) hc).imp fun _ h => h.2
  · intro h
    by_cases ha : Admits f P
    · obtain ⟨i, hi, he⟩ := admits_iff.1 ha
      exact ⟨{i}, fun f' hf' h =>
        iff_of_true ((admission_certified_iff hC hL hf hP).2 ⟨i, by simp, hi, he.ge⟩ f' hf' h) ha⟩
    obtain ⟨⟨z, hz⟩, hc⟩ := h.resolve_left ha
    have hlt (i : ℝ) (hi : 0 < i) : f i * i < P := by
      by_contra! h
      exact ha (admits_of_le hf hP hi h)
    obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, ∀ i ∈ Set.Icc 0 z, 0 < i → ∃ j ∈ S, j ≤ i ∧ f j * i < P := by
      refine isCompact_Icc.induction_on (p := fun T => ∃ S : Finset ℝ, ∀ i ∈ T, 0 < i → ∃ j ∈ S, j ≤ i ∧ f j * i < P)
        ⟨∅, by simp⟩ (fun s t hst ⟨S, h⟩ => ⟨S, fun i hi => h i (hst hi)⟩) ?_ ?_
      · rintro s t ⟨S, h⟩ ⟨S', h'⟩
        refine ⟨S ∪ S', fun i hi h0 => ?_⟩
        rcases hi with hi | hi
        · exact (h i hi h0).imp fun j hj => ⟨Finset.mem_union_left _ hj.1, hj.2⟩
        · exact (h' i hi h0).imp fun j hj => ⟨Finset.mem_union_right _ hj.1, hj.2⟩
      · intro x hx
        rcases hx.1.eq_or_lt with rfl | hx0
        · exact ⟨{i | f 0 * i < P}, mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hP)),
            {0}, fun i hi h0 => ⟨0, by simp, h0.le, hi⟩⟩
        · obtain ⟨j, hj, hjP⟩ := hc x hx0
          refine ⟨{i | j < i} ∩ {i | f x * i < P}, mem_nhdsWithin_of_mem_nhds
            (((isOpen_lt continuous_const continuous_id).inter (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
              ⟨hj, hlt x hx0⟩), {j, x}, fun i ⟨h1, h2⟩ h0 => ?_⟩
          rcases lt_or_ge i x with hix | hix
          · refine ⟨j, by simp, le_of_lt h1, ?_⟩
            rcases le_or_gt (f j) 0 with hj0 | hj0
            · exact (mul_nonpos_of_nonpos_of_nonneg hj0 h0.le).trans_lt hP
            · exact (mul_lt_mul_of_pos_left hix hj0).trans_le hjP
          · exact ⟨x, by simp, hix, h2⟩
    refine ⟨insert z S, fun f' hf' h =>
      iff_of_false ((exclusion_certified_iff hC hL hf hP).2 (fun i hi => ?_) f' hf' h) ha⟩
    rcases le_or_gt z i with hzi | hzi
    · exact ⟨z, by simp, hzi, (mul_nonpos_of_nonpos_of_nonneg hz hi.le).trans_lt hP⟩
    · exact (hS i ⟨hi.le, hzi.le⟩ hi).imp fun j hj => ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩

theorem continuous_settled_iff (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (hfc : ContinuousOn f (Set.Ioi 0)) (hP : 0 < P) :
    (∃ S : Finset ℝ, ∀ f' ∈ C, (∀ j ∈ S, f' j = f j) → (Admits f' P ↔ Admits f P)) ↔
      Admits f P ∨ ∃ i, f i ≤ 0 := by
  rw [settled_iff hC hL hf hP]
  refine ⟨Or.imp_right And.left, fun h => or_iff_not_imp_left.2 fun hn => ⟨h.resolve_left hn, fun c hc => ?_⟩⟩
  have hlt : f c * c < P := by
    by_contra! h
    exact hn (admits_of_le hf hP hc h)
  have hev : ∀ᶠ x in nhds c, f x * c < P :=
    ((hfc.continuousAt (Ioi_mem_nhds hc)).mul continuousAt_const).eventually (gt_mem_nhds hlt)
  obtain ⟨j, hj, hjc⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ x in nhdsWithin c (Set.Iio c), f x * c < P ∧ x ∈ Set.Iio c).exists
  exact ⟨j, hjc, hj.le⟩

theorem excluded_of_margin {p : ℝ} (hf : Antitone f) (hP : 0 < P) (hp : p < P) (h : ∀ i, 0 < i → f i * i ≤ p)
    (hz : ∃ i, f i ≤ 0) :
    ∃ S : Finset ℝ, ∀ f', Antitone f' → (∀ j ∈ S, f' j = f j) → ¬ Admits f' P := by
  have hn : ¬ Admits f P := fun ha => by
    obtain ⟨i, hi, he⟩ := admits_iff.1 ha
    linarith [h i hi]
  obtain ⟨S, hS⟩ := (settled_iff (C := {g | Antitone g}) (fun _ h => h) (fun _ _ h _ => h) hf hP).2
    (.inr ⟨hz, fun c hc => by
      have hq0 : 0 < max p (P / 2) := lt_max_of_lt_right (by linarith)
      have hqP : max p (P / 2) < P := max_lt hp (by linarith)
      have h1 := (h (max p (P / 2) * (c / P)) (by positivity)).trans (le_max_left p (P / 2))
      generalize max p (P / 2) = q at *
      refine ⟨q * (c / P), ?_, ?_⟩
      · rw [mul_div_assoc', div_lt_iff₀ hP]
        nlinarith
      · have h2 : f (q * (c / P)) * (c / P) ≤ 1 := le_of_mul_le_mul_left (by linarith) hq0
        rwa [mul_div_assoc', div_le_one hP] at h2⟩)
  exact ⟨S, fun f' hf' he ha => hn ((hS f' hf' he).1 ha)⟩

theorem excluded_without_margin :
    let f : ℝ → ℝ := fun x => if x < 1 then 1 else 0
    Antitone f ∧ (∀ f', Antitone f' → (∀ j ∈ ({0, 1} : Finset ℝ), f' j = f j) → ¬ Admits f' 1) ∧
      ∀ p < 1, ∃ i, 0 < i ∧ p < f i * i := by
  intro f
  have hf : Antitone f := fun x y hxy => by
    simp only [f]
    split_ifs <;> linarith
  refine ⟨hf, (exclusion_certified_iff (C := {g | Antitone g}) (fun _ h => h) (fun _ _ h _ => h) hf one_pos).2
    fun i hi => ?_, fun p hp => ?_⟩
  · rcases lt_or_ge i 1 with h | h
    · exact ⟨0, by simp, hi.le, by simpa [f] using h⟩
    · exact ⟨1, by simp, h, by simp [f]⟩
  · have h1 : max (1 / 2) ((1 + p) / 2) < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨max (1 / 2) ((1 + p) / 2), lt_max_of_lt_left (by norm_num), ?_⟩
    simp only [f, ite_eq_left h1, one_mul]
    exact lt_max_of_lt_right (by linarith)

theorem refused_not_settled :
    let f : ℝ → ℝ := fun x => if x < 1 then 2 - x else 0
    Antitone f ∧ f 1 = 0 ∧ ¬ Admits f 1 ∧
      ¬ ∃ S : Finset ℝ, ∀ f', Antitone f' → (∀ j ∈ S, f' j = f j) → (Admits f' 1 ↔ Admits f 1) := by
  intro f
  have hf : Antitone f := fun x y hxy => by
    simp only [f]
    split_ifs <;> linarith
  have hn : ¬ Admits f 1 := fun ha => by
    obtain ⟨i, -, he⟩ := admits_iff.1 ha
    simp only [f] at he
    split_ifs at he with h
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]
    · simp at he
  refine ⟨hf, by simp [f], hn, fun h => ?_⟩
  obtain ⟨-, h⟩ := ((settled_iff (C := {g | Antitone g}) (fun _ h => h) (fun _ _ h _ => h) hf one_pos).1
    h).resolve_left hn
  obtain ⟨j, hj, h⟩ := h 1 one_pos
  simp only [f, ite_eq_left hj] at h
  linarith

private theorem exists_open_reading (hf : Antitone f) (hP : 0 < P) (hlow : ∀ j ∈ S, 0 < j → f j * j < P)
    (hi : 0 < i) (hn : ∀ j ∈ S, j ≤ i → P ≤ f j * i) (d : ℝ) :
    ∃ f', Antitone f' ∧ (∀ j ∈ S, f' j = f j) ∧ (∀ j ∈ insert d S, 0 < j → f' j * j < P) ∧
      ∃ i', 0 < i' ∧ ∀ j ∈ insert d S, j ≤ i' → P ≤ f' j * i' := by
  obtain ⟨g, -, hg, -, hgS, hgP⟩ := exists_refusing_through hf hP hlow
  -- a flow `m > i` with no reading in `(i, m]`, the new one included
  obtain ⟨m, him, hm⟩ : ∃ m, i < m ∧ ∀ j ∈ insert d S, j ≤ i ∨ m < j := by
    rcases ((insert d S).filter (i < ·)).eq_empty_or_nonempty with h | h
    · refine ⟨i + 1, by linarith, fun j hj => .inl (not_lt.1 fun hij => ?_)⟩
      exact absurd (Finset.mem_filter.2 ⟨hj, hij⟩) (by rw [h]; exact Finset.notMem_empty _)
    · have h1 := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
      refine ⟨(i + Finset.min' _ h) / 2, by linarith, fun j hj => or_iff_not_imp_left.2 fun hij => ?_⟩
      linarith [Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hj, not_le.1 hij⟩)]
  have hm0 := hi.trans him
  refine ⟨_, antitone_raise hg m (P / m), fun j hj => ?_, fun j hj hj0 => ?_, m, hm0, fun j _ hjm => ?_⟩
  · split_ifs with hjm
    · rw [hgS j hj]
      have h1 := hn j hj ((hm j (Finset.mem_insert_of_mem hj)).resolve_right hjm.not_gt)
      have h2 : 0 < f j := pos_of_mul_pos_left (hP.trans_le h1) hi.le
      exact max_eq_left ((div_le_iff₀ hm0).2 (h1.trans (mul_le_mul_of_nonneg_left him.le h2.le)))
    · exact hgS j hj
  · split_ifs with hjm
    · have hj' : j < m := ((hm j hj).resolve_right hjm.not_gt).trans_lt him
      rw [max_mul_of_nonneg _ _ hj0.le]
      refine max_lt (hgP j hj0) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ hm0]
      exact mul_lt_mul_of_pos_left hj' hP
    · exact hgP j hj0
  · rw [ite_eq_left hjm]
    exact (div_le_iff₀ hm0).1 (le_max_right _ _)

private theorem not_answers_of_open (hC : ∀ g ∈ C, Antitone g)
    (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C) (hP : 0 < P) (T : Tree ℝ ℝ Prop) :
    ∀ (f : ℝ → ℝ) (S : Finset ℝ), Antitone f → (∀ j ∈ S, 0 < j → f j * j < P) →
      (∃ i, 0 < i ∧ ∀ j ∈ S, j ≤ i → P ≤ f j * i) →
        ¬ T.Answers (fun f i => f i) {f' | f' ∈ C ∧ ∀ j ∈ S, f' j = f j} (Admits · P) := by
  induction T with
  | done a =>
    rintro f S hf hlow ⟨i, hi, hn⟩ hT
    by_cases ha : a
    · obtain ⟨j, hj, hj0, h⟩ := (admission_certified_iff hC hL hf hP).1 fun f' hf' he =>
        cast (hT f' ⟨hf', he⟩) ha
      exact (hlow j hj hj0).not_ge h
    · obtain ⟨j, hj, hji, h⟩ := (exclusion_certified_iff hC hL hf hP).1 (fun f' hf' he h =>
        ha (cast (hT f' ⟨hf', he⟩).symm h)) i hi
      exact h.not_ge (hn j hj hji)
  | ask d k ih =>
    rintro f S hf hlow ⟨i, hi, hn⟩ hT
    obtain ⟨g, hg, hgS, h1, h2⟩ := exists_open_reading hf hP hlow hi hn d
    refine ih (g d) g (insert d S) hg h1 h2 fun f' hf' => ?_
    have := hT f' ⟨hf'.1, fun j hj => (hf'.2 j (Finset.mem_insert_of_mem hj)).trans (hgS j hj)⟩
    rw [← this, ← hf'.2 d (Finset.mem_insert_self _ _)]
    rfl

theorem inquiry_decides_iff (hC : ∀ g ∈ C, Antitone g) (hL : ∀ g K, Antitone g → LipschitzWith K g → g ∈ C)
    (hf : Antitone f) (hP : 0 < P) :
    (∃ T : Tree ℝ ℝ Prop, T.Answers (fun f i => f i) {f' | f' ∈ C ∧ ∀ j ∈ S, f' j = f j} (Admits · P)) ↔
      (∃ j ∈ S, 0 < j ∧ P ≤ f j * j) ∨ ∀ i, 0 < i → ∃ j ∈ S, j ≤ i ∧ f j * i < P := by
  constructor
  · rintro ⟨T, hT⟩
    by_contra! hn
    exact not_answers_of_open hC hL hP T f S hf hn.1 hn.2 hT
  · rintro (h | h)
    · exact ⟨.done True, fun f' hf' =>
        (eq_true ((admission_certified_iff hC hL hf hP).2 h f' hf'.1 hf'.2)).symm⟩
    · exact ⟨.done False, fun f' hf' =>
        (eq_false ((exclusion_certified_iff hC hL hf hP).2 h f' hf'.1 hf'.2)).symm⟩

theorem settled_without_plan {V c : ℝ} (hV : 0 ≤ V) (hc : 0 < c) (hP : 0 < P) :
    let F : Set (ℝ → ℝ) := {f | (Antitone f ∧ Continuous f) ∧ f 0 = V ∧ f c = 0}
    (∀ f ∈ F, ∃ S : Finset ℝ, ∀ f' ∈ F, (∀ j ∈ S, f' j = f j) → (Admits f' P ↔ Admits f P)) ∧
      ((∃ T : Tree ℝ ℝ Prop, T.Answers (fun f i => f i) F (Admits · P)) ↔ V * c ≤ P) := by
  intro F
  constructor
  · rintro f ⟨⟨hf, hfc⟩, -, hz⟩
    obtain ⟨S, hS⟩ := (continuous_settled_iff (C := {g | Antitone g}) (fun _ h => h) (fun _ _ h _ => h) hf
      hfc.continuousOn hP).2 (.inr ⟨c, hz.le⟩)
    exact ⟨S, fun f' hf' => hS f' hf'.1.1⟩
  · let s : ℝ → ℝ := fun x => if x < c then V else 0
    have hs : Antitone s := fun x y hxy => by
      simp only [s]
      split_ifs <;> linarith
    have h0 : s 0 = V := ite_eq_left hc
    have h1 : s c = 0 := ite_eq_right (lt_irrefl c)
    have hF : F = {f' | f' ∈ {g : ℝ → ℝ | Antitone g ∧ Continuous g} ∧ ∀ j ∈ ({0, c} : Finset ℝ), f' j = s j} := by
      ext f'
      simp [F, h0, h1]
    rw [hF, inquiry_decides_iff (C := {g | Antitone g ∧ Continuous g}) (fun _ h => h.1)
      (fun _ _ h hK => ⟨h, hK.continuous⟩) hs hP, bounded_iff_next hP]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, forall_eq_or_imp, exists_eq_left, forall_eq,
      h0, h1, lt_irrefl, hc, zero_mul, false_and, false_or, true_and, hP.not_ge, and_false, le_refl, or_true,
      false_imp_iff, true_imp_iff, or_false]

/-! ## Affine supplies -/

section Affine

variable {E R g v a b : ℝ}

theorem affine_admits_of_power (hR : 0 < R) (hP : 0 < P) (hE : 0 < E)
    (h : P ≤ g * (E / (1 + R * g)) ^ 2) : Admits (fun i => E - R * i) P := by
  have hg' : 0 < g := pos_of_mul_pos_left (hP.trans_le h) (sq_nonneg _)
  have hk : 0 < 1 + R * g := by positivity
  have hv : 0 < E / (1 + R * g) := div_pos hE hk
  refine admits_of_le (i := g * (E / (1 + R * g))) (fun x y hxy => ?_) hP (mul_pos hg' hv) ?_
  · have := mul_le_mul_of_nonneg_left hxy hR.le
    linarith
  · have : E - R * (g * (E / (1 + R * g))) = E / (1 + R * g) := by field_simp; ring
    rw [this]; linarith

private theorem exists_admits_and_refuses (hP : 0 < P) (hv : 0 < v) (hg : 0 ≤ g) (h : g * v ^ 2 < P) :
    (∃ E R, 0 < E ∧ 0 < R ∧ E / (1 + R * g) = v ∧ Admits (fun i => E - R * i) P) ∧
      ∃ E R, 0 < E ∧ 0 < R ∧ E / (1 + R * g) = v ∧ ¬ Admits (fun i => E - R * i) P := by
  have mk (R : ℝ) (hR : 0 < R) : 0 < v * (1 + R * g) ∧ v * (1 + R * g) / (1 + R * g) = v := by
    have hk : 0 < 1 + R * g := by positivity
    exact ⟨mul_pos hv hk, mul_div_cancel_right₀ _ hk.ne'⟩
  constructor
  · have hR : 0 < v ^ 2 / (4 * P) := by positivity
    refine ⟨_, _, (mk _ hR).1, hR, (mk _ hR).2, (affine_admits_iff hR hP (mk _ hR).1).2 ?_⟩
    have h1 : 4 * (v ^ 2 / (4 * P)) * P = v ^ 2 := by field_simp
    have h2 : 0 ≤ v ^ 2 / (4 * P) * g := by positivity
    rw [h1, mul_pow]
    nlinarith [sq_nonneg v, sq_nonneg (v ^ 2 / (4 * P) * g)]
  · rcases hg.eq_or_lt with rfl | hg'
    · have hR : 0 < v ^ 2 / P := by positivity
      refine ⟨_, _, (mk _ hR).1, hR, (mk _ hR).2, fun ha => ?_⟩
      have := (affine_admits_iff hR hP (mk _ hR).1).1 ha
      have h1 : 4 * (v ^ 2 / P) * P = 4 * v ^ 2 := by field_simp
      rw [h1] at this
      nlinarith [pow_pos hv 2]
    · have hR : 0 < 1 / g := by positivity
      refine ⟨_, _, (mk _ hR).1, hR, (mk _ hR).2, fun ha => ?_⟩
      have := (affine_admits_iff hR hP (mk _ hR).1).1 ha
      have h1 : v * (1 + 1 / g * g) = 2 * v := by field_simp; ring
      rw [h1, show 4 * (1 / g) * P = 4 * P / g by ring, div_le_iff₀ hg'] at this
      nlinarith

theorem affine_certified_iff (hS : ∀ g ∈ S, 0 ≤ g) (hP : 0 < P) (hE : 0 < E) (hR : 0 < R) :
    (∀ E' R', 0 < E' → 0 < R' → (∀ g ∈ S, E' / (1 + R' * g) = E / (1 + R * g)) →
        (Admits (fun i => E' - R' * i) P ↔ Admits (fun i => E - R * i) P)) ↔
      (S : Set ℝ).Nontrivial ∨ ∃ g ∈ S, P ≤ g * (E / (1 + R * g)) ^ 2 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hsub, hlow⟩ := hn
    obtain ⟨g, hg, hSg, hgP⟩ : ∃ g, 0 ≤ g ∧ (∀ g' ∈ S, g' = g) ∧ g * (E / (1 + R * g)) ^ 2 < P := by
      obtain rfl | ⟨g, hg⟩ := S.eq_empty_or_nonempty
      · exact ⟨0, le_rfl, by simp, by simpa using hP⟩
      · exact ⟨g, hS g hg, fun g' hg' => hsub hg' hg, hlow g hg⟩
    have hk : 0 < 1 + R * g := by positivity
    obtain ⟨⟨E₁, R₁, hE₁, hR₁, he₁, h₁⟩, E₂, R₂, hE₂, hR₂, he₂, h₂⟩ :=
      exists_admits_and_refuses hP (div_pos hE hk) hg hgP
    have a₁ := h E₁ R₁ hE₁ hR₁ fun g' hg' => by rw [hSg g' hg', he₁]
    have a₂ := h E₂ R₂ hE₂ hR₂ fun g' hg' => by rw [hSg g' hg', he₂]
    exact h₂ (a₂.2 (a₁.1 h₁))
  · rintro (⟨g₁, hg₁, g₂, hg₂, hne⟩ | ⟨g, hg, h⟩) E' R' hE' hR' he
    · have hk (R g : ℝ) (hR : 0 < R) (hg : g ∈ S) : 1 + R * g ≠ 0 := by
        have := hS g hg; positivity
      have key (g : ℝ) (hg : g ∈ S) : (E / (1 + R * g), g * (E / (1 + R * g)), g * (E / (1 + R * g))) ∈ Cons E' R' g := by
        rw [← he g hg]; exact opPoint_mem (hk R' g hR' hg)
      obtain ⟨rfl, rfl⟩ := BoundedDisturbance.Affine.eq_of_mem_two_loads hE.ne' hne (opPoint_mem (hk R g₁ hR hg₁))
        (key g₁ hg₁) (opPoint_mem (hk R g₂ hR hg₂)) (key g₂ hg₂)
      rfl
    · exact iff_of_true (affine_admits_of_power hR' hP hE' (by rwa [he g hg]))
        (affine_admits_of_power hR hP hE h)

theorem affine_next_test_iff (hS : ∀ g ∈ S, 0 ≤ g) (hg : 0 ≤ g) (hP : 0 < P) (hE : 0 < E) (hR : 0 < R) :
    (∀ E₁ R₁, 0 < E₁ → 0 < R₁ → (∀ g' ∈ S, E₁ / (1 + R₁ * g') = E / (1 + R * g')) →
        ∀ E₂ R₂, 0 < E₂ → 0 < R₂ → (∀ g' ∈ insert g S, E₂ / (1 + R₂ * g') = E₁ / (1 + R₁ * g')) →
          (Admits (fun i => E₂ - R₂ * i) P ↔ Admits (fun i => E₁ - R₁ * i) P)) ↔
      ((insert g S : Finset ℝ) : Set ℝ).Nontrivial ∨ ∃ g' ∈ S, P ≤ g' * (E / (1 + R * g')) ^ 2 := by
  have hS' : ∀ g' ∈ insert g S, 0 ≤ g' := fun g' h => (Finset.mem_insert.1 h).elim (fun h => h ▸ hg) (hS g')
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hsub, hlow⟩ := hn
    -- a supply through the readings that delivers less than `P` to the further load too
    obtain ⟨E₁, R₁, hE₁, hR₁, he, hl⟩ : ∃ E₁ R₁, 0 < E₁ ∧ 0 < R₁ ∧
        (∀ g' ∈ S, E₁ / (1 + R₁ * g') = E / (1 + R * g')) ∧ g * (E₁ / (1 + R₁ * g)) ^ 2 < P := by
      obtain rfl | ⟨g₀, hg₀⟩ := S.eq_empty_or_nonempty
      · have h0 : 0 < min 1 P := lt_min one_pos hP
        refine ⟨min 1 P, 1, h0, one_pos, by simp, ?_⟩
        have h2 : min 1 P ^ 2 ≤ P := by nlinarith [min_le_left 1 P, min_le_right 1 P]
        rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h2 hg, mul_nonneg hP.le hg, mul_nonneg hP.le (sq_nonneg g)]
      · obtain rfl : g₀ = g := hsub (by simp [hg₀]) (by simp)
        exact ⟨E, R, hE, hR, fun _ _ => rfl, hlow g₀ hg₀⟩
    rcases (affine_certified_iff hS' hP hE₁ hR₁).1 (h E₁ R₁ hE₁ hR₁ he) with hd | ⟨g', hg', hd⟩
    · exact Set.not_nontrivial_iff.2 hsub hd
    · obtain rfl : g' = g := hsub hg' (by simp)
      exact hd.not_gt hl
  · intro h E₁ R₁ hE₁ hR₁ he
    refine (affine_certified_iff hS' hP hE₁ hR₁).2 (h.imp_right ?_)
    rintro ⟨g', hg', h⟩
    exact ⟨g', Finset.mem_insert_of_mem hg', by rwa [he g' hg']⟩

theorem power_does_not_suffice :
    let V (E R g : ℝ) := E / (1 + R * g)
    1 * V 4 3 1 ^ 2 = 1 / 4 * V 4 4 (1 / 4) ^ 2 ∧ V 4 3 0 = V 4 4 0 ∧
      Admits (fun i => 4 - 3 * i) (5 / 4) ∧ ¬ Admits (fun i => 4 - 4 * i) (5 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, fun h => ?_⟩
  · exact (affine_admits_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact absurd ((affine_admits_iff (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)

theorem resistance_range_admits_iff (hv : 0 < v) (hi : 0 ≤ i) (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b) :
    let A := ∀ R ∈ Set.Icc a b, Admits (fun x => v + R * i - R * x) P
    (v ≤ a * i → (A ↔ Admits (fun x => v + a * i - a * x) P)) ∧
      (b * i ≤ v → (A ↔ Admits (fun x => v + b * i - b * x) P)) ∧
        (a * i < v → v < b * i → (A ↔ P ≤ v * i)) := by
  intro A
  have key (R : ℝ) (hR : 0 < R) : Admits (fun x => v + R * i - R * x) P ↔ 4 * R * P ≤ (v + R * i) ^ 2 :=
    affine_admits_iff hR hP (by positivity)
  refine ⟨fun h => ⟨fun hA => hA a ⟨le_rfl, hab⟩, fun h1 R ⟨haR, _⟩ => ?_⟩,
    fun h => ⟨fun hA => hA b ⟨hab, le_rfl⟩, fun h2 R ⟨haR, hRb⟩ => ?_⟩,
    fun hav hvb => ⟨fun h => ?_, fun h R ⟨haR, _⟩ => ?_⟩⟩
  · have hR := ha.trans_le haR
    rw [key a ha] at h1
    rw [key R hR]
    have h3 : v * v ≤ a * i * (R * i) :=
      mul_le_mul h (h.trans (mul_le_mul_of_nonneg_right haR hi)) hv.le (by positivity)
    refine le_of_mul_le_mul_left (a := a) ?_ ha
    nlinarith [mul_nonneg hR.le (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 haR) (sub_nonneg.2 h3)]
  · have hR := ha.trans_le haR
    have hb := ha.trans_le hab
    rw [key b hb] at h2
    rw [key R hR]
    have h3 : b * i * (R * i) ≤ v * v :=
      mul_le_mul h ((mul_le_mul_of_nonneg_right hRb hi).trans h) (by positivity) hv.le
    refine le_of_mul_le_mul_left (a := b) ?_ hb
    nlinarith [mul_nonneg hR.le (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hRb) (sub_nonneg.2 h3)]
  · have hi0 : 0 < i := pos_of_mul_pos_right (hv.trans hvb) (ha.trans_le hab).le
    -- the supply that has the resistance of the load delivers its greatest power at the reading
    obtain ⟨R, hR⟩ : ∃ R, R * i = v := ⟨v / i, div_mul_cancel₀ _ hi0.ne'⟩
    have h1 : a < R := lt_of_mul_lt_mul_right (hav.trans_eq hR.symm) hi
    have h2 : R < b := lt_of_mul_lt_mul_right (hR.trans_lt hvb) hi
    have hR0 := ha.trans h1
    have h3 := (key R hR0).1 (h R ⟨h1.le, h2.le⟩)
    refine le_of_mul_le_mul_left (a := 4 * R) ?_ (by positivity)
    rw [hR] at h3
    linear_combination h3 - 4 * v * hR
  · have hR := ha.trans_le haR
    rw [key R hR]
    nlinarith [sq_nonneg (v - R * i), mul_le_mul_of_nonneg_left h hR.le]

theorem extremes_not_enough :
    Admits (fun x => 1 + 1 / 10 * 1 - 1 / 10 * x) 2 ∧ Admits (fun x => 1 + 10 * 1 - 10 * x) 2 ∧
      ¬ Admits (fun x => 1 + 1 * 1 - 1 * x) 2 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · exact (affine_admits_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (affine_admits_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact absurd ((affine_admits_iff (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)

theorem resistance_range_excludes_iff (hv : 0 < v) (hi : 0 ≤ i) (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b) :
    (∀ R ∈ Set.Icc a b, ¬ Admits (fun x => v + R * i - R * x) P) ↔
      ¬ Admits (fun x => v + a * i - a * x) P ∧ ¬ Admits (fun x => v + b * i - b * x) P := by
  have key (R : ℝ) (hR : 0 < R) : ¬ Admits (fun x => v + R * i - R * x) P ↔ (v + R * i) ^ 2 < 4 * R * P := by
    rw [affine_admits_iff hR hP (by positivity), not_le]
  refine ⟨fun h => ⟨h a ⟨le_rfl, hab⟩, h b ⟨hab, le_rfl⟩⟩, fun ⟨h1, h2⟩ R ⟨hR1, hR2⟩ => ?_⟩
  rw [key _ (ha.trans_le hab)] at h2
  rw [key _ ha] at h1
  rw [key _ (ha.trans_le hR1)]
  by_contra! hc
  rcases hR1.eq_or_lt with rfl | hR1
  · linarith
  have e : (b - R) * ((v + a * i) ^ 2 - 4 * a * P) + (R - a) * ((v + b * i) ^ 2 - 4 * b * P) =
      (b - a) * ((v + R * i) ^ 2 - 4 * R * P) + i ^ 2 * ((b - a) * ((b - R) * (R - a))) := by ring
  have p1 : (b - R) * ((v + a * i) ^ 2 - 4 * a * P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have p2 : (R - a) * ((v + b * i) ^ 2 - 4 * b * P) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have p3 : 0 ≤ (b - a) * ((v + R * i) ^ 2 - 4 * R * P) := mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ i ^ 2 * ((b - a) * ((b - R) * (R - a))) :=
    mul_nonneg (sq_nonneg i) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  linarith

end Affine

end Cascade.Inquiry.DisturbingTests.PowerDemands
