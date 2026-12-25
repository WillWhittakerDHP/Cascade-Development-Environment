import Mathlib
import CascadeMemory.Assembly.Ports.SeriesParallel

open Cascade.Assembly.Ports.SeriesParallel (passive)

/-!
# Pressure reports on a series path and their allocation projection

A latent point of a path of three segments (line, filter, valve) is an inlet pressure and three drops.  Reports read
node pressures, and `alloc` keeps the drops.

* The two end readings leave a simplex of allocations (`alloc_occasionEnds`).
* A linear question is constant on a simplex of positive total iff its coefficients are equal (`linear_constant_iff`).
* Acceptance acts on latent families by intersection (`applySteps_eq_inter`), but is no function of the allocation
  projection (`no_alloc_level_accept`), and withdrawal of a labelled report is no function of the latent family
  (`no_family_level_withdraw`).
* A negated report need not leave a product of block simplices (`alloc_negOccasion_not_blockSet`).
* The passive laws `i = v` and `i = 2 v` differ against the active partner `i = -v` (`L1_Sneg_always`, `L2_Sneg_iff`),
  although no passive partner that admits `(0, 0)` tells them apart (`passive_partners_agree_iff`).
* Two pairs of sets of contributions can have the same sums (`minkowski_sums_equal`) and different first contributions
  at a given total (`firsts_differ`).
-/

namespace Cascade.Assembly.Ports

/-! ## Setting: a three-segment series path (line, filter, valve) -/

/-- A latent operating point `(p0, d)`: inlet pressure and the three drops. -/
abbrev Latent := ℝ × (Fin 3 → ℝ)

/-- Node pressures: `p0`, `p0 - d0`, `p0 - d0 - d1`, `p0 - d0 - d1 - d2`. -/
def pressure (x : Latent) : Fin 4 → ℝ :=
  ![x.1, x.1 - x.2 0, x.1 - x.2 0 - x.2 1, x.1 - x.2 0 - x.2 1 - x.2 2]

/-- A raw report: node `k` reads value `r`. -/
structure Report where
  node : Fin 4
  value : ℝ

/-- Accept a report: restrict to points where the node reads the value. -/
def accept (F : Set Latent) (r : Ports.Report) : Set Latent :=
  {x | x ∈ F ∧ pressure x r.node = r.value}

/-- Accept the negation of a report. -/
def acceptNot (F : Set Latent) (r : Ports.Report) : Set Latent :=
  {x | x ∈ F ∧ pressure x r.node ≠ r.value}

/-- All latent points with nonnegative drops. -/
def base : Set Latent := {x | ∀ i, 0 ≤ x.2 i}

/-- The allocation projection. -/
def alloc (F : Set Latent) : Set (Fin 3 → ℝ) := Prod.snd '' F

/-- Nonnegative allocations of total `T` over a finite index. -/
def blockSimplex (ι : Type*) [Fintype ι] (T : ℝ) : Set (ι → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = T}

@[simp] lemma pressure_zero (x : Latent) : pressure x 0 = x.1 := rfl
@[simp] lemma pressure_one (x : Latent) : pressure x 1 = x.1 - x.2 0 := rfl
@[simp] lemma pressure_two (x : Latent) : pressure x 2 = x.1 - x.2 0 - x.2 1 := rfl
@[simp] lemma pressure_three (x : Latent) :
    pressure x 3 = x.1 - x.2 0 - x.2 1 - x.2 2 := rfl

lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption

lemma fin3_ext {d e : Fin 3 → ℝ} (h0 : d 0 = e 0) (h1 : d 1 = e 1) (h2 : d 2 = e 2) :
    d = e := by
  funext i; fin_cases i <;> assumption

/-! ## The two end readings -/

/-- The end readings node0 = 60 and node3 = 8 accepted from `base`. -/
def occasionEnds : Set Latent :=
  accept (accept base ⟨0, 60⟩) ⟨3, 8⟩

theorem alloc_occasionEnds : alloc occasionEnds = blockSimplex (Fin 3) 52 := by
  ext d
  constructor
  · rintro ⟨⟨p, d'⟩, hx, rfl⟩
    simp only [occasionEnds, accept, base, Set.mem_setOf_eq, pressure_zero,
      pressure_three] at hx
    obtain ⟨⟨hn, hp⟩, h3⟩ := hx
    refine ⟨hn, ?_⟩
    rw [Fin.sum_univ_three]; linarith
  · rintro ⟨hn, hs⟩
    refine ⟨(60, d), ?_, rfl⟩
    rw [Fin.sum_univ_three] at hs
    simp only [occasionEnds, accept, base, Set.mem_setOf_eq, pressure_zero,
      pressure_three]
    exact ⟨⟨hn, trivial⟩, by linarith⟩

/-! ## Questions that descend -/

theorem linear_constant_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ) (hT : 0 < T) (c : ι → ℝ) :
    (∀ d ∈ blockSimplex ι T, ∀ e ∈ blockSimplex ι T,
        ∑ i, c i * d i = ∑ i, c i * e i) ↔ ∀ i j, c i = c j := by
  constructor
  · intro h i j
    have mem : ∀ k, (Pi.single k T : ι → ℝ) ∈ blockSimplex ι T := by
      intro k
      refine ⟨fun m => ?_, by simp⟩
      by_cases hm : m = k
      · subst hm; simp [hT.le]
      · simp [hm]
    have := h _ (mem i) _ (mem j)
    simp [Pi.single_apply] at this
    rcases this with h' | h'
    · exact h'
    · exact absurd h' hT.ne'
  · intro h d hd e he
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
    · simp
    · have hc : ∀ i, c i = c i0 := fun i => h i i0
      simp only [hc, ← Finset.mul_sum, hd.2, he.2]

/-! ## Acceptance: computed on latent families, not on their projections -/

/-- The nonnegative orthant of allocations. -/
def orthant : Set (Fin 3 → ℝ) := {d | ∀ i, 0 ≤ d i}

lemma alloc_base : alloc base = orthant := by
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hd; exact ⟨(0, d), hd, rfl⟩

lemma alloc_accept_node0 : alloc (accept base ⟨0, 60⟩) = orthant := by
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.1
  · intro hd; exact ⟨(60, d), ⟨hd, rfl⟩, rfl⟩

lemma alloc_base_accept_node3 : alloc (accept base ⟨3, 8⟩) = orthant := by
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.1
  · intro hd
    refine ⟨(8 + d 0 + d 1 + d 2, d), ⟨hd, ?_⟩, rfl⟩
    simp; ring

theorem node0_inert_now : alloc (accept base ⟨0, 60⟩) = alloc base := by
  rw [alloc_accept_node0, alloc_base]

theorem node0_not_inert_later :
    alloc (accept (accept base ⟨0, 60⟩) ⟨3, 8⟩) ≠ alloc (accept base ⟨3, 8⟩) := by
  intro h
  have h1 : alloc (accept (accept base ⟨0, 60⟩) ⟨3, 8⟩) = blockSimplex (Fin 3) 52 :=
    alloc_occasionEnds
  rw [h1, alloc_base_accept_node3] at h
  have hm : (![100, 0, 0] : Fin 3 → ℝ) ∈ orthant := by
    intro i; fin_cases i <;> simp
  rw [← h] at hm
  have := hm.2
  rw [Fin.sum_univ_three] at this
  norm_num at this

theorem no_alloc_level_accept :
    ¬ ∃ Φ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ),
        ∀ F : Set Latent, alloc (accept F ⟨3, 8⟩) = Φ (alloc F) := by
  rintro ⟨Φ, hΦ⟩
  apply node0_not_inert_later
  rw [hΦ, hΦ, node0_inert_now]

/-- A step: accept a report (`inl`) or its negation (`inr`). -/
def step (F : Set Latent) : Ports.Report ⊕ Ports.Report → Set Latent
  | .inl r => accept F r
  | .inr r => acceptNot F r

/-- Apply a finite sequence of steps. -/
def applySteps (F : Set Latent) : List (Ports.Report ⊕ Ports.Report) → Set Latent
  | [] => F
  | s :: ss => applySteps (step F s) ss

theorem applySteps_eq_inter (F : Set Latent) (ss : List (Ports.Report ⊕ Ports.Report)) :
    applySteps F ss = F ∩ applySteps Set.univ ss := by
  induction ss generalizing F with
  | nil => simp [applySteps]
  | cons s ss ih =>
    simp only [applySteps]
    rw [ih, ih (step Set.univ s)]
    cases s with
    | inl r =>
      ext x; simp [step, accept, and_assoc]
    | inr r =>
      ext x; simp [step, acceptNot, and_assoc]

/-! ## Negation and block totals -/

/-- The family after node0 = 60, node3 = 8 and not(node2 = 20). -/
def negOccasion : Set Latent :=
  acceptNot (accept (accept base ⟨0, 60⟩) ⟨3, 8⟩) ⟨2, 20⟩

theorem alloc_negOccasion :
    alloc negOccasion = {d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 52 ∧ d 2 ≠ 12} := by
  ext d
  constructor
  · rintro ⟨⟨p, d'⟩, hx, rfl⟩
    simp only [negOccasion, acceptNot, accept, base, Set.mem_setOf_eq, pressure_zero,
      pressure_two, pressure_three] at hx
    obtain ⟨⟨⟨hn, hp⟩, h3⟩, h2⟩ := hx
    refine ⟨hn, by rw [Fin.sum_univ_three]; linarith, fun h => h2 (by linarith)⟩
  · rintro ⟨hn, hs, h2⟩
    rw [Fin.sum_univ_three] at hs
    refine ⟨(60, d), ?_, rfl⟩
    simp only [negOccasion, acceptNot, accept, base, Set.mem_setOf_eq, pressure_zero,
      pressure_two, pressure_three]
    exact ⟨⟨⟨hn, trivial⟩, by linarith⟩, fun h => h2 (by linarith)⟩

/-- Nonnegative allocations whose block sums equal the given totals, for an
arbitrary block assignment `b : Fin 3 → β` (contiguous or not). -/
def blockSet {β : Type} [DecidableEq β] (b : Fin 3 → β) (T : β → ℝ) :
    Set (Fin 3 → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∀ k, ∑ i, (if b i = k then d i else 0) = T k}

lemma blockSet_midpoint {β : Type} [DecidableEq β] (b : Fin 3 → β) (T : β → ℝ)
    {d e : Fin 3 → ℝ} (hd : d ∈ blockSet b T) (he : e ∈ blockSet b T) :
    (fun i => (d i + e i) / 2) ∈ blockSet b T := by
  refine ⟨fun i => by have := hd.1 i; have := he.1 i; positivity, fun k => ?_⟩
  have h1 := hd.2 k
  have h2 := he.2 k
  rw [Fin.sum_univ_three] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> linarith

theorem alloc_negOccasion_not_blockSet {β : Type} [DecidableEq β]
    (b : Fin 3 → β) (T : β → ℝ) : alloc negOccasion ≠ blockSet b T := by
  intro h
  have hA : (![52, 0, 0] : Fin 3 → ℝ) ∈ alloc negOccasion := by
    rw [alloc_negOccasion]
    refine ⟨?_, ?_, ?_⟩
    · rw [forall_fin3]; norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · norm_num
  have hB : (![28, 0, 24] : Fin 3 → ℝ) ∈ alloc negOccasion := by
    rw [alloc_negOccasion]
    refine ⟨?_, ?_, ?_⟩
    · rw [forall_fin3]; norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · norm_num
  rw [h] at hA hB
  have hM := blockSet_midpoint b T hA hB
  rw [← h, alloc_negOccasion] at hM
  apply hM.2.2
  norm_num

/-! ## Withdrawal -/

inductive Label | a | b | c | e
  deriving DecidableEq

/-- What a labelled report speaks about: a node pressure, or the valve drop directly. -/
inductive Quantity
  | node (k : Fin 4)
  | valveDrop

def Quantity.eval : Quantity → Latent → ℝ
  | .node k, x => pressure x k
  | .valveDrop, x => x.2 2

structure LReport where
  label : Label
  q : Quantity
  value : ℝ

noncomputable instance : DecidableEq LReport := Classical.decEq _

/-- The family of a report state: points of `base` satisfying every report. -/
def Fam (S : Finset LReport) : Set Latent :=
  {x | x ∈ base ∧ ∀ r ∈ S, r.q.eval x = r.value}

/-- Withdraw every report carrying label `l`. -/
def withdraw (S : Finset LReport) (l : Label) : Finset LReport :=
  S.filter (fun r => r.label ≠ l)

def ra : LReport := ⟨.a, .node 0, 60⟩
def rb : LReport := ⟨.b, .node 2, 20⟩
def rc : LReport := ⟨.c, .node 3, 8⟩
def re : LReport := ⟨.e, .valveDrop, 12⟩

noncomputable def R : Finset LReport := {ra, rb, rc}
noncomputable def R' : Finset LReport := {ra, rb, rc, re}

lemma withdraw_R : withdraw R .b = {ra, rc} := by
  ext r
  simp only [withdraw, R, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h, hl⟩
    · exact Or.inl h
    · subst h; exact absurd rfl hl
    · exact Or.inr h
  · rintro (h | h) <;> subst h <;> simp [ra, rc]

lemma withdraw_R' : withdraw R' .b = {ra, rc, re} := by
  ext r
  simp only [withdraw, R', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h | h, hl⟩
    · exact Or.inl h
    · subst h; exact absurd rfl hl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h) <;> subst h <;> simp [ra, rc, re]

theorem Fam_R_eq : Fam R = Fam R' := by
  ext x
  simp only [Fam, R, R', Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, ra, rb, rc, re, Quantity.eval, Set.mem_setOf_eq, pressure_zero,
    pressure_two, pressure_three]
  constructor
  · rintro ⟨hb, h0, h2, h3⟩
    exact ⟨hb, h0, h2, h3, by linarith⟩
  · rintro ⟨hb, h0, h2, h3, -⟩
    exact ⟨hb, h0, h2, h3⟩

theorem alloc_Fam_withdraw_R : alloc (Fam (withdraw R .b)) = blockSimplex (Fin 3) 52 := by
  rw [withdraw_R, ← alloc_occasionEnds]
  congr 1
  ext x
  simp [Fam, occasionEnds, accept, ra, rc, Quantity.eval, and_assoc]

theorem alloc_Fam_withdraw_R' :
    alloc (Fam (withdraw R' .b)) = {d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 52 ∧ d 2 = 12} := by
  rw [withdraw_R']
  ext d
  constructor
  · rintro ⟨⟨p, d'⟩, hx, rfl⟩
    simp only [Fam, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, ra, rc, re, Quantity.eval, Set.mem_setOf_eq, pressure_zero,
      pressure_three] at hx
    obtain ⟨hn, hp, h3, hv⟩ := hx
    exact ⟨hn, by rw [Fin.sum_univ_three]; linarith, hv⟩
  · rintro ⟨hn, hs, hv⟩
    rw [Fin.sum_univ_three] at hs
    refine ⟨(60, d), ?_, rfl⟩
    simp only [Fam, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, ra, rc, re, Quantity.eval, Set.mem_setOf_eq, pressure_zero,
      pressure_three]
    exact ⟨hn, trivial, by linarith, hv⟩

theorem Fam_withdraw_ne : Fam (withdraw R .b) ≠ Fam (withdraw R' .b) := by
  intro h
  have h1 := alloc_Fam_withdraw_R
  rw [h, alloc_Fam_withdraw_R'] at h1
  have hm : (![52, 0, 0] : Fin 3 → ℝ) ∈ blockSimplex (Fin 3) 52 :=
    ⟨by rw [forall_fin3]; norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  rw [← h1] at hm
  norm_num at hm

theorem no_family_level_withdraw :
    ¬ ∃ W : Set Latent → Label → Set Latent,
        ∀ S l, Fam (withdraw S l) = W (Fam S) l := by
  rintro ⟨W, hW⟩
  apply Fam_withdraw_ne
  rw [hW, hW, Fam_R_eq]

/-! ## Parallel laws and partner classes -/

def L1 : SeriesParallel.Law := fun v i => i = v
def L2 : SeriesParallel.Law := fun v i => i = 2 * v

theorem L1_passive : passive L1 := by
  intro v i h; rw [h]; nlinarith [sq_nonneg v]

theorem L2_passive : passive L2 := by
  intro v i h; rw [h]; nlinarith [sq_nonneg v]

theorem L1_zero : L1 0 0 := rfl
theorem L2_zero : L2 0 0 := by simp [L2]

/-- The active partner `i = -v`. -/
def Sneg : SeriesParallel.Law := fun v i => i = -v

theorem Sneg_not_passive : ¬ passive Sneg := by
  intro h
  have := h 1 (-1) (by simp [Sneg])
  norm_num at this

theorem L1_Sneg_always (v : ℝ) : ∃ i, L1 v i ∧ Sneg v (-i) :=
  ⟨v, rfl, rfl⟩

theorem L2_Sneg_iff (v : ℝ) : (∃ i, L2 v i ∧ Sneg v (-i)) ↔ v = 0 := by
  constructor
  · rintro ⟨i, h1, h2⟩
    simp only [L2, Sneg] at h1 h2
    linarith
  · rintro rfl
    exact ⟨0, by simp [L2], by simp [Sneg]⟩

/-! ## Series at known flow -/

open Pointwise in
theorem minkowski_sums_equal :
    ({0, 1} : Set ℝ) + {0, 2} = {0, 1, 2, 3} ∧
      ({0, 2} : Set ℝ) + {0, 1} = {0, 1, 2, 3} := by
  constructor
  · ext t
    simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by norm_num⟩
      · exact ⟨1, Or.inr rfl, 0, Or.inl rfl, by norm_num⟩
      · exact ⟨0, Or.inl rfl, 2, Or.inr rfl, by norm_num⟩
      · exact ⟨1, Or.inr rfl, 2, Or.inr rfl, by norm_num⟩
  · ext t
    simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by norm_num⟩
      · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, by norm_num⟩
      · exact ⟨2, Or.inr rfl, 0, Or.inl rfl, by norm_num⟩
      · exact ⟨2, Or.inr rfl, 1, Or.inr rfl, by norm_num⟩

/-- Possible first contributions given total `t`. -/
def firsts (D1 D2 : Set ℝ) (t : ℝ) : Set ℝ := {a | a ∈ D1 ∧ ∃ b ∈ D2, a + b = t}

theorem firsts_differ :
    firsts {0, 1} {0, 2} 1 = {1} ∧ firsts {0, 2} {0, 1} 1 = {0} := by
  constructor
  · ext a
    simp only [firsts, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, b, hb, hs⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at hs <;> norm_num
    · rintro rfl; exact ⟨Or.inr rfl, 0, Or.inl rfl, by norm_num⟩
  · ext a
    simp only [firsts, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, b, hb, hs⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at hs <;> norm_num
    · rintro rfl; exact ⟨Or.inl rfl, 1, Or.inr rfl, by norm_num⟩

end Cascade.Assembly.Ports
