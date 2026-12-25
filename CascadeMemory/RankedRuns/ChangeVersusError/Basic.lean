import Mathlib

/-!
# Ranked runs: change of the subject and error in the reports

## The model

* States `W`; a **run** of length `n` is `h : Fin (n+1) → W` (times `0, …, n`; the present is `Fin.last n`).
* A **change law** is a cost `c : Fin n → W → W → ℕ∞`: `c i w w'` is the cost of passing from `w` at time `i` to `w'` at
  time `i+1` (`⊤` = forbidden; `c i w w = 0` is not required).
* A **report** has a valid time `t`, a content `φ : Set W` and an error cost `e : ℕ∞` (`⊤` = infallible).
* An **explanation** is a pair `(h, F)` with `F : Finset J` the reports declared false.  It is `Consistent` in the
  **strict** reading: `j ∈ F ↔ h (t j) ∉ φ j`.  The lax reading (`j ∉ F → h (t j) ∈ φ j`) is `LaxConsistent`; it has the
  same minimum and the same most plausible runs (`lax_lowerBound_iff`, `laxBest_iff`).
* The **most plausible** explanations are the consistent ones of minimal `cost`.  With finitely many reports, an
  explanation is most plausible iff its run minimises `rank c r h = stepCost c h + Σ_j pen (r j) h` and `F` is the set
  of reports that the run falsifies (`mostPlausible_iff`).

## Order of the reports

Conditioning on reports one at a time, each at a fixed cost, adds that report's penalty to the ranking
(`rankSeq_append`).  Every order gives the same ranking, the same best runs and the same present attribution
(`rankSeq_perm`, `bestSeq_perm`, `presentSeq_perm`), those of the family of reports (`rankSeq_eq_rank`), and relabelling
the family changes nothing either (`mostPlausible_reindex`, `presentAttr_reindex`).  If the last report received is made
infallible (`rankRec`), order matters (`recency_present_order_dependent`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

open Finset

variable {W : Type*} {J : Type*} {n : ℕ}

/-- A run over times `0, …, n`. -/
abbrev Run (W : Type*) (n : ℕ) := Fin (n + 1) → W

/-- A time-indexed change law: `c i w w'` is the cost of the step from time `i` to `i+1`. -/
abbrev Law (W : Type*) (n : ℕ) := Fin n → W → W → ℕ∞

/-- A dated report with an error cost. Its content is about the whole state at its time. -/
structure Report (W : Type*) (n : ℕ) where
  /-- valid time -/
  t : Fin (n + 1)
  /-- content -/
  φ : Set W
  /-- cost of declaring the report false (`⊤`: infallible) -/
  e : ℕ∞

/-- Total change cost of a run. -/
def stepCost (c : RankedRuns.Law W n) (h : Run W n) : ℕ∞ := ∑ i : Fin n, c i (h i.castSucc) (h i.succ)

/-- Total error cost of declaring the reports in `F` false. -/
def errCost (r : J → RankedRuns.Report W n) (F : Finset J) : ℕ∞ := ∑ j ∈ F, (r j).e

/-- The cost `κ(h, F)` of an explanation. -/
def cost (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) (h : Run W n) (F : Finset J) : ℕ∞ :=
  stepCost c h + errCost r F

/-- **Strict consistency**: the reports declared false are exactly those the run falsifies. -/
def Consistent (r : J → RankedRuns.Report W n) (h : Run W n) (F : Finset J) : Prop :=
  ∀ j, j ∈ F ↔ h (r j).t ∉ (r j).φ

/-- Lax consistency: every report not declared false holds on the run. -/
def LaxConsistent (r : J → RankedRuns.Report W n) (h : Run W n) (F : Finset J) : Prop :=
  ∀ j, j ∉ F → h (r j).t ∈ (r j).φ

/-- The most plausible explanations: consistent, of minimal cost among consistent ones. -/
def MostPlausible (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) (h : Run W n) (F : Finset J) : Prop :=
  Consistent r h F ∧ ∀ h' F', Consistent r h' F' → cost c r h F ≤ cost c r h' F'

/-- The present attribution: present states of the most plausible explanations. -/
def presentAttr (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) : Set W :=
  {w | ∃ h F, MostPlausible c r h F ∧ h (Fin.last n) = w}

/-- Penalty a report puts on a run: its error cost if the run falsifies it, else `0`. -/
noncomputable def pen (ρ : RankedRuns.Report W n) (h : Run W n) : ℕ∞ :=
  open Classical in if h ρ.t ∈ ρ.φ then 0 else ρ.e

/-- The reports a run falsifies. -/
noncomputable def violated [Fintype J] (r : J → RankedRuns.Report W n) (h : Run W n) : Finset J :=
  open Classical in univ.filter (fun j => h (r j).t ∉ (r j).φ)

/-- The rank (implausibility) of a run: change cost plus the penalties of the reports. -/
noncomputable def rank [Fintype J] (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) (h : Run W n) : ℕ∞ :=
  stepCost c h + ∑ j, pen (r j) h

/-- Runs of minimal rank. -/
def best [Fintype J] (c : RankedRuns.Law W n) (r : J → RankedRuns.Report W n) : Set (Run W n) :=
  {h | ∀ h', rank c r h ≤ rank c r h'}

section Basic

variable [Fintype J] {c : RankedRuns.Law W n} {r : J → RankedRuns.Report W n}

theorem mem_violated {h : Run W n} {j : J} : j ∈ violated r h ↔ h (r j).t ∉ (r j).φ := by
  classical
  simp [violated]

theorem consistent_iff {h : Run W n} {F : Finset J} : Consistent r h F ↔ F = violated r h := by
  constructor
  · intro hc; ext j; rw [hc j, mem_violated]
  · rintro rfl j; exact mem_violated

theorem consistent_violated (h : Run W n) : Consistent r h (violated r h) :=
  consistent_iff.mpr rfl

theorem violated_eq_empty_iff {h : Run W n} :
    violated r h = ∅ ↔ ∀ j, h (r j).t ∈ (r j).φ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_violated, not_not]

theorem errCost_violated (h : Run W n) : errCost r (violated r h) = ∑ j, pen (r j) h := by
  classical
  rw [errCost, violated, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pen
  by_cases hj : h (r j).t ∈ (r j).φ <;> simp [hj]

theorem cost_violated (h : Run W n) : cost c r h (violated r h) = rank c r h := by
  rw [cost, errCost_violated, rank]

theorem mostPlausible_iff {h : Run W n} {F : Finset J} :
    MostPlausible c r h F ↔ F = violated r h ∧ h ∈ best c r := by
  constructor
  · rintro ⟨hc, hmin⟩
    have hF := consistent_iff.mp hc
    refine ⟨hF, fun h' => ?_⟩
    have := hmin h' (violated r h') (consistent_violated h')
    rwa [hF, cost_violated, cost_violated] at this
  · rintro ⟨rfl, hb⟩
    refine ⟨consistent_violated h, fun h' F' hc' => ?_⟩
    rw [consistent_iff.mp hc', cost_violated, cost_violated]
    exact hb h'

theorem presentAttr_eq : presentAttr c r = (fun h => h (Fin.last n)) '' best c r := by
  ext w
  simp only [presentAttr, Set.mem_ofPred_eq, Set.mem_image, mostPlausible_iff]
  constructor
  · rintro ⟨h, F, ⟨-, hb⟩, rfl⟩; exact ⟨h, hb, rfl⟩
  · rintro ⟨h, hb, rfl⟩; exact ⟨h, _, ⟨rfl, hb⟩, rfl⟩

/-! ### The lax reading has the same minimum and the same best runs -/

omit [Fintype J] in
theorem Consistent.lax {h : Run W n} {F : Finset J} (hc : Consistent r h F) :
    LaxConsistent r h F := fun j hj => by
  by_contra hn; exact hj ((hc j).mpr hn)

theorem rank_le_cost_of_lax {h : Run W n} {F : Finset J} (hl : LaxConsistent r h F) :
    rank c r h ≤ cost c r h F := by
  rw [← cost_violated, cost, cost]
  gcongr
  refine Finset.sum_le_sum_of_subset fun j hj => ?_
  by_contra hn; exact mem_violated.mp hj (hl j hn)

theorem lax_lowerBound_iff (x : ℕ∞) :
    (∀ h' F', LaxConsistent r h' F' → x ≤ cost c r h' F') ↔ ∀ h', x ≤ rank c r h' := by
  constructor
  · intro H h'
    rw [← cost_violated]; exact H h' _ (consistent_violated h').lax
  · intro H h' F' hl; exact (H h').trans (rank_le_cost_of_lax hl)

theorem laxBest_iff (h : Run W n) :
    (∃ F, LaxConsistent r h F ∧ ∀ h' F', LaxConsistent r h' F' → cost c r h F ≤ cost c r h' F')
      ↔ h ∈ best c r := by
  constructor
  · rintro ⟨F, hl, hmin⟩ h'
    exact (rank_le_cost_of_lax hl).trans ((lax_lowerBound_iff _).mp hmin h')
  · intro hb
    refine ⟨violated r h, (consistent_violated h).lax, ?_⟩
    rw [cost_violated, lax_lowerBound_iff]; exact hb

end Basic

/-! ## Order independence -/

section Order

variable [Fintype J] {J' : Type*} [Fintype J'] {c : RankedRuns.Law W n}

theorem rank_reindex (r : J → RankedRuns.Report W n) (σ : J' ≃ J) (h : Run W n) :
    rank c (r ∘ σ) h = rank c r h := by
  simp only [rank, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun j => pen (r j) h)]

theorem best_reindex (r : J → RankedRuns.Report W n) (σ : J' ≃ J) : best c (r ∘ σ) = best c r := by
  ext h; simp only [best, Set.mem_ofPred_eq, rank_reindex]

theorem violated_reindex (r : J → RankedRuns.Report W n) (σ : J' ≃ J) (h : Run W n) :
    (violated (r ∘ σ) h).map σ.toEmbedding = violated r h := by
  ext j
  simp only [Finset.mem_map_equiv, mem_violated, Function.comp_apply, Equiv.apply_symm_apply]

theorem mostPlausible_reindex (r : J → RankedRuns.Report W n) (σ : J' ≃ J) (h : Run W n) (F : Finset J') :
    MostPlausible c (r ∘ σ) h F ↔ MostPlausible c r h (F.map σ.toEmbedding) := by
  rw [mostPlausible_iff, mostPlausible_iff, best_reindex, ← violated_reindex r σ h,
    Finset.map_inj]

theorem presentAttr_reindex (r : J → RankedRuns.Report W n) (σ : J' ≃ J) :
    presentAttr c (r ∘ σ) = presentAttr c r := by
  rw [presentAttr_eq, presentAttr_eq, best_reindex]

/-! ### Conditioning on reports one at a time -/

/-- The ranking after receiving the reports in the list `l`, starting from the law's ranking. -/
noncomputable def rankSeq (c : RankedRuns.Law W n) (l : List (RankedRuns.Report W n)) (h : Run W n) : ℕ∞ :=
  stepCost c h + (l.map fun ρ => pen ρ h).sum

def bestSeq (c : RankedRuns.Law W n) (l : List (RankedRuns.Report W n)) : Set (Run W n) :=
  {h | ∀ h', rankSeq c l h ≤ rankSeq c l h'}

def presentSeq (c : RankedRuns.Law W n) (l : List (RankedRuns.Report W n)) : Set W :=
  (fun h => h (Fin.last n)) '' bestSeq c l

theorem rankSeq_nil (h : Run W n) : rankSeq c [] h = stepCost c h := by simp [rankSeq]

theorem rankSeq_append (l : List (RankedRuns.Report W n)) (ρ : RankedRuns.Report W n) (h : Run W n) :
    rankSeq c (l ++ [ρ]) h = rankSeq c l h + pen ρ h := by
  simp [rankSeq, add_assoc]

theorem rankSeq_perm {l l' : List (RankedRuns.Report W n)} (hl : l.Perm l') : rankSeq c l = rankSeq c l' := by
  funext h; simp only [rankSeq]; rw [(hl.map _).sum_eq]

theorem bestSeq_perm {l l' : List (RankedRuns.Report W n)} (hl : l.Perm l') : bestSeq c l = bestSeq c l' := by
  simp only [bestSeq, rankSeq_perm hl]

theorem presentSeq_perm {l l' : List (RankedRuns.Report W n)} (hl : l.Perm l') :
    presentSeq c l = presentSeq c l' := by
  simp only [presentSeq, bestSeq_perm hl]

theorem rankSeq_eq_rank (r : J → RankedRuns.Report W n) (l : List J) (hnd : l.Nodup) (hall : ∀ j, j ∈ l) :
    rankSeq c (l.map r) = rank c r := by
  funext h
  have hp : l.Perm (Finset.univ : Finset J).toList :=
    (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr (by simp [hall])
  simp only [rankSeq, rank, List.map_map]
  rw [(hp.map _).sum_eq]
  congr 1
  exact Finset.sum_map_toList _ _

theorem bestSeq_eq_best (r : J → RankedRuns.Report W n) (l : List J) (hnd : l.Nodup) (hall : ∀ j, j ∈ l) :
    bestSeq c (l.map r) = best c r := by
  simp only [bestSeq, best, rankSeq_eq_rank r l hnd hall]

theorem presentSeq_eq_presentAttr (r : J → RankedRuns.Report W n) (l : List J) (hnd : l.Nodup)
    (hall : ∀ j, j ∈ l) : presentSeq c (l.map r) = presentAttr c r := by
  rw [presentSeq, bestSeq_eq_best r l hnd hall, presentAttr_eq]

/-! ### The last report made infallible -/

/-- The ranking after the reports `l` and then `ρ`, with `ρ` made infallible. -/
noncomputable def rankRec (c : RankedRuns.Law W n) (l : List (RankedRuns.Report W n)) (ρ : RankedRuns.Report W n) :
    Run W n → ℕ∞ :=
  rankSeq c (l ++ [{ ρ with e := ⊤ }])

def bestRec (c : RankedRuns.Law W n) (l : List (RankedRuns.Report W n)) (ρ : RankedRuns.Report W n) : Set (Run W n) :=
  {h | ∀ h', rankRec c l ρ h ≤ rankRec c l ρ h'}

def presentRec (c : RankedRuns.Law W n) (l : List (RankedRuns.Report W n)) (ρ : RankedRuns.Report W n) : Set W :=
  (fun h => h (Fin.last n)) '' bestRec c l ρ

end Order

namespace Examples.BasicWitness

/-- The law that forbids every change. -/
def stay : RankedRuns.Law Bool 1 := fun _ w w' => if w = w' then 0 else ⊤

/-- The report that the state at time `0` is `b`, with error cost `1`. -/
def early (b : Bool) : RankedRuns.Report Bool 1 := ⟨0, {b}, 1⟩

theorem pen_early (b : Bool) (h : Run Bool 1) : pen (early b) h = if h 0 = b then 0 else 1 := by
  simp [pen, early]

theorem pen_early_top (b : Bool) (h : Run Bool 1) :
    pen { early b with e := ⊤ } h = if h 0 = b then 0 else ⊤ := by
  simp [pen, early]

theorem stepCost_stay (h : Run Bool 1) : stepCost stay h = if h 0 = h 1 then 0 else ⊤ := by
  simp [stepCost, stay]

theorem rankRec_stay (b : Bool) (h : Run Bool 1) :
    rankRec stay [early (!b)] (early b) h = if h 0 = b ∧ h 1 = b then 1 else ⊤ := by
  simp only [rankRec, rankSeq, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, pen_early, pen_early_top, stepCost_stay]
  cases b <;> cases h 0 <;> cases h 1 <;> simp

theorem recency_present_order_dependent :
    presentRec stay [early true] (early false) = {false} ∧
      presentRec stay [early false] (early true) = {true} := by
  have key : ∀ b : Bool, presentRec stay [early (!b)] (early b) = {b} := by
    intro b
    ext w
    simp only [presentRec, bestRec, Set.mem_image, Set.mem_ofPred_eq, rankRec_stay,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, H, rfl⟩
      have := H (fun _ => b)
      rw [_root_.if_pos (And.intro rfl rfl)] at this
      by_contra hb
      rw [if_neg (fun hh => hb hh.2)] at this
      exact absurd this (by decide)
    · rintro rfl
      refine ⟨fun _ => w, fun h' => ?_, rfl⟩
      rw [_root_.if_pos (And.intro rfl rfl)]
      split_ifs <;> simp
  have kT := key true
  have kF := key false
  simp only [Bool.not_true, Bool.not_false] at kT kF
  exact ⟨kF, kT⟩

end Examples.BasicWitness

end Cascade.RankedRuns
