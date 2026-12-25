import CascadeMemory.RankedRuns.Field.Basic

/-!
# Shared faults and re-addressing

**Drop costs.** Explanations are pairs `(h, S)`: a run `h` and a set `S` of reports not upheld; consistent when every
report outside `S` is honoured by `h`; cost `law h + Φ S` (`⊤` if inconsistent). For monotone `Φ` no explanation with
run `h` is cheaper than the one that drops exactly the reports `h` falsifies (`projCost_run`), so every question about
the run has the field given by the run-level rank `runRank` (`field_run_comp`). `copyCost` prices a set of dropped
reports by the distinct sources behind them; with distinct sources it is `additive` (`copyCost_of_injective`).

**Shared faults.** Two examples in which pricing two reports about the earlier state as copies of one source changes the
unique best run. In one the settled present stays the same (`reversal_earlier_pair`); in the other it is reversed: a
change costs `5`, rejecting the later report `3` and rejecting an earlier one, or the source of both, `2`
(`Limits.past_copies_reverse_present`).

**Re-addressing.** A report about one valve may be rejected or read as about a second, independent valve. The field of
every question about the first valve depends on the two costs only through `effDrop` (`field_A_eq`); a question about
the second can separate a system that only rejects from one that only re-addresses (`B_question_separates`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.RankedRuns.Field

namespace DropCost

section Model

variable {H J Src α : Type*} [Fintype J] [DecidableEq J]

/-- Drop-cost ranking on explanations `(h, S)`. -/
def dropCost (law : H → ℕ∞) (Φ : Finset J → ℕ∞) (hon : J → H → Prop)
    [∀ j h, Decidable (hon j h)] (x : H × Finset J) : ℕ∞ :=
  if ∀ j, j ∉ x.2 → hon j x.1 then law x.1 + Φ x.2 else ⊤

/-- Reports a run falsifies. -/
def falsified (hon : J → H → Prop) [∀ j h, Decidable (hon j h)] (h : H) : Finset J :=
  Finset.univ.filter fun j => ¬ hon j h

/-- Per-report pricing: each dropped report pays its own cost. -/
def additive (e : J → ℕ∞) (S : Finset J) : ℕ∞ := ∑ j ∈ S, e j

/-- Copy pricing: a dropped set pays once per distinct source behind it. -/
def copyCost [DecidableEq Src] (src : J → Src) (w : Src → ℕ∞) (S : Finset J) : ℕ∞ :=
  ∑ s ∈ S.image src, w s

/-- The run-level rank: law cost plus the price of exactly the falsified reports. -/
def runRank (law : H → ℕ∞) (Φ : Finset J → ℕ∞) (hon : J → H → Prop)
    [∀ j h, Decidable (hon j h)] (h : H) : ℕ∞ :=
  law h + Φ (falsified hon h)

lemma additive_mono (e : J → ℕ∞) : Monotone (additive e) :=
  fun _ _ hST => Finset.sum_le_sum_of_subset hST

lemma copyCost_mono [DecidableEq Src] (src : J → Src) (w : Src → ℕ∞) :
    Monotone (copyCost src w) :=
  fun _ _ hST => Finset.sum_le_sum_of_subset (Finset.image_subset_image hST)

lemma copyCost_of_injective [DecidableEq Src] {src : J → Src} (hsrc : Function.Injective src)
    (w : Src → ℕ∞) : copyCost src w = additive (w ∘ src) := by
  funext S
  exact Finset.sum_image fun x _ y _ hxy => hsrc hxy

variable {law : H → ℕ∞} {Φ : Finset J → ℕ∞} {hon : J → H → Prop} [∀ j h, Decidable (hon j h)]

theorem projCost_run (hmono : Monotone Φ) (h : H) :
    projCost (dropCost law Φ hon) Prod.fst h = runRank law Φ hon h := by
  apply projCost_eq_of
  · refine ⟨(h, falsified hon h), rfl, ?_⟩
    have hc : ∀ j, j ∉ falsified hon h → hon j h := by
      intro j hj; simpa [falsified] using hj
    simp only [dropCost]; rw [if_pos hc]; rfl
  · rintro ⟨h', S⟩ rfl
    unfold dropCost
    split_ifs with hc
    · refine add_le_add le_rfl (hmono fun j hj => ?_)
      by_contra hjS
      exact (Finset.mem_filter.1 hj).2 (hc j hjS)
    · exact le_top

theorem field_run_comp (hmono : Monotone Φ) (g : H → α) :
    field (dropCost law Φ hon) (g ∘ Prod.fst) = field (runRank law Φ hon) g := by
  apply field_eq_of_projCost_eq
  rw [projCost_comp]
  congr 1
  funext h
  exact projCost_run hmono h

theorem field_run (hmono : Monotone Φ) :
    field (dropCost law Φ hon) Prod.fst = field (runRank law Φ hon) id :=
  field_run_comp hmono id

end Model

/-! ## Reversal by a shared fault -/

section Reversal

/-- Valve law on `(h₀, h₁)`: staying free, changing costs 3. -/
def vlaw (h : Bool × Bool) : ℕ∞ := if h.1 = h.2 then 0 else 3

/-- Reports 0 and 1 say 'open at 0', report 2 says 'shut at 1'. -/
def honE (j : Fin 3) (h : Bool × Bool) : Prop := if j = 2 then h.2 = false else h.1 = true
instance (j : Fin 3) (h : Bool × Bool) : Decidable (honE j h) := by unfold honE; infer_instance

/-- Independent sources: each earlier report costs 2 to reject, the later 5. -/
def indepE : Finset (Fin 3) → ℕ∞ := additive ![2, 2, 5]
/-- Copy: the two earlier reports share one source (fault cost 2); the later costs 5. -/
def copyE : Finset (Fin 3) → ℕ∞ := copyCost (![0, 0, 1] : Fin 3 → Fin 2) ![2, 5]

theorem reversal_earlier_pair :
    Settled (dropCost vlaw indepE honE) Prod.fst (true, false) ∧
    Settled (dropCost vlaw copyE honE) Prod.fst (false, false) ∧
    Settled (dropCost vlaw indepE honE) (Prod.snd ∘ Prod.fst) false ∧
    Settled (dropCost vlaw copyE honE) (Prod.snd ∘ Prod.fst) «false» := by
  have mi : Monotone indepE := additive_mono _
  have mc : Monotone copyE := copyCost_mono _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Settled
  · rw [field_run mi]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run mc]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run_comp mi]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run_comp mc]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide

end Reversal

end DropCost

namespace Limits

open DropCost

/-- Valve law: staying free, changing costs 5. -/
def vlaw5 (h : Bool × Bool) : ℕ∞ := if h.1 = h.2 then 0 else 5

/-- Independent: each earlier copy costs 2 to reject, the later report 3. -/
def indepE' : Finset (Fin 3) → ℕ∞ := additive ![2, 2, 3]
/-- Copy: the two earlier reports share one source (fault 2); the later report costs 3. -/
def copyE' : Finset (Fin 3) → ℕ∞ := copyCost (![0, 0, 1] : Fin 3 → Fin 2) ![2, 3]

theorem past_copies_reverse_present :
    Settled (dropCost vlaw5 indepE' honE) Prod.fst (true, true) ∧
    Settled (dropCost vlaw5 copyE' honE) Prod.fst (false, false) ∧
    Settled (dropCost vlaw5 indepE' honE) (Prod.snd ∘ Prod.fst) true ∧
    Settled (dropCost vlaw5 copyE' honE) (Prod.snd ∘ Prod.fst) «false» := by
  have mi : Monotone indepE' := additive_mono _
  have mc : Monotone copyE' := copyCost_mono _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Settled
  · rw [field_run mi]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run mc]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run_comp mi]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run_comp mc]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide

end Limits

/-! ## Re-addressing -/

namespace Readdress

/-- How report `r` is read: about valve A (cost 0), re-addressed to valve B, or rejected. -/
inductive Reading | asA | toB | reject
  deriving DecidableEq

instance : Fintype Reading := ⟨{.asA, .toB, .reject}, by intro r; cases r <;> simp⟩

section General

variable {HA HB γ : Type*} (lawA : HA → ℕ∞) (lawB : HB → ℕ∞) (pA : HA → Prop) (pB : HB → Prop)
  [DecidablePred pA] [DecidablePred pB]

/-- Product law plus the cost of the reading of `r`: as about A (must hold of A's run, free),
re-addressed to B (must hold of B's run, cost `ra`), or rejected (cost `e`). Setting `ra = ⊤`
gives a system offering only rejection; `e = ⊤`, only re-addressing. -/
def readCost (e ra : ℕ∞) : HA × HB × Reading → ℕ∞
  | (a, b, .asA) => lawA a + lawB b + (if pA a then 0 else ⊤)
  | (a, b, .toB) => lawA a + lawB b + (if pB b then ra else ⊤)
  | (a, b, .reject) => lawA a + lawB b + e

/-- B's cheapest run. -/
noncomputable def minB : ℕ∞ := ⨅ b, lawB b
/-- B's cheapest run honouring `r`. -/
noncomputable def minBr : ℕ∞ := ⨅ (b) (_ : pB b), lawB b
/-- Effective cost of not reading `r` as about A, including B's part. -/
noncomputable def effDrop (e ra : ℕ∞) : ℕ∞ := min (e + minB lawB) (ra + minBr lawB pB)

theorem projCost_A (e ra : ℕ∞) (a : HA) :
    projCost (readCost lawA lawB pA pB e ra) (fun x => x.1) a =
      lawA a + (if pA a then minB lawB else effDrop lawB pB e ra) := by
  apply le_antisymm
  · split_ifs with ha
    · rw [minB, ENat.add_iInf]
      exact le_iInf fun b =>
        (projCost_le_of (e := (a, b, Reading.asA)) rfl).trans (by simp [readCost, ha])
    · rw [effDrop, ← min_add_add_left]
      apply le_min
      · rw [minB, ENat.add_iInf, ENat.add_iInf]
        exact le_iInf fun b => (projCost_le_of (e := (a, b, Reading.reject)) rfl).trans
          (le_of_eq (by simp only [readCost]; rw [add_assoc, add_comm (lawB b)]))
      · rw [minBr, ENat.add_iInf]
        simp only [ENat.add_iInf]
        exact le_iInf₂ fun b hb => (projCost_le_of (e := (a, b, Reading.toB)) rfl).trans
          (le_of_eq (by simp only [readCost, if_pos hb]; rw [add_assoc, add_comm (lawB b)]))
  · refine le_projCost ?_
    rintro ⟨a', b, r⟩ rfl
    have hB : minB lawB ≤ lawB b := iInf_le _ b
    cases r with
    | asA =>
      by_cases hA : pA a'
      · simp only [readCost, if_pos hA, add_zero]; exact add_le_add le_rfl hB
      · simp [readCost, hA]
    | toB =>
      by_cases hb : pB b
      · simp only [readCost, if_pos hb]
        split_ifs
        · exact (add_le_add le_rfl hB).trans le_self_add
        · have : minBr lawB pB ≤ lawB b := iInf₂_le b hb
          calc lawA a' + effDrop lawB pB e ra ≤ lawA a' + (ra + lawB b) :=
                add_le_add le_rfl ((min_le_right _ _).trans (add_le_add le_rfl this))
            _ = lawA a' + lawB b + ra := by rw [add_comm ra, add_assoc]
      · simp [readCost, hb]
    | reject =>
      simp only [readCost]
      split_ifs
      · exact (add_le_add le_rfl hB).trans le_self_add
      · calc lawA a' + effDrop lawB pB e ra ≤ lawA a' + (e + lawB b) :=
              add_le_add le_rfl ((min_le_left _ _).trans (add_le_add le_rfl hB))
          _ = lawA a' + lawB b + e := by rw [add_comm e, add_assoc]

theorem field_A_eq {e ra e' ra' : ℕ∞}
    (h : effDrop lawB pB e ra = effDrop lawB pB e' ra') (g : HA → γ) :
    field (readCost lawA lawB pA pB e ra) (g ∘ fun x => x.1) =
      field (readCost lawA lawB pA pB e' ra') (g ∘ fun x => x.1) :=
  field_comp_eq_of_projCost_eq
    (funext fun a => by rw [projCost_A, projCost_A, h]) g

lemma effDrop_reject_only (e : ℕ∞) : effDrop lawB pB e ⊤ = e + minB lawB := by
  simp [effDrop]

lemma effDrop_readdress_only (ra : ℕ∞) : effDrop lawB pB ⊤ ra = ra + minBr lawB pB := by
  simp [effDrop]

end General

/-! ### Witness: a B-question separates systems with equal effective drop cost -/

section Witness

/-- The law of valve A: 'open' costs 5. In the example B has the law `θF`, and `r` says 'open'. -/
def lawAw (a : Bool) : ℕ∞ := if a then 5 else 0

lemma minB_w : minB RankedRuns.Field.θF = 0 :=
  le_antisymm ((iInf_le (fun b => RankedRuns.Field.θF b) false).trans (by simp [RankedRuns.Field.θF])) zero_le

lemma minBr_w : minBr RankedRuns.Field.θF (fun b => b = true) = 1 :=
  le_antisymm (iInf₂_le (f := fun b (_ : b = true) => RankedRuns.Field.θF b) true rfl)
    (le_iInf₂ fun b hb => by subst hb; simp [RankedRuns.Field.θF])

theorem B_question_separates :
    effDrop RankedRuns.Field.θF (fun b => b = true) 2 ⊤ = effDrop RankedRuns.Field.θF (fun b => b = true) ⊤ 1 ∧
    (∀ {γ : Type} (g : Bool → γ),
      field (readCost lawAw RankedRuns.Field.θF (fun a => a = true) (fun b => b = true) 2 ⊤)
          (g ∘ fun x => x.1) =
        field (readCost lawAw RankedRuns.Field.θF (fun a => a = true) (fun b => b = true) ⊤ 1)
          (g ∘ fun x => x.1)) ∧
    Settled (readCost lawAw RankedRuns.Field.θF (fun a => a = true) (fun b => b = true) 2 ⊤)
      (fun x => x.2.1) false ∧
    Settled (readCost lawAw RankedRuns.Field.θF (fun a => a = true) (fun b => b = true) ⊤ 1)
      (fun x => x.2.1) «true» := by
  have heq : effDrop RankedRuns.Field.θF (fun b => b = true) 2 ⊤ =
      effDrop RankedRuns.Field.θF (fun b => b = true) ⊤ 1 := by
    rw [effDrop_reject_only, effDrop_readdress_only, minB_w, minBr_w]; rfl
  refine ⟨heq, fun g => field_A_eq _ _ _ _ heq g, ?_, ?_⟩ <;> unfold Settled
  · ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide

end Witness

end Readdress

end Cascade.RankedRuns.Field
