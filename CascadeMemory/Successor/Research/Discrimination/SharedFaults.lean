import Research.Discrimination.Fields

/-!
# Shared faults and re-addressing (B028 §D)

D1: a drop-cost model. Explanations are pairs `(h, S)`: a run `h` and a set `S` of reports
not upheld; consistent when every report outside `S` is honoured by `h`; cost `law h + Φ S`
(`⊤` if inconsistent). Additive `Φ` is the per-report error model; `copyCost` prices a set of
dropped reports by the distinct sources behind them.

D2: with copy structure, one shared fault can replace an independent explanation.

D3: re-addressing a report to a second, independently evolving valve.
-/

set_option linter.unusedSectionVars false

namespace B028.Discrimination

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

/-- With distinct sources, copy pricing is per-report pricing. -/
lemma copyCost_of_injective [DecidableEq Src] {src : J → Src} (hsrc : Function.Injective src)
    (w : Src → ℕ∞) : copyCost src w = additive (w ∘ src) := by
  funext S
  exact Finset.sum_image fun x _ y _ hxy => hsrc hxy

variable {law : H → ℕ∞} {Φ : Finset J → ℕ∞} {hon : J → H → Prop} [∀ j h, Decidable (hon j h)]

/-- **D1.** For monotone `Φ`, the cheapest explanation with run `h` costs
`law h + Φ (falsified h)`. -/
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

/-- **D1.** Every question about the run has the same field in the drop-cost model as under
the run-level rank. -/
theorem field_run_comp (hmono : Monotone Φ) (g : H → α) :
    field (dropCost law Φ hon) (g ∘ Prod.fst) = field (runRank law Φ hon) g := by
  apply field_eq_of_projCost_eq
  rw [projCost_comp]
  congr 1
  funext h
  exact projCost_run hmono h

/-- **D1 (additive recovers per-report errors).** With `Φ = additive e`, the run-level rank is
law cost plus the sum of the error costs of the falsified reports (the sk5cgwj8 rank shape). -/
theorem projCost_run_additive (e : J → ℕ∞) (h : H) :
    projCost (dropCost law (additive e) hon) Prod.fst h =
      law h + ∑ j ∈ falsified hon h, e j :=
  projCost_run (additive_mono e) h

/-- The run question itself. -/
theorem field_run (hmono : Monotone Φ) :
    field (dropCost law Φ hon) Prod.fst = field (runRank law Φ hon) id :=
  field_run_comp hmono id

end Model

/-! ## D2: reversal by a shared fault -/

section Reversal

/-- Valve law on `(h₀, h₁)`: staying free, changing costs 3. -/
def vlaw (h : Bool × Bool) : ℕ∞ := if h.1 = h.2 then 0 else 3

/-- Layout E (as stated by the lead): reports 0 and 1 say 'open at 0', report 2 says
'shut at 1'. -/
def honE (j : Fin 3) (h : Bool × Bool) : Prop := if j = 2 then h.2 = false else h.1 = true
instance (j : Fin 3) (h : Bool × Bool) : Decidable (honE j h) := by unfold honE; infer_instance

/-- Independent: each earlier report costs 2 to reject, the later 5. -/
def indepE : Finset (Fin 3) → ℕ∞ := additive ![2, 2, 5]
/-- Copy: the two earlier reports share one source (fault cost 2); the later costs 5. -/
def copyE : Finset (Fin 3) → ℕ∞ := copyCost (![0, 0, 1] : Fin 3 → Fin 2) ![2, 5]

/-- **D2, as stated.** Independent sources: the run 'changed' (open then shut) is the unique
best run; copy: the shared fault (shut throughout) is. Both settle the present 'shut': with the
copied pair about the past, the present answers do **not** differ; only the past does. -/
theorem reversal_earlier_pair :
    Settled (dropCost vlaw indepE honE) Prod.fst (true, false) ∧
    Settled (dropCost vlaw copyE honE) Prod.fst (false, false) ∧
    Settled (dropCost vlaw indepE honE) (Prod.snd ∘ Prod.fst) false ∧
    Settled (dropCost vlaw copyE honE) (Prod.snd ∘ Prod.fst) false := by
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

/-- Layout P: report 0 says 'open at 0'; reports 1 and 2 say 'shut at 1'. -/
def honP (j : Fin 3) (h : Bool × Bool) : Prop := if j = 0 then h.1 = true else h.2 = false
instance (j : Fin 3) (h : Bool × Bool) : Decidable (honP j h) := by unfold honP; infer_instance

/-- Independent: the earlier report costs 5 to reject, each later one 2. -/
def indepP : Finset (Fin 3) → ℕ∞ := additive ![5, 2, 2]
/-- Copy: the two later reports share one source (fault cost 2). -/
def copyP : Finset (Fin 3) → ℕ∞ := copyCost (![0, 1, 1] : Fin 3 → Fin 2) ![5, 2]

/-- **D2, present reversal.** With the copied pair about the present: independent sources make
'changed' the unique best run and settle the present 'shut'; copy structure makes the shared
fault (open throughout) the unique best run and settles the present 'open'. -/
theorem reversal_present_pair :
    Settled (dropCost vlaw indepP honP) Prod.fst (true, false) ∧
    Settled (dropCost vlaw copyP honP) Prod.fst (true, true) ∧
    Settled (dropCost vlaw indepP honP) (Prod.snd ∘ Prod.fst) false ∧
    Settled (dropCost vlaw copyP honP) (Prod.snd ∘ Prod.fst) true := by
  have mi : Monotone indepP := additive_mono _
  have mc : Monotone copyP := copyCost_mono _ _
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

/-! ## D3: re-addressing -/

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

/-- **D3 (A-questions).** The cheapest explanation with A-run `a` costs `lawA a + minB` if `a`
honours `r`, and `lawA a + effDrop e ra` otherwise. -/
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

/-- **D3 (A-questions).** Systems with the same effective drop cost have the same field for
every question about A alone. -/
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

/-- With a free baseline for B (`minB = 0`), the effective drop cost is
`min e (ra + minBr)`. -/
lemma effDrop_of_minB_zero (h0 : minB lawB = 0) (e ra : ℕ∞) :
    effDrop lawB pB e ra = min e (ra + minBr lawB pB) := by
  simp [effDrop, h0]

/-- **D3 (A-questions), rejection versus re-addressing.** A system offering only rejection at
`e` and one offering only re-addressing at `ra` agree on every A-question when
`e + minB = ra + minBr`. -/
theorem reject_vs_readdress_A {e ra : ℕ∞} (h : e + minB lawB = ra + minBr lawB pB)
    (g : HA → γ) :
    field (readCost lawA lawB pA pB e ⊤) (g ∘ fun x => x.1) =
      field (readCost lawA lawB pA pB ⊤ ra) (g ∘ fun x => x.1) :=
  field_A_eq lawA lawB pA pB (by rw [effDrop_reject_only, effDrop_readdress_only, h]) g

end General

/-! ### Witness: a B-question separates systems with equal effective drop cost -/

section Witness

/-- A is dear to open (5); B is mildly dear to open (1), the law `θF` of `Fields.lean`; `r` says
'open'. -/
def lawAw (a : Bool) : ℕ∞ := if a then 5 else 0

lemma minB_w : minB B028.Discrimination.θF = 0 :=
  le_antisymm ((iInf_le (fun b => B028.Discrimination.θF b) false).trans (by simp [B028.Discrimination.θF])) zero_le

lemma minBr_w : minBr B028.Discrimination.θF (fun b => b = true) = 1 :=
  le_antisymm (iInf₂_le (f := fun b (_ : b = true) => B028.Discrimination.θF b) true rfl)
    (le_iInf₂ fun b hb => by subst hb; simp [B028.Discrimination.θF])

/-- **D3 witness.** Rejection only at `e = 2` and re-addressing only at `ra = 1` have the same
effective drop cost (2), hence the same field for every A-question; but the B-state question
is settled 'shut' under rejection and 'open' under re-addressing. -/
theorem B_question_separates :
    effDrop B028.Discrimination.θF (fun b => b = true) 2 ⊤ = effDrop B028.Discrimination.θF (fun b => b = true) ⊤ 1 ∧
    (∀ {γ : Type} (g : Bool → γ),
      field (readCost lawAw B028.Discrimination.θF (fun a => a = true) (fun b => b = true) 2 ⊤)
          (g ∘ fun x => x.1) =
        field (readCost lawAw B028.Discrimination.θF (fun a => a = true) (fun b => b = true) ⊤ 1)
          (g ∘ fun x => x.1)) ∧
    Settled (readCost lawAw B028.Discrimination.θF (fun a => a = true) (fun b => b = true) 2 ⊤)
      (fun x => x.2.1) false ∧
    Settled (readCost lawAw B028.Discrimination.θF (fun a => a = true) (fun b => b = true) ⊤ 1)
      (fun x => x.2.1) true := by
  have heq : effDrop B028.Discrimination.θF (fun b => b = true) 2 ⊤ = effDrop B028.Discrimination.θF (fun b => b = true) ⊤ 1 := by
    rw [effDrop_reject_only, effDrop_readdress_only, minB_w, minBr_w]; rfl
  refine ⟨heq, fun g => field_A_eq _ _ _ _ heq g, ?_, ?_⟩ <;> unfold Settled
  · ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide

end Witness

end Readdress

end B028.Discrimination
