import Research.RankedRuns.Basic

/-!
# A011 · Ranked runs: most plausible explanations as minimum-weight diagnoses

Components are the reports `J` and the steps `Fin n`.  A run `h` makes a report abnormal when it
falsifies it, and a step abnormal when it changes there (`h i ≠ h (i+1)`).  `abnormal r h` is the
set of abnormal components.  A (strict) **diagnosis** is a set `Δ` of components that is exactly the
abnormal set of some run; a **weak** (Reiter-style) diagnosis is one containing the abnormal set of
some run (components outside `Δ` behave normally).  Weights: a report weighs its error cost, a step
`i` weighs `s i`.

`ChangeOnly c s`: the law prices a step only by whether it is a change,
`c i w w' = if w = w' then 0 else s i` (step-dependent; the brief's uniform case is `s` constant).

* `rank_eq_weight`: under `ChangeOnly c s`, `rank c r h = weight r s (abnormal r h)`.
* `mostPlausible_iff_minDiagnosis`: an explanation is most plausible iff its declared-false set is
  the falsified set and the run's abnormal set is a minimum-weight diagnosis;
  `minDiagnosis_realized` gives the converse direction from diagnoses to explanations.
* `best_iff_minWeak`: the same with weak diagnoses.
* `not_changeOnly_witness`: without `ChangeOnly`, the rank need not be a function of the abnormal
  set (a direction-dependent law on `Bool`), so no component weighting represents it.
-/

set_option autoImplicit false

namespace A011.RankedRuns.Diagnosis

open A011.RankedRuns Finset

variable {W J : Type*} {n : ℕ}

/-- Steps at which the run changes. -/
noncomputable def changedSteps (h : Run W n) : Finset (Fin n) :=
  open Classical in univ.filter (fun i => h i.castSucc ≠ h i.succ)

/-- Abnormal components of a run: falsified reports and changing steps. -/
noncomputable def abnormal [Fintype J] (r : J → Report W n) (h : Run W n) :
    Finset (J ⊕ Fin n) :=
  (violated r h).disjSum (changedSteps h)

/-- Weight of a set of components. -/
def weight (r : J → Report W n) (s : Fin n → ℕ∞) (Δ : Finset (J ⊕ Fin n)) : ℕ∞ :=
  ∑ x ∈ Δ, Sum.elim (fun j => (r j).e) s x

/-- Strict diagnosis: exactly the abnormal set of some run. -/
def IsDiagnosis [Fintype J] (r : J → Report W n) (Δ : Finset (J ⊕ Fin n)) : Prop :=
  ∃ h, abnormal r h = Δ

/-- Weak (Reiter-style) diagnosis: contains the abnormal set of some run. -/
def IsWeakDiagnosis [Fintype J] (r : J → Report W n) (Δ : Finset (J ⊕ Fin n)) : Prop :=
  ∃ h, abnormal r h ⊆ Δ

/-- Minimum-weight strict diagnosis. -/
def IsMinDiagnosis [Fintype J] (r : J → Report W n) (s : Fin n → ℕ∞)
    (Δ : Finset (J ⊕ Fin n)) : Prop :=
  IsDiagnosis r Δ ∧ ∀ Δ', IsDiagnosis r Δ' → weight r s Δ ≤ weight r s Δ'

/-- The law prices a step only by whether it is a change. -/
def ChangeOnly (c : Law W n) (s : Fin n → ℕ∞) : Prop :=
  open Classical in ∀ i w w', c i w w' = if w = w' then 0 else s i

variable {c : Law W n} {s : Fin n → ℕ∞}

theorem stepCost_eq (hc : ChangeOnly c s) (h : Run W n) :
    stepCost c h = ∑ i ∈ changedSteps h, s i := by
  classical
  rw [stepCost, changedSteps, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [hc]
  by_cases e : h i.castSucc = h i.succ <;> simp [e]

variable [Fintype J] {r : J → Report W n}

/-- **Rank is diagnosis weight** under a change-only law. -/
theorem rank_eq_weight (hc : ChangeOnly c s) (h : Run W n) :
    rank c r h = weight r s (abnormal r h) := by
  rw [rank, weight, abnormal, Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [stepCost_eq hc, ← errCost_violated, errCost, add_comm]

/-- **Most plausible explanations are minimum-weight diagnoses** (under a change-only law). -/
theorem mostPlausible_iff_minDiagnosis (hc : ChangeOnly c s) (h : Run W n) (F : Finset J) :
    MostPlausible c r h F ↔ F = violated r h ∧ IsMinDiagnosis r s (abnormal r h) := by
  rw [mostPlausible_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hb
    refine ⟨⟨h, rfl⟩, ?_⟩
    rintro _ ⟨h', rfl⟩
    rw [← rank_eq_weight hc, ← rank_eq_weight hc]
    exact hb h'
  · rintro ⟨-, hmin⟩ h'
    rw [rank_eq_weight hc, rank_eq_weight hc]
    exact hmin _ ⟨h', rfl⟩

/-- Every minimum-weight diagnosis is the abnormal set of a most plausible explanation. -/
theorem minDiagnosis_realized (hc : ChangeOnly c s) {Δ : Finset (J ⊕ Fin n)}
    (hΔ : IsMinDiagnosis r s Δ) :
    ∃ h, abnormal r h = Δ ∧ MostPlausible c r h (violated r h) := by
  obtain ⟨h, rfl⟩ := hΔ.1
  exact ⟨h, rfl, (mostPlausible_iff_minDiagnosis hc h _).mpr ⟨rfl, hΔ⟩⟩

/-- **The same with weak diagnoses**: a run is most plausible iff its abnormal set weighs no more
than any weak diagnosis. -/
theorem best_iff_minWeak (hc : ChangeOnly c s) (h : Run W n) :
    h ∈ best c r ↔ ∀ Δ, IsWeakDiagnosis r Δ → weight r s (abnormal r h) ≤ weight r s Δ := by
  constructor
  · rintro hb Δ ⟨h', hsub⟩
    rw [← rank_eq_weight hc]
    refine (hb h').trans ?_
    rw [rank_eq_weight hc]
    exact sum_le_sum_of_subset hsub
  · intro H h'
    rw [rank_eq_weight hc, rank_eq_weight hc]
    exact H _ ⟨h', subset_refl _⟩

/-- **Without a change-only law the correspondence has no component weighting**: on `Bool` with
no reports and a direction-dependent law (`false → true` costs 1, `true → false` costs 2), two runs
have the same abnormal set and different ranks. -/
theorem not_changeOnly_witness :
    ∃ (c : Law Bool 1) (r : Empty → Report Bool 1) (h h' : Run Bool 1),
      abnormal r h = abnormal r h' ∧ rank c r h ≠ rank c r h' := by
  let c : Law Bool 1 := fun _ w w' => if w = w' then 0 else if w = false then 1 else 2
  refine ⟨c, Empty.elim, ![false, true], ![true, false], ?_, ?_⟩
  · have hv : ∀ h : Run Bool 1, violated (Empty.elim : Empty → Report Bool 1) h = ∅ :=
      fun _ => Finset.eq_empty_of_isEmpty _
    have hs : ∀ h : Run Bool 1, h 0 ≠ h 1 → changedSteps h = univ := by
      intro h hne
      ext i
      fin_cases i
      simp [changedSteps, hne]
    rw [abnormal, abnormal, hv, hv, hs _ (by decide), hs _ (by decide)]
  · simp [rank, stepCost, c]

end A011.RankedRuns.Diagnosis
