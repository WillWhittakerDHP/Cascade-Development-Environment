import Research.RankedRuns.Basic

/-!
# A011 · Ranked runs: the two-report threshold between "changed" and "wrong"

Two times `0, 1`, a step-independent law `c : W → W → ℕ∞`, an earlier report `ψ` about time `0`
(error cost `eψ`) and a later report `φ` about time `1` (error cost `eφ`).  The explanation
"the subject changed" is the one declaring no report false (`F = ∅`).

`gap c A B = ⨅ {c a b | a ∈ A, b ∈ B}` is the cheapest step from `A` to `B` (`⊤` if there is none);
`d = gap c ψ φ` is the cheapest reconciling change.

* `changed_mostPlausible_iff` (exact, no hypotheses): "changed" is among the most plausible iff
  `ψ` and `φ` are both inhabited and
  `d ≤ eψ + gap c ψᶜ φ`, `d ≤ eφ + gap c ψ φᶜ`, `d ≤ eψ + eφ + gap c ψᶜ φᶜ`:
  each error explanation pays its error costs plus the cheapest run consistent with what it keeps.
* `changed_mostPlausible_iff_of_refl`: if `c w w = 0`, `ψ, φ` are disjoint (jointly inconsistent
  under no change) and inhabited, the condition is `d ≤ min eψ eφ`.
* `changed_unique_iff_of_refl`: under the same hypotheses, every most plausible explanation is
  "changed" iff `d < min eψ eφ`.
* Boundaries: `forbidden_change_forces_error` (`d = ⊤`, some report fallible) and
  `infallible_forces_change` (`eψ = eφ = ⊤`, `d < ⊤`).
-/

set_option autoImplicit false

namespace A011.RankedRuns.TwoReport

open A011.RankedRuns

variable {W : Type*}

/-- The two reports: `false` is the earlier report `ψ` about time `0`, `true` the later report `φ`
about time `1`. -/
def reports (ψ φ : Set W) (eψ eφ : ℕ∞) : Bool → Report W 1
  | false => ⟨0, ψ, eψ⟩
  | true => ⟨1, φ, eφ⟩

/-- A step-independent law on two times. -/
def law (c : W → W → ℕ∞) : Law W 1 := fun _ => c

/-- The run `a` at time `0`, `b` at time `1`. -/
def run2 (a b : W) : Run W 1 := ![a, b]

/-- Cheapest step from `A` to `B` (`⊤` when there is none). -/
noncomputable def gap (c : W → W → ℕ∞) (A B : Set W) : ℕ∞ :=
  ⨅ p : {p : W × W // p.1 ∈ A ∧ p.2 ∈ B}, c p.1.1 p.1.2

variable {c : W → W → ℕ∞} {ψ φ : Set W} {eψ eφ : ℕ∞}

theorem gap_le {A B : Set W} {a b : W} (ha : a ∈ A) (hb : b ∈ B) : gap c A B ≤ c a b :=
  iInf_le (fun p : {p : W × W // p.1 ∈ A ∧ p.2 ∈ B} => c p.1.1 p.1.2) ⟨(a, b), ha, hb⟩

theorem gap_attained {A B : Set W} {a b : W} (ha : a ∈ A) (hb : b ∈ B) :
    ∃ a' ∈ A, ∃ b' ∈ B, c a' b' = gap c A B := by
  have : Nonempty {p : W × W // p.1 ∈ A ∧ p.2 ∈ B} := ⟨⟨(a, b), ha, hb⟩⟩
  obtain ⟨⟨⟨a', b'⟩, ha', hb'⟩, h⟩ :=
    ciInf_mem (fun p : {p : W × W // p.1 ∈ A ∧ p.2 ∈ B} => c p.1.1 p.1.2)
  exact ⟨a', ha', b', hb', h⟩

theorem gap_eq_top {A B : Set W} (H : ∀ a ∈ A, ∀ b ∈ B, c a b = ⊤) : gap c A B = ⊤ :=
  iInf_eq_top.mpr fun p => H _ p.2.1 _ p.2.2

theorem gap_cases (A B : Set W) : gap c A B = ⊤ ∨ ∃ a ∈ A, ∃ b ∈ B, c a b = gap c A B := by
  by_cases H : ∃ a ∈ A, ∃ b ∈ B, True
  · obtain ⟨a, ha, b, hb, -⟩ := H; exact Or.inr (gap_attained ha hb)
  · left; apply gap_eq_top; intro a ha b hb; exact absurd ⟨a, ha, b, hb, trivial⟩ H

theorem gap_eq_zero_of_refl (hc : ∀ w, c w w = 0) {A B : Set W} {b : W} (hA : b ∈ A)
    (hB : b ∈ B) : gap c A B = 0 :=
  nonpos_iff_eq_zero.mp ((gap_le hA hB).trans (hc b).le)

open Classical in
theorem rank_eq (h : Run W 1) :
    rank (law c) (reports ψ φ eψ eφ) h =
      c (h 0) (h 1) + (if h 0 ∈ ψ then 0 else eψ) + (if h 1 ∈ φ then 0 else eφ) := by
  have e1 : pen (reports ψ φ eψ eφ false) h = if h 0 ∈ ψ then 0 else eψ := rfl
  have e2 : pen (reports ψ φ eψ eφ true) h = if h 1 ∈ φ then 0 else eφ := rfl
  have e0 : stepCost (law c) h = c (h 0) (h 1) := by
    simp only [stepCost, law, Fin.sum_univ_one]; rfl
  rw [rank, Fintype.sum_bool, e0, e1, e2, add_assoc,
    add_comm (if h 1 ∈ φ then (0 : ℕ∞) else eφ)]

open Classical in
theorem rank_run2 (a b : W) :
    rank (law c) (reports ψ φ eψ eφ) (run2 a b) =
      c a b + (if a ∈ ψ then 0 else eψ) + (if b ∈ φ then 0 else eφ) :=
  rank_eq _

theorem violated_eq_empty_iff (h : Run W 1) :
    violated (reports ψ φ eψ eφ) h = ∅ ↔ h 0 ∈ ψ ∧ h 1 ∈ φ := by
  rw [A011.RankedRuns.violated_eq_empty_iff, Bool.forall_bool]
  simp only [reports]

/-- Lower bounds on the rank of any run, by which reports it falsifies. -/
theorem le_rank_of_both (h : Run W 1) (p : h 0 ∈ ψ) (q : h 1 ∈ φ) :
    gap c ψ φ ≤ rank (law c) (reports ψ φ eψ eφ) h := by
  rw [rank_eq]; simp only [p, q, if_true, add_zero]; exact gap_le p q

theorem le_rank_of_not_mem_left (h : Run W 1) (p : h 0 ∉ ψ) :
    eψ ≤ rank (law c) (reports ψ φ eψ eφ) h := by
  rw [rank_eq]; simp only [p, if_false]
  exact le_add_self.trans le_self_add

theorem le_rank_of_not_mem_right (h : Run W 1) (q : h 1 ∉ φ) :
    eφ ≤ rank (law c) (reports ψ φ eψ eφ) h := by
  rw [rank_eq]; simp only [q, if_false]
  exact le_add_self

/-- **The exact threshold.** "The subject changed" (no report declared false) is among the most
plausible explanations iff both reports are satisfiable and the cheapest reconciling change is no
dearer than each error explanation: rejecting `ψ` (cost `eψ` plus the cheapest run from outside
`ψ` into `φ`), rejecting `φ`, or rejecting both. -/
theorem changed_mostPlausible_iff :
    (∃ h, MostPlausible (law c) (reports ψ φ eψ eφ) h ∅) ↔
      (∃ a ∈ ψ, ∃ b ∈ φ, True) ∧ gap c ψ φ ≤ eψ + gap c ψᶜ φ ∧
        gap c ψ φ ≤ eφ + gap c ψ φᶜ ∧ gap c ψ φ ≤ eψ + eφ + gap c ψᶜ φᶜ := by
  classical
  simp only [mostPlausible_iff]
  constructor
  · rintro ⟨h, hv, hb⟩
    obtain ⟨p, q⟩ := (violated_eq_empty_iff h).mp hv.symm
    have hd : gap c ψ φ ≤ rank (law c) (reports ψ φ eψ eφ) h := le_rank_of_both h p q
    refine ⟨⟨_, p, _, q, trivial⟩, ?_, ?_, ?_⟩
    · rcases gap_cases (c := c) ψᶜ φ with htop | ⟨a, ha, b, hb', hab⟩
      · rw [htop]; simp
      · refine hd.trans ((hb (run2 a b)).trans (le_of_eq ?_))
        rw [rank_run2, ← hab]
        simp only [show a ∉ ψ from ha, hb', if_true, if_false, add_zero]
        exact add_comm _ _
    · rcases gap_cases (c := c) ψ φᶜ with htop | ⟨a, ha, b, hb', hab⟩
      · rw [htop]; simp
      · refine hd.trans ((hb (run2 a b)).trans (le_of_eq ?_))
        rw [rank_run2, ← hab]
        simp only [show b ∉ φ from hb', ha, if_true, if_false, add_zero]
        exact add_comm _ _
    · rcases gap_cases (c := c) ψᶜ φᶜ with htop | ⟨a, ha, b, hb', hab⟩
      · rw [htop]; simp
      · refine hd.trans ((hb (run2 a b)).trans (le_of_eq ?_))
        rw [rank_run2, ← hab]
        simp only [show b ∉ φ from hb', show a ∉ ψ from ha, if_false]
        rw [add_comm (c a b), add_assoc, add_comm (c a b), ← add_assoc]
  · rintro ⟨⟨a, ha, b, hb, -⟩, h1, h2, h3⟩
    obtain ⟨a', ha', b', hb', hab⟩ := gap_attained (c := c) ha hb
    refine ⟨run2 a' b', ((violated_eq_empty_iff _).mpr ⟨ha', hb'⟩).symm, fun h' => ?_⟩
    rw [rank_run2, if_pos ha', if_pos hb', add_zero, add_zero, hab, rank_eq]
    by_cases p : h' 0 ∈ ψ <;> by_cases q : h' 1 ∈ φ <;>
      simp only [p, q, if_true, if_false, add_zero]
    · exact gap_le p q
    · refine h2.trans ?_
      rw [add_comm]; gcongr; exact gap_le (A := ψ) (B := φᶜ) p q
    · refine h1.trans ?_
      rw [add_comm]; gcongr; exact gap_le (A := ψᶜ) (B := φ) p q
    · refine h3.trans ?_
      rw [add_comm (eψ + eφ), add_assoc]; gcongr; exact gap_le (A := ψᶜ) (B := φᶜ) p q

/-- **The threshold when staying is free and the reports conflict.** If `c w w = 0`, `ψ` and `φ`
are disjoint and both inhabited, "changed" is among the most plausible iff
`d ≤ min eψ eφ`. -/
theorem changed_mostPlausible_iff_of_refl (hc : ∀ w, c w w = 0) (hdis : Disjoint ψ φ)
    (hψ : ψ.Nonempty) (hφ : φ.Nonempty) :
    (∃ h, MostPlausible (law c) (reports ψ φ eψ eφ) h ∅) ↔ gap c ψ φ ≤ min eψ eφ := by
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨b, hb⟩ := hφ
  have g1 : gap c ψᶜ φ = 0 :=
    gap_eq_zero_of_refl hc (show b ∈ ψᶜ from Set.disjoint_right.mp hdis hb) hb
  have g2 : gap c ψ φᶜ = 0 :=
    gap_eq_zero_of_refl hc ha (show a ∈ φᶜ from Set.disjoint_left.mp hdis ha)
  rw [changed_mostPlausible_iff, g1, g2, add_zero, add_zero, le_min_iff]
  constructor
  · rintro ⟨-, h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨a, ha, b, hb, trivial⟩, h1, h2, h1.trans (le_self_add.trans le_self_add)⟩

/-- **"Changed" strictly better.** Under the same hypotheses, every most plausible explanation is
"changed" iff `d < min eψ eφ`. -/
theorem changed_unique_iff_of_refl (hc : ∀ w, c w w = 0) (hdis : Disjoint ψ φ)
    (hψ : ψ.Nonempty) (hφ : φ.Nonempty) :
    (∀ h F, MostPlausible (law c) (reports ψ φ eψ eφ) h F → F = ∅) ↔
      gap c ψ φ < min eψ eφ := by
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨b, hb⟩ := hφ
  have haφ : a ∉ φ := Set.disjoint_left.mp hdis ha
  have hbψ : b ∉ ψ := Set.disjoint_right.mp hdis hb
  constructor
  · intro H
    by_contra hlt
    rw [not_lt] at hlt
    rcases le_total eψ eφ with hle | hle
    · -- reject the earlier report: the run staying at `b`
      rw [min_eq_left hle] at hlt
      have hR : rank (law c) (reports ψ φ eψ eφ) (run2 b b) = eψ := by
        classical
        rw [rank_run2, hc, if_neg hbψ, if_pos hb]; simp
      have hbest : run2 b b ∈ best (law c) (reports ψ φ eψ eφ) := by
        intro h''
        rw [hR]
        by_cases p : h'' 0 ∈ ψ
        · by_cases q : h'' 1 ∈ φ
          · exact hlt.trans (le_rank_of_both h'' p q)
          · exact hle.trans (le_rank_of_not_mem_right h'' q)
        · exact le_rank_of_not_mem_left h'' p
      have := H _ _ (mostPlausible_iff.mpr ⟨rfl, hbest⟩)
      exact hbψ ((violated_eq_empty_iff _).mp this).1
    · rw [min_eq_right hle] at hlt
      have hR : rank (law c) (reports ψ φ eψ eφ) (run2 a a) = eφ := by
        classical
        rw [rank_run2, hc, if_pos ha, if_neg haφ]; simp
      have hbest : run2 a a ∈ best (law c) (reports ψ φ eψ eφ) := by
        intro h''
        rw [hR]
        by_cases p : h'' 0 ∈ ψ
        · by_cases q : h'' 1 ∈ φ
          · exact hlt.trans (le_rank_of_both h'' p q)
          · exact le_rank_of_not_mem_right h'' q
        · exact hle.trans (le_rank_of_not_mem_left h'' p)
      have := H _ _ (mostPlausible_iff.mpr ⟨rfl, hbest⟩)
      exact haφ ((violated_eq_empty_iff _).mp this).2
  · intro hlt h F hmp
    obtain ⟨rfl, hbest⟩ := mostPlausible_iff.mp hmp
    obtain ⟨a', ha', b', hb', hab⟩ := gap_attained (c := c) ha hb
    have hR : rank (law c) (reports ψ φ eψ eφ) (run2 a' b') = gap c ψ φ := by
      classical
      rw [rank_run2, if_pos ha', if_pos hb', add_zero, add_zero, hab]
    have hle := hbest (run2 a' b')
    rw [hR] at hle
    rw [violated_eq_empty_iff]
    constructor
    · by_contra p
      exact absurd ((le_rank_of_not_mem_left h p).trans hle) (not_le.mpr (hlt.trans_le
        (min_le_left _ _)))
    · by_contra q
      exact absurd ((le_rank_of_not_mem_right h q).trans hle) (not_le.mpr (hlt.trans_le
        (min_le_right _ _)))

/-- **Forbidden change forces error.** If no step from `ψ` into `φ` is allowed and some report is
fallible, "changed" is not among the most plausible. -/
theorem forbidden_change_forces_error (hc : ∀ w, c w w = 0) (hdis : Disjoint ψ φ)
    (hψ : ψ.Nonempty) (hφ : φ.Nonempty) (hforb : ∀ a ∈ ψ, ∀ b ∈ φ, c a b = ⊤)
    (hfin : min eψ eφ < ⊤) :
    ¬ ∃ h, MostPlausible (law c) (reports ψ φ eψ eφ) h ∅ := by
  rw [changed_mostPlausible_iff_of_refl hc hdis hψ hφ, gap_eq_top hforb]
  exact not_le.mpr hfin

/-- **Infallible reports force change.** If both reports are infallible and some reconciling change
is allowed, every most plausible explanation is "changed". -/
theorem infallible_forces_change (hc : ∀ w, c w w = 0) (hdis : Disjoint ψ φ)
    (hψ : ψ.Nonempty) (hφ : φ.Nonempty) (hψe : eψ = ⊤) (hφe : eφ = ⊤) (hd : gap c ψ φ < ⊤) :
    ∀ h F, MostPlausible (law c) (reports ψ φ eψ eφ) h F → F = ∅ := by
  rw [changed_unique_iff_of_refl hc hdis hψ hφ, hψe, hφe, min_self]
  exact hd

end A011.RankedRuns.TwoReport
