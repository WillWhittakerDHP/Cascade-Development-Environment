import B050.Remedy

/-!
# B050 — readings that destroy an alternative

Minimal disturbance: a destruction map `D : ι → Set ι`; after reading test `i`, the tests in `D i`
are no longer accessible. The subject's case is unchanged, so `settles` is unchanged; only access
is lost. Under mutual destruction an advance report is no longer worth one reading.
-/

namespace B050.Remedy

variable {X Y ι O : Type}

/-- `σ` uses only accessible tests, at most `n` along any branch, where reading `i` removes the
tests `D i` from access for the rest of that branch. -/
def Strat.WithinD (D : ι → Set ι) : Set ι → Strat ι O Y → ℕ → Prop
  | _, .stop _, _ => True
  | _, .ask _ _, 0 => False
  | A, .ask i k, n + 1 => i ∈ A ∧ ∀ o, Strat.WithinD D (A \ D i) (k o) n

def SettleableD (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Prop :=
  ∃ σ : Strat ι O Y, σ.WithinD D A n ∧ settles R t σ Γ

def ReportSufficesD {β : Type} (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι) (A : Set ι)
    (n : ℕ) (Γ : Set X) (f : X → β) : Prop :=
  ∀ b, SettleableD R t D A n (fibre f Γ b)

/-! ## (a) No destruction is the undisturbed model -/

theorem withinD_empty_iff (A : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ), σ.WithinD (fun _ => ∅) A n ↔ σ.Within A n
  | .stop _, _ => by simp [Strat.WithinD, Strat.Within]
  | .ask _ _, 0 => by simp [Strat.WithinD, Strat.Within]
  | .ask i k, n + 1 => by
      simp only [Strat.WithinD, Strat.Within, Set.sdiff_empty]
      exact and_congr_right fun _ => forall_congr' fun o => withinD_empty_iff A (k o) n

theorem settleableD_empty_iff (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : SettleableD R t (fun _ => ∅) A n Γ ↔ Settleable R t A n Γ :=
  exists_congr fun σ => and_congr_left fun _ => withinD_empty_iff A σ n

/-! ## Basic facts -/

/-- `Within` is monotone in access. -/
theorem Strat.within_mono {A B : Set ι} (hAB : A ⊆ B) :
    ∀ (σ : Strat ι O Y) (n : ℕ), σ.Within A n → σ.Within B n
  | .stop _, _, _ => trivial
  | .ask _ _, 0, h => h
  | .ask _ k, n + 1, ⟨hi, hk⟩ => ⟨hAB hi, fun o => Strat.within_mono hAB (k o) n (hk o)⟩

/-- Disturbance only restricts: a disturbed-within strategy is within in the ordinary sense. -/
theorem Strat.within_of_withinD (D : ι → Set ι) :
    ∀ {A : Set ι} (σ : Strat ι O Y) (n : ℕ), σ.WithinD D A n → σ.Within A n
  | _, .stop _, _, _ => trivial
  | _, .ask _ _, 0, h => h
  | _, .ask _ k, n + 1, ⟨hi, hk⟩ =>
      ⟨hi, fun o => Strat.within_mono Set.sdiff_subset (k o) n
        (Strat.within_of_withinD D (k o) n (hk o))⟩

/-- `WithinD` is monotone in access. -/
theorem Strat.withinD_mono (D : ι → Set ι) :
    ∀ {A B : Set ι}, A ⊆ B → ∀ (σ : Strat ι O Y) (n : ℕ), σ.WithinD D A n → σ.WithinD D B n
  | _, _, _, .stop _, _, _ => trivial
  | _, _, _, .ask _ _, 0, h => h
  | _, _, hAB, .ask _ k, n + 1, ⟨hi, hk⟩ =>
      ⟨hAB hi, fun o => Strat.withinD_mono D (Set.sdiff_subset_sdiff_left hAB) (k o) n (hk o)⟩

/-- With at most one reading, disturbance is irrelevant. -/
theorem Strat.withinD_one_iff (D : ι → Set ι) (A : Set ι) (σ : Strat ι O Y) :
    σ.WithinD D A 1 ↔ σ.Within A 1 := by
  cases σ with
  | stop _ => simp [Strat.WithinD, Strat.Within]
  | ask i k =>
      simp only [Strat.WithinD, Strat.Within]
      refine and_congr_right fun _ => forall_congr' fun o => ?_
      cases k o <;> simp [Strat.WithinD, Strat.Within]

/-- Two cases that agree on every test in `A` and share no acceptable response defeat every
strategy within `A` (a relative form of `not_settles_of_inseparable`). -/
theorem not_settles_of_inseparable_within (R : X → Y → Prop) (t : ι → X → O) {A : Set ι}
    {a b : X} (hab : ∀ i ∈ A, t i a = t i b) (hR : ∀ y, ¬ (R a y ∧ R b y)) :
    ∀ (σ : Strat ι O Y) (n : ℕ) (Γ : Set X), σ.Within A n → a ∈ Γ → b ∈ Γ → ¬ settles R t σ Γ
  | .stop y, _, _, _, ha, hb, hs => hR y ⟨hs a ha, hs b hb⟩
  | .ask _ _, 0, _, hw, _, _, _ => hw
  | .ask i k, n + 1, Γ, ⟨hi, hk⟩, ha, hb, hs =>
      not_settles_of_inseparable_within R t hab hR (k (t i a)) n (cell t Γ i (t i a)) (hk _)
        (show a ∈ cell t Γ i (t i a) from ⟨ha, rfl⟩)
        (show b ∈ cell t Γ i (t i a) from ⟨hb, (hab i hi).symm⟩) (hs _)

/-! ## (d) The disturbed Bellman direction, and when a report is a reading -/

/-- **Disturbed Bellman (reading ⇐ continuation).** If `i` is accessible and each outcome cell of
reading `i` is settleable with the remaining access `A \ D i` and allowance `n`, then `Γ` is
settleable with access `A` and allowance `n + 1`. -/
theorem settleableD_succ_of_cells (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι)
    {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} (hi : i ∈ A)
    (h : ∀ o, SettleableD R t D (A \ D i) n (cell t Γ i o)) :
    SettleableD R t D A (n + 1) Γ := by
  choose k hk using h
  exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

/-- Conversely, a strategy that first reads `i` yields cells settleable within `A \ D i`. -/
theorem cells_of_settles_ask (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι)
    {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} {k : O → Strat ι O Y}
    (hw : (Strat.ask i k).WithinD D A (n + 1)) (hs : settles R t (.ask i k) Γ) :
    i ∈ A ∧ ∀ o, SettleableD R t D (A \ D i) n (cell t Γ i o) :=
  ⟨hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩

/-- **Reading ⇒ report.** A strategy that first reads `i` makes the advance report of `t i`
sufficient (with the full access `A`; disturbance only helps the report). -/
theorem reportSufficesD_of_settles_ask (R : X → Y → Prop) (t : ι → X → O) (D : ι → Set ι)
    {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} {k : O → Strat ι O Y}
    (hw : (Strat.ask i k).WithinD D A (n + 1)) (hs : settles R t (.ask i k) Γ) :
    ReportSufficesD R t D A n Γ (t i) := fun o =>
  ⟨k o, Strat.withinD_mono D Set.sdiff_subset (k o) n (hw.2 o), hs o⟩

/-- **Report ⇒ reading, when the reading destroys nothing accessible.** If `i ∈ A` and `D i` is
disjoint from `A`, a sufficient report of `t i` is worth one reading, as in
`report_test_worth_one_reading`. -/
theorem settleableD_succ_of_report_disjoint (R : X → Y → Prop) (t : ι → X → O)
    (D : ι → Set ι) {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} (hi : i ∈ A)
    (hD : Disjoint (D i) A) (h : ReportSufficesD R t D A n Γ (t i)) :
    SettleableD R t D (A \ D i) (n + 1) Γ ∧ SettleableD R t D A (n + 1) Γ := by
  have hA : A \ D i = A := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxD => Set.disjoint_left.mp hD hxD hx⟩⟩
  have : SettleableD R t D A (n + 1) Γ :=
    settleableD_succ_of_cells R t D hi fun o => by rw [hA]; exact h o
  exact ⟨by rw [hA]; exact this, this⟩

/-- **Report ⇒ reading, general form.** A report of `t i` is worth one reading as soon as each
of its fibres is settleable within the access that survives the reading, `A \ D i`. -/
theorem settleableD_succ_of_report_diff (R : X → Y → Prop) (t : ι → X → O)
    (D : ι → Set ι) {A : Set ι} {n : ℕ} {Γ : Set X} {i : ι} (hi : i ∈ A)
    (h : ReportSufficesD R t D (A \ D i) n Γ (t i)) :
    SettleableD R t D A (n + 1) Γ :=
  settleableD_succ_of_cells R t D hi h

/-! ## (b), (c) Parity under mutual destruction -/

namespace Parity

open B050.Remedy.Parity

/-- Reading either bit destroys access to the other. -/
def D (i : Bool) : Set Bool := {!i}

theorem D_readX : D readX = {readY} := rfl
theorem D_readY : D readY = {readX} := rfl

/-- (b) Under mutual destruction, parity is not settleable at any allowance, even with full
access. -/
theorem not_settleableD (n : ℕ) :
    ¬ SettleableD R t D Set.univ n (Set.univ : Set Case) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | stop p =>
      have h1 := hs (false, false) trivial; have h2 := hs (false, true) trivial
      simp [R] at h1 h2; simp_all
  | ask i k =>
      cases n with
      | zero => exact hw
      | succ m =>
          obtain ⟨-, hk⟩ := hw
          have hw' : (k false).Within (Set.univ \ D i) m :=
            Strat.within_of_withinD D (k false) m (hk false)
          cases i with
          | false =>
              refine not_settles_of_inseparable_within R t (a := (false, false))
                (b := (false, true)) ?_ ?_ (k false) m (cell t Set.univ false false) hw'
                ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
              · intro j hj
                have : j = false := by simpa [D] using hj
                subst this; rfl
              · intro y ⟨h1, h2⟩; simp [R] at h1 h2; simp_all
          | true =>
              refine not_settles_of_inseparable_within R t (a := (false, false))
                (b := (true, false)) ?_ ?_ (k false) m (cell t Set.univ true false) hw'
                ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
              · intro j hj
                have : j = true := by simpa [D] using hj
                subst this; rfl
              · intro y ⟨h1, h2⟩; simp [R] at h1 h2; simp_all

/-- (c) An advance report of `x` still lets one reading finish under the same destruction. -/
theorem reportX_sufficesD : ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readX) :=
  fun b => by
    obtain ⟨σ, hw, hs⟩ := reportX_suffices Set.univ trivial b
    exact ⟨σ, (Strat.withinD_one_iff D _ σ).mpr hw, hs⟩

/-- (c) An advance report of `y` still lets one reading finish under the same destruction. -/
theorem reportY_sufficesD : ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readY) :=
  fun b => by
    obtain ⟨σ, hw, hs⟩ := reportY_suffices Set.univ trivial b
    exact ⟨σ, (Strat.withinD_one_iff D _ σ).mpr hw, hs⟩

/-- **Under disturbance a report is not a reading.** The test `readX` is accessible and its
advance report suffices with one reading, yet no strategy (at any allowance, let alone `2`)
settles parity under mutual destruction; contrast `report_test_worth_one_reading`. -/
theorem report_not_worth_reading :
    readX ∈ (Set.univ : Set Bool) ∧
      ReportSufficesD R t D Set.univ 1 (Set.univ : Set Case) (t readX) ∧
      ¬ SettleableD R t D Set.univ (1 + 1) (Set.univ : Set Case) :=
  ⟨trivial, reportX_sufficesD, not_settleableD 2⟩

/-- The undisturbed analogue of `report_test_worth_one_reading` fails for `SettleableD`: there is
a problem, an accessible test and a sufficient report of it for which the reading does not
suffice. -/
theorem not_forall_report_worth_reading :
    ¬ ∀ (Γ : Set Case) (i : Bool) (A : Set Bool) (n : ℕ), i ∈ A →
      ReportSufficesD R t D A n Γ (t i) → SettleableD R t D A (n + 1) Γ :=
  fun h => not_settleableD 2 (h Set.univ readX Set.univ 1 trivial reportX_sufficesD)

/-- The destruction in the parity example meets the access, so
`settleableD_succ_of_report_disjoint` cannot apply: its disjointness hypothesis is needed. -/
theorem D_not_disjoint (i : Bool) : ¬ Disjoint (D i) Set.univ := by
  simp [D]

end Parity

end B050.Remedy
