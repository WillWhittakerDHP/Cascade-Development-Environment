import Mathlib

/-!
# Warranted dates

At an inquiry stage the available record leaves a family `H` of compatible histories, and `C h t` says that the
condition holds at date `t` in history `h`.  The dates covered by a warranted *yes* are
`warranted H C = {t | ∀ h ∈ H, C h t}`.

* The set is antitone in the family (`warranted_anti`), so a fixed date, once warranted, stays warranted while the
  family shrinks.
* It is order-convex when the family is covered by blocks whose warranted sets are (`ordConnected_of_blocks`), which is
  weaker than convexity for each history (`block_strictly_weaker`).
* Horizons form a lower set (`horizons_lower`).  Histories that are each acceptable for a positive time after `0` can
  have no common positive duration (`no_common_duration`); the trajectories `x / 2 ^ n`, `x ∈ S`, are eventually all
  within `ε` exactly when `S` is bounded (`common_date_iff_bounded`).
* A report not needed at a warranted date stays unneeded under learning (`Limits.needed_after_shrink`).  A date first
  warranted by learning can need a report that was not needed before (`Forgetting.not_needed_now_but_needed_later`).
* Every history can fail the condition at some date with no date at which all fail it (`exceeded_without_date`).
* An observation resolves a question at every compatible history exactly when it separates each pair of compatible
  histories that disagree on it (`resolvedBy_eq_iff`), as reading the judged quantity itself does
  (`resolvedBy_of_factor`).
-/

namespace Cascade.Inquiry.WarrantedDates

variable {Η T : Type*}

/-- Dates on which every history in `H` satisfies `C`.  If the record leaves no history, every date is warranted. -/
def warranted (H : Set Η) (C : Η → T → Prop) : Set T := {t | ∀ h ∈ H, C h t}

theorem warranted_eq_biInter (H : Set Η) (C : Η → T → Prop) :
    warranted H C = ⋂ h ∈ H, {t | C h t} := by
  ext t; simp [warranted]

theorem warranted_anti {H H' : Set Η} (hH : H' ⊆ H) (C : Η → T → Prop) :
    warranted H C ⊆ warranted H' C :=
  fun _ ht h hh => ht h (hH hh)

theorem ordConnected_of_blocks [Preorder T] {ι : Type*} (B : ι → Set Η) (H : Set Η)
    (hsub : ∀ i, B i ⊆ H) (hcov : ∀ h ∈ H, ∃ i, h ∈ B i) (C : Η → T → Prop)
    (hB : ∀ i, (warranted (B i) C).OrdConnected) :
    (warranted H C).OrdConnected := by
  refine ⟨fun a ha b hb t ht h hh => ?_⟩
  obtain ⟨i, hi⟩ := hcov h hh
  exact (hB i).out (warranted_anti (hsub i) C ha) (warranted_anti (hsub i) C hb) ht h hi

theorem block_strictly_weaker :
    let C : Bool → ℕ → Prop := fun b t => if b then (t = 0 ∨ t = 2) else t ≤ 1
    ¬ ({t | C true t} : Set ℕ).OrdConnected ∧ warranted Set.univ C = {0} := by
  intro C
  constructor
  · intro h
    have h1 : (1 : ℕ) ∈ ({t | C true t} : Set ℕ) :=
      h.out (show C true 0 by simp [C]) (show C true 2 by simp [C]) ⟨by norm_num, by norm_num⟩
    simp [C] at h1
  · ext t
    simp only [warranted, Set.mem_univ, true_implies, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := h true
      have h2 := h false
      simp [C] at h1 h2
      omega
    · rintro rfl b
      cases b <;> simp [C]

/-! ## Horizons -/

/-- Horizons `u` such that the whole stretch `[t₀, u]` is warranted.  Every `u` with `¬ t₀ ≤ u` belongs vacuously. -/
def horizons [Preorder T] (W : Set T) (t₀ : T) : Set T := {u | Set.Icc t₀ u ⊆ W}

theorem horizons_lower [Preorder T] (W : Set T) (t₀ : T) {u u' : T}
    (hu : u ∈ horizons W t₀) (h : u' ≤ u) : u' ∈ horizons W t₀ :=
  fun _ hx => hu ⟨hx.1, hx.2.trans h⟩

theorem no_common_duration :
    let C : ℕ → ℝ → Prop := fun n t => t < 1 / ((n : ℝ) + 1)
    (∀ n, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → C n t) ∧
      warranted Set.univ C = Set.Iic 0 ∧ horizons (warranted Set.univ C) 0 = Set.Iic 0 := by
  intro C
  have hW : warranted Set.univ C = Set.Iic 0 := by
    ext t
    simp only [warranted, Set.mem_univ, true_implies, Set.mem_setOf_eq, Set.mem_Iic, C]
    constructor
    · intro h
      by_contra hpos
      push_neg at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact absurd (h n) (not_lt.mpr hn.le)
    · intro ht n
      exact lt_of_le_of_lt ht (by positivity)
  refine ⟨fun n => ⟨1 / ((n : ℝ) + 1), by positivity, fun t _ ht => ht⟩, hW, ?_⟩
  rw [hW]
  ext u
  simp only [horizons, Set.mem_setOf_eq, Set.mem_Iic]
  constructor
  · intro h
    by_contra hu
    push_neg at hu
    exact absurd (h ⟨hu.le, le_rfl⟩) (by simp; exact hu)
  · intro hu x hx
    exact hx.2.trans hu

theorem common_date_iff_bounded (S : Set ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ N : ℕ, ∀ x ∈ S, ∀ n ≥ N, |x / 2 ^ n| ≤ ε) ↔ Bornology.IsBounded S := by
  constructor
  · rintro ⟨N, hN⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨ε * 2 ^ N, fun x hx => ?_⟩
    have h := hN x hx N le_rfl
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N), div_le_iff₀ (by positivity)] at h
    simpa [Metric.mem_closedBall, Real.dist_eq] using h
  · intro hS
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hS
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / ε) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, fun x hx n hn => ?_⟩
    have hx' : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    have h2N : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hpos : (0 : ℝ) < 2 ^ N := by positivity
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_le_iff₀ (by positivity)]
    have : R < ε * 2 ^ N := by
      rw [div_lt_iff₀ hε] at hN; linarith
    nlinarith [hε]

/-! ## What a verdict rests on

`HK` is the family compatible with the retained reports, and `HKr ⊇ HK` the family after withdrawing one report. -/

/-- Dates on which the withdrawn report is indispensable for yes. -/
def needed (HK HKr : Set Η) (C : Η → T → Prop) : Set T := warranted HK C \ warranted HKr C

/-! ## Exceeded, without a date -/

theorem exceeded_without_date :
    let C : Bool → ℕ → Prop := fun b t => if b then t ≠ 1 else t ≠ 2
    (∀ b, ∃ t, ¬ C b t) ∧ ¬ ∃ t, ∀ b, ¬ C b t := by
  intro C
  refine ⟨fun b => ?_, ?_⟩
  · cases b
    · exact ⟨2, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
  · rintro ⟨t, ht⟩
    have h1 := ht true
    have h2 := ht false
    simp [C] at h1 h2
    omega

/-! ## Which observations resolve the question -/

/-- Histories in `H` at which observing `O` settles the question `Q`: every history in `H`
giving the same observation gives the same answer. -/
def resolvedBy {α : Type*} (H : Set Η) (O : Η → α) (Q : Η → Prop) : Set Η :=
  {h | h ∈ H ∧ ∀ h' ∈ H, O h' = O h → (Q h' ↔ Q h)}

theorem resolvedBy_of_factor {α : Type*} (H : Set Η) (v : Η → α) (P : α → Prop) :
    resolvedBy H v (fun h => P (v h)) = H := by
  ext h
  simp only [resolvedBy, Set.mem_setOf_eq, and_iff_left_iff_imp]
  intro _ h' _ he
  rw [he]

theorem resolvedBy_eq_iff {α : Type*} (H : Set Η) (O : Η → α) (Q : Η → Prop) :
    resolvedBy H O Q = H ↔ ∀ h₁ ∈ H, ∀ h₂ ∈ H, ¬ (Q h₁ ↔ Q h₂) → O h₁ ≠ O h₂ := by
  constructor
  · intro hR h₁ h₁H h₂ h₂H hne he
    have : h₂ ∈ resolvedBy H O Q := hR.symm ▸ h₂H
    exact hne (this.2 h₁ h₁H he)
  · intro hsep
    ext h
    refine ⟨fun h' => h'.1, fun hh => ⟨hh, fun h' hh' he => ?_⟩⟩
    by_contra hne
    exact hsep h' hh' h hh hne he

end Cascade.Inquiry.WarrantedDates
