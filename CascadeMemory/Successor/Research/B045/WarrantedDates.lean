import Mathlib

/-!
# Warranted dates

At an inquiry stage the available record leaves a family `H` of compatible histories.
`C h t` says the condition holds at date `t` in history `h`.  The dates covered by a
warranted *yes* are `warranted H C = {t | ∀ h ∈ H, C h t}`.

This file proves the elementary structure of that set: antitonicity in the family
(so a fixed target date, once warranted under an accumulating record, stays warranted),
order-convexity from a block condition weaker than per-history convexity, the
initial-segment structure of horizons, the gap between pointwise and uniform
"time before failure", and a qualitative comparison of observations by the histories
they resolve.  Nothing here supplies probabilities or costs.
-/

namespace Research.B045.WarrantedDates

variable {Η T : Type*}

/-- Dates on which every history in `H` satisfies `C`. -/
def warranted (H : Set Η) (C : Η → T → Prop) : Set T := {t | ∀ h ∈ H, C h t}

theorem warranted_eq_biInter (H : Set Η) (C : Η → T → Prop) :
    warranted H C = ⋂ h ∈ H, {t | C h t} := by
  ext t; simp [warranted]

/-- Removing histories can only add warranted dates. -/
theorem warranted_anti {H H' : Set Η} (hH : H' ⊆ H) (C : Η → T → Prop) :
    warranted H C ⊆ warranted H' C :=
  fun _ ht h hh => ht h (hH hh)

/-- **Fixed target date.** If the family of compatible histories shrinks as inquiry proceeds
(nothing is forgotten and no law is withdrawn), a date once warranted stays warranted. -/
theorem warranted_persists {ι : Type*} [Preorder ι] (H : ι → Set Η) (hH : Antitone H)
    (C : Η → T → Prop) {s s' : ι} (hs : s ≤ s') {t : T} (ht : t ∈ warranted (H s) C) :
    t ∈ warranted (H s') C :=
  warranted_anti (hH hs) C ht

/-- **Diagonal, fixed family.** If the family does not change, waiting changes nothing:
the verdict about "now" at date `t` is just membership of `t` in one fixed set. -/
theorem diagonal_fixed (H : Set Η) (C : Η → T → Prop) (t : T) :
    (t ∈ warranted H C) ↔ ∀ h ∈ H, C h t := Iff.rfl

/-- If every history's acceptable dates are order-convex, so are the warranted dates. -/
theorem ordConnected_of_each [Preorder T] (H : Set Η) (C : Η → T → Prop)
    (hC : ∀ h ∈ H, ({t | C h t} : Set T).OrdConnected) :
    (warranted H C).OrdConnected :=
  ⟨fun _ ha _ hb _ ht h hh => (hC h hh).out (ha h hh) (hb h hh) ht⟩

/-- **Block condition.** Cover `H` by blocks (for instance, classes of histories that no
available observation separates).  If each block's warranted set is order-convex, so is
the warranted set of `H`.  Individual histories may have gaps. -/
theorem ordConnected_of_blocks [Preorder T] {ι : Type*} (B : ι → Set Η) (H : Set Η)
    (hsub : ∀ i, B i ⊆ H) (hcov : ∀ h ∈ H, ∃ i, h ∈ B i) (C : Η → T → Prop)
    (hB : ∀ i, (warranted (B i) C).OrdConnected) :
    (warranted H C).OrdConnected := by
  refine ⟨fun a ha b hb t ht h hh => ?_⟩
  obtain ⟨i, hi⟩ := hcov h hh
  exact (hB i).out (warranted_anti (hsub i) C ha) (warranted_anti (hsub i) C hb) ht h hi

/-- The block condition is strictly weaker: two histories, one with a gap, whose joint
warranted set is the single date `0`. -/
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

/-- Horizons `u` such that the whole stretch `[t₀, u]` is warranted. -/
def horizons [Preorder T] (W : Set T) (t₀ : T) : Set T := {u | Set.Icc t₀ u ⊆ W}

/-- Horizons form a lower set: an initial segment (possibly empty, possibly without a
greatest member). -/
theorem horizons_lower [Preorder T] (W : Set T) (t₀ : T) {u u' : T}
    (hu : u ∈ horizons W t₀) (h : u' ≤ u) : u' ∈ horizons W t₀ :=
  fun _ hx => hu ⟨hx.1, hx.2.trans h⟩

/-- **Pointwise time before failure, no common positive duration.**  History `n` is
acceptable exactly before `1/(n+1)`.  Each history is acceptable on a positive stretch
after `0`, but the warranted set is `(-∞, 0]`, so the only horizon from `0` is `0`. -/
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

/-- **Uniform decay needs a uniform initial bound.**  Each trajectory `x / 2ⁿ` tends to
`0`, but a single date after which every trajectory from `S` stays within `ε` exists
exactly when `S` is bounded. -/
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

`HK` is the family compatible with the retained reports, `HKr ⊇ HK` the family after
withdrawing one report `r`.  The dates on which `r` is indispensable are
`warranted HK C \ warranted HKr C`; they depend on `HKr`, which is not a function of `HK`. -/

/-- Dates on which the withdrawn report is indispensable for yes. -/
def needed (HK HKr : Set Η) (C : Η → T → Prop) : Set T := warranted HK C \ warranted HKr C

/-- **Learning retires grounds of verdicts already reached; it never conscripts them.**
Learning a fact `L` (intersecting both families with it): if a date was already warranted
before learning, and `r` is needed for it afterwards, then `r` was needed before. -/
theorem needed_after_learning (HK HKr L : Set Η) (C : Η → T → Prop) {t : T}
    (hbefore : t ∈ warranted HK C) (hafter : t ∈ needed (HK ∩ L) (HKr ∩ L) C) :
    t ∈ needed HK HKr C :=
  ⟨hbefore, fun h => hafter.2 (warranted_anti Set.inter_subset_left C h)⟩

/-- Dispensability at a warranted date survives learning. -/
theorem dispensable_persists (HK HKr L : Set Η) (C : Η → T → Prop) {t : T}
    (h : t ∈ warranted HKr C) : t ∈ warranted (HKr ∩ L) C ∧ t ∉ needed (HK ∩ L) (HKr ∩ L) C :=
  ⟨warranted_anti Set.inter_subset_left C h,
    fun hn => hn.2 (warranted_anti Set.inter_subset_left C h)⟩

/-! ## Exceeded, without a date -/

/-- Knowing *that* the limit was exceeded need not give a date at which it was: every
history exceeds somewhere, no date is an exceedance in every history. -/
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

/-- **Coarser observations resolve less.**  If `O'` is a function of `O` on `H`, every
history resolved by `O'` is resolved by `O`.  This comparison needs no costs or probabilities. -/
theorem resolvedBy_mono {α β : Type*} (H : Set Η) (O : Η → α) (O' : Η → β) (Q : Η → Prop)
    (hf : ∀ h₁ ∈ H, ∀ h₂ ∈ H, O h₁ = O h₂ → O' h₁ = O' h₂) :
    resolvedBy H O' Q ⊆ resolvedBy H O Q :=
  fun h ⟨hh, hres⟩ => ⟨hh, fun h' hh' he => hres h' hh' (hf h' hh' h hh he)⟩

/-- **A perfect reading of the quantity judged decides the question.** -/
theorem resolvedBy_of_factor {α : Type*} (H : Set Η) (v : Η → α) (P : α → Prop) :
    resolvedBy H v (fun h => P (v h)) = H := by
  ext h
  simp only [resolvedBy, Set.mem_setOf_eq, and_iff_left_iff_imp]
  intro _ h' _ he
  rw [he]

/-- An observation settles the question at every compatible history exactly when it
separates every pair of compatible histories that disagree on it. -/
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

end Research.B045.WarrantedDates
