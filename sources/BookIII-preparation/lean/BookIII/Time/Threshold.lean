import BookI.Families
import ASIDyn.Dynamics16.Math.Duration
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# BookIII.Time.Threshold — a threshold on a monotone piece: status from the endpoints, and what "crosses once" means

The draft's Proposition 19.1, checked, with its wording repaired.

Order-only part (any linearly ordered instants and levels).  For a level `ℓ` that is non-decreasing on
`[a, b]`, the question "is the level at least `θ` at instant `t`" over the family of instants of `[a, b]` is

* determined true  iff `θ ≤ ℓ a`            (`threshold_determined_true_iff`),
* determined false iff `ℓ b < θ`            (`threshold_determined_false_iff`),
* underdetermined  iff `ℓ a < θ ≤ ℓ b`      (`threshold_underdetermined_iff`),

so the status is a function of the two endpoint levels (`threshold_field_eq_of_endpoints`), and the instants at
which the answer is "yes" are closed upwards (`threshold_switches_once`): the ANSWER changes once.

"Crosses `θ` once" must not be read as "equals `θ` at exactly one instant".  A jump crosses with no instant of
equality (`jump_no_equality`); a plateau has many (`plateau_many_equalities`).  Exactly one instant of
equality needs two further premises, and has them as a theorem: strict monotonicity for "at most one"
(`at_most_one_equality`), continuity for "at least one" (`exists_equality_of_continuous`).

The endpoints do not say WHEN.  Over the non-increasing profiles on `[0, 2]` from level `10` to level `6`, the
time spent at level at least `8` takes every value in `[0, 2]` (`timeAbove_field_antitone`).
-/

set_option autoImplicit false

namespace Cascade.Time

open Cascade.Answer

/-! ## The status of a threshold on a monotone piece -/

section Order
variable {T L : Type} [LinearOrder T] [LinearOrder L]

/-- **The question**: at instant `t`, is the level at least `θ`? -/
def atLeastAt (ℓ : T → L) (θ : L) (t : T) : Bool := decide (θ ≤ ℓ t)

variable {ℓ : T → L} {a b : T} {θ : L}

theorem threshold_determined_true_iff (hab : a ≤ b) (hm : MonotoneOn ℓ (Set.Icc a b)) :
    Field.Determined (Set.Icc a b) (atLeastAt ℓ θ) true ↔ θ ≤ ℓ a := by
  constructor
  · intro h
    simpa [atLeastAt] using h.2 a (Set.left_mem_Icc.2 hab)
  · intro h
    refine ⟨⟨a, Set.left_mem_Icc.2 hab⟩, fun t ht => ?_⟩
    simpa [atLeastAt] using le_trans h (hm (Set.left_mem_Icc.2 hab) ht ht.1)

theorem threshold_determined_false_iff (hab : a ≤ b) (hm : MonotoneOn ℓ (Set.Icc a b)) :
    Field.Determined (Set.Icc a b) (atLeastAt ℓ θ) false ↔ ℓ b < θ := by
  constructor
  · intro h
    simpa [atLeastAt] using h.2 b (Set.right_mem_Icc.2 hab)
  · intro h
    refine ⟨⟨a, Set.left_mem_Icc.2 hab⟩, fun t ht => ?_⟩
    simpa [atLeastAt] using lt_of_le_of_lt (hm ht (Set.right_mem_Icc.2 hab) ht.2) h

theorem threshold_underdetermined_iff (hab : a ≤ b) (hm : MonotoneOn ℓ (Set.Icc a b)) :
    Field.Underdetermined (Set.Icc a b) (atLeastAt ℓ θ) ↔ ℓ a < θ ∧ θ ≤ ℓ b := by
  constructor
  · intro h
    by_contra hn
    rcases not_and_or.1 hn with h1 | h1
    · exact Field.determined_not_underdetermined
        ((threshold_determined_true_iff hab hm).2 (not_lt.1 h1)) h
    · exact Field.determined_not_underdetermined
        ((threshold_determined_false_iff hab hm).2 (not_le.1 h1)) h
  · rintro ⟨h1, h2⟩
    refine ⟨b, Set.right_mem_Icc.2 hab, a, Set.left_mem_Icc.2 hab, ?_⟩
    simp [atLeastAt, h2, not_le.2 h1]

/-- **The status is a function of the two endpoint levels.**  Two non-decreasing levels with the same levels
at `a` and at `b` have the same answer field for every threshold. -/
theorem threshold_field_eq_of_endpoints {ℓ' : T → L} (hab : a ≤ b) (hm : MonotoneOn ℓ (Set.Icc a b))
    (hm' : MonotoneOn ℓ' (Set.Icc a b)) (ha : ℓ a = ℓ' a) (hb : ℓ b = ℓ' b) (θ : L) :
    Field (Set.Icc a b) (atLeastAt ℓ θ) = Field (Set.Icc a b) (atLeastAt ℓ' θ) := by
  rcases le_or_gt θ (ℓ a) with h1 | h1
  · rw [Field.determined_iff.1 ((threshold_determined_true_iff hab hm).2 h1),
      Field.determined_iff.1 ((threshold_determined_true_iff hab hm').2 (ha ▸ h1))]
  · rcases le_or_gt θ (ℓ b) with h2 | h2
    · have u := (threshold_underdetermined_iff hab hm).2 ⟨h1, h2⟩
      have u' := (threshold_underdetermined_iff hab hm').2 ⟨ha ▸ h1, hb ▸ h2⟩
      have full : ∀ {q : T → Bool}, Field.Underdetermined (Set.Icc a b) q → Field (Set.Icc a b) q = Set.univ := by
        rintro q ⟨t₁, h₁, t₂, h₂, hne⟩
        ext v
        simp only [Set.mem_univ, iff_true]
        by_cases e : q t₁ = v
        · exact ⟨t₁, h₁, e⟩
        · refine ⟨t₂, h₂, ?_⟩
          cases hq1 : q t₁ <;> cases hq2 : q t₂ <;> cases v <;> simp_all
      rw [full u, full u']
    · rw [Field.determined_iff.1 ((threshold_determined_false_iff hab hm).2 h2),
        Field.determined_iff.1 ((threshold_determined_false_iff hab hm').2 (hb ▸ h2))]

/-- **The answer changes once**: on a non-decreasing piece the instants at which the level is at least `θ` are
closed upwards. -/
theorem threshold_switches_once (hm : MonotoneOn ℓ (Set.Icc a b)) {t t' : T} (ht : t ∈ Set.Icc a b)
    (ht' : t' ∈ Set.Icc a b) (htt : t ≤ t') (h : atLeastAt ℓ θ t = true) : atLeastAt ℓ θ t' = true := by
  simp only [atLeastAt, decide_eq_true_eq] at h ⊢
  exact le_trans h (hm ht ht' htt)

/-- **At most one instant of equality**, when the level is strictly increasing. -/
theorem at_most_one_equality (hs : StrictMonoOn ℓ (Set.Icc a b)) {t t' : T} (ht : t ∈ Set.Icc a b)
    (ht' : t' ∈ Set.Icc a b) (e : ℓ t = θ) (e' : ℓ t' = θ) : t = t' :=
  hs.injOn ht ht' (e.trans e'.symm)

end Order

/-! ## A jump and a plateau -/

/-- A level that jumps from `0` to `10` at time `1`. -/
def jump (t : ℚ) : ℚ := if t < 1 then 0 else 10

/-- **A jump crosses the threshold with no instant of equality.**  The level is non-decreasing on `[0, 2]`,
the threshold `5` is underdetermined over the piece, and the level is never `5`. -/
theorem jump_no_equality :
    MonotoneOn jump (Set.Icc 0 2) ∧ Field.Underdetermined (Set.Icc (0 : ℚ) 2) (atLeastAt jump 5) ∧
      ∀ t, jump t ≠ 5 := by
  have hm : MonotoneOn jump (Set.Icc 0 2) := by
    intro s _ t _ hst
    by_cases h1 : s < 1
    · by_cases h2 : t < 1 <;> norm_num [jump, h1, h2]
    · have h2 : ¬ t < 1 := fun h => h1 (lt_of_le_of_lt hst h)
      norm_num [jump, h1, h2]
  refine ⟨hm, (threshold_underdetermined_iff (by norm_num) hm).2 ⟨by norm_num [jump], by norm_num [jump]⟩, fun t => ?_⟩
  unfold jump
  split_ifs <;> norm_num

/-- A level that rises to `1` at time `1` and stays there. -/
def plateau (t : ℚ) : ℚ := min t 1

/-- **A plateau crosses the threshold at many instants of equality.**  The level is non-decreasing on `[0, 2]`,
the threshold `1` is underdetermined over the piece, and the level equals `1` at every instant of `[1, 2]`. -/
theorem plateau_many_equalities :
    MonotoneOn plateau (Set.Icc 0 2) ∧ Field.Underdetermined (Set.Icc (0 : ℚ) 2) (atLeastAt plateau 1) ∧
      (∀ t, 1 ≤ t → plateau t = 1) ∧ plateau 1 = 1 ∧ plateau 2 = 1 := by
  have hm : MonotoneOn plateau (Set.Icc 0 2) := fun s _ t _ hst => min_le_min hst le_rfl
  refine ⟨hm, (threshold_underdetermined_iff (by norm_num) hm).2 ⟨by norm_num [plateau], by norm_num [plateau]⟩,
    fun t ht => min_eq_right ht, by norm_num [plateau], by norm_num [plateau]⟩

/-! ## Real time: continuity gives an instant of equality -/

/-- **At least one instant of equality**, when the level is continuous on the piece and the threshold lies
between the endpoint levels. -/
theorem exists_equality_of_continuous {ℓ : ℝ → ℝ} {a b θ : ℝ} (hab : a ≤ b) (hc : ContinuousOn ℓ (Set.Icc a b))
    (h1 : ℓ a ≤ θ) (h2 : θ ≤ ℓ b) : ∃ t ∈ Set.Icc a b, ℓ t = θ :=
  intermediate_value_Icc hab hc ⟨h1, h2⟩

/-- **Exactly one instant of equality** needs both: a continuous, strictly increasing level whose endpoint
levels bracket the threshold equals it at exactly one instant of the piece. -/
theorem existsUnique_equality {ℓ : ℝ → ℝ} {a b θ : ℝ} (hab : a ≤ b) (hc : ContinuousOn ℓ (Set.Icc a b))
    (hs : StrictMonoOn ℓ (Set.Icc a b)) (h1 : ℓ a ≤ θ) (h2 : θ ≤ ℓ b) : ∃! t, t ∈ Set.Icc a b ∧ ℓ t = θ := by
  obtain ⟨t, ht, e⟩ := exists_equality_of_continuous hab hc h1 h2
  exact ⟨t, ⟨ht, e⟩, fun t' ⟨ht', e'⟩ => at_most_one_equality hs ht' ht e' e⟩

/-! ## The endpoints do not say when -/

open ASIMath.Duration

/-- The non-increasing profiles on `[0, 2]` from level `10` to level `6`. -/
def fallFamily : Set (ℝ → ℝ) := {ℓ | AntitoneOn ℓ (Set.Icc 0 2) ∧ ℓ 0 = 10 ∧ ℓ 2 = 6}

/-- The time spent at level at least `8` over `[0, 2]`. -/
noncomputable def timeAbove (ℓ : ℝ → ℝ) : ℝ := dur {t | 8 ≤ ℓ t} 0 2

/-- The profile that stays at `10` until `τ` and is at `6` from then on. -/
noncomputable def dropAt (τ : ℝ) (t : ℝ) : ℝ := if t < τ ∨ t ≤ 0 then 10 else 6

theorem dropAt_mem {τ : ℝ} (hτ2 : τ ≤ 2) : dropAt τ ∈ fallFamily := by
  refine ⟨fun s _ t _ hst => ?_, by simp [dropAt], by
    have : ¬ ((2 : ℝ) < τ ∨ (2 : ℝ) ≤ 0) := by rintro (h | h) <;> linarith
    simp [dropAt, this]⟩
  by_cases hs : s < τ ∨ s ≤ 0
  · by_cases ht : t < τ ∨ t ≤ 0 <;> norm_num [dropAt, hs, ht]
  · have ht : ¬ (t < τ ∨ t ≤ 0) := fun h =>
      hs (h.elim (fun h => Or.inl (lt_of_le_of_lt hst h)) (fun h => Or.inr (le_trans hst h)))
    norm_num [dropAt, hs, ht]

theorem dropAt_dur {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) : Dur {t | 8 ≤ dropAt τ t} 0 2 τ := by
  have p₁ : Dur {t | 8 ≤ dropAt τ t} 0 τ (τ - 0) := Dur.full hτ0 fun t _ h2 => by
    show (8 : ℝ) ≤ dropAt τ t
    norm_num [dropAt, h2]
  have p₂ : Dur {t | 8 ≤ dropAt τ t} τ 2 0 := Dur.empty hτ2 fun t h1 _ ht => by
    have hn : ¬ (t < τ ∨ t ≤ 0) := by rintro (h | h) <;> linarith
    have : (8 : ℝ) ≤ dropAt τ t := ht
    simp [dropAt, hn] at this
    norm_num at this
  exact (Dur.cat p₁ p₂).of_eq (by ring)

/-- **The endpoints of a monotone piece leave the time above the threshold completely open.**  Over the
non-increasing profiles on `[0, 2]` from level `10` to level `6`, the time spent at level at least `8` takes
every value from `0` to `2`.  (A rate bound that the endpoints attain collapses this field to one value:
`Cascade.Time.timeAbove_field_rate`.) -/
theorem timeAbove_field_antitone : Field fallFamily timeAbove = Set.Icc 0 2 := by
  ext τ
  constructor
  · rintro ⟨ℓ, -, rfl⟩
    unfold timeAbove dur
    split_ifs with h
    · exact ⟨h.choose_spec.nonneg, by linarith [h.choose_spec.le_span]⟩
    · exact ⟨le_rfl, by norm_num⟩
  · rintro ⟨h0, h2⟩
    exact ⟨dropAt τ, dropAt_mem h2, dur_eq (dropAt_dur h0 h2)⟩

end Cascade.Time
