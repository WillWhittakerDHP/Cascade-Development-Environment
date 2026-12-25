import Cascade.Answer.Field
import Cascade.Sufficiency
import Mathlib.Tactic

/-!
# Clocks: which temporal claims a clock can settle

A clock is known only up to a set `G` of admissible re-gradings of its readings.  A temporal claim that is invariant
under `G` is settled by the readings (`invariant_imp_settled`), and if `G` contains the identity only such claims are
(`settled_iff_invariant`).  Without the identity this fails: a clock known to run exactly one unit ahead settles dates
(`Counterexamples.date_settled_ahead`), which are not invariant (`Counterexamples.date_not_invariant_ahead`).

* The identity alone, a calibrated common clock, settles every claim.
* Translations, an unknown origin, settle delays (`delay_invariant`) and, unless the group is trivial, no dates
  (`date_not_invariant`).
* Increasing affine maps, an unknown origin and rate, settle ratios of durations (`ratio_invariant`) and no delays
  (`delay_not_affine_invariant`).
* Strictly increasing bijections, the order of readings alone, settle before and after (`before_invariant`), and on an
  ordered field no ratios (`ratio_not_order_invariant`) and, the increasing affine maps being among them, no delays.

Each of the last three sets contains the identity (`refl_mem_translations`, `refl_mem_affine`, `refl_mem_orderOnly`) and
is closed under composing one re-grading with the inverse of another (`translations_closed`, `affine_closed`,
`orderOnly_closed`).

Two clocks: the second agrees with the first within `ε ≥ 0`, and the occurrences are read at `r₁` on the first and at
`r₂` on the second.  Whether the first occurrence came before the second is settled exactly when `r₂ - r₁ > ε` or
`r₂ - r₁ ≤ -ε`; between those both answers survive (`cross_clock_before_field`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Clocks

open Cascade.Answer Cascade.Sufficiency

variable {E T A : Type}

/-- A situation of a clocked inquiry: the true times of the occurrences `E`, and the unknown re-grading
`g ∈ G` that the clock applies to them.  One re-grading is common to all occurrences, it is read exactly, and the true
times are unconstrained. -/
def cases (G : Set (T ≃ T)) : Set ((E → T) × (T ≃ T)) := {p | p.2 ∈ G}

/-- What the clock shows. -/
def reading (p : (E → T) × (T ≃ T)) : E → T := p.2 ∘ p.1

/-- The claim `Q` about true times is invariant under the admissible re-gradings. -/
def Invariant (G : Set (T ≃ T)) (Q : (E → T) → A) : Prop := ∀ t, ∀ g ∈ G, Q (g ∘ t) = Q t

theorem invariant_imp_settled (G : Set (T ≃ T)) (Q : (E → T) → A) (hinv : Invariant G Q) :
    ∃ Q' : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading Q' :=
  ⟨Q, fun p hp => (hinv p.1 p.2 hp).symm⟩

theorem settled_iff_invariant (G : Set (T ≃ T)) (h1 : Equiv.refl T ∈ G) (Q : (E → T) → A) :
    (∃ Q' : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading Q') ↔ Invariant G Q := by
  constructor
  · rintro ⟨Q', hQ⟩ t g hg
    have e1 := hQ (t, g) hg
    have e2 := hQ (g ∘ t, Equiv.refl T) h1
    simp only [reading] at e1 e2
    rw [e2, e1]; rfl
  · exact invariant_imp_settled G Q

/-! ## Translations, affine maps and order -/

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Unknown origin: translations. -/
def translations [Add T] : Set (T ≃ T) := {g | ∃ c, ∀ x, g x = x + c}

/-- Unknown origin and rate: increasing affine maps. -/
def affine : Set (K ≃ K) := {g | ∃ a b, 0 < a ∧ ∀ x, g x = a * x + b}

/-- Only order: strictly increasing bijections. -/
def orderOnly [Preorder T] : Set (T ≃ T) := {g | StrictMono g}

theorem translations_closed [AddCommGroup T] : ∀ g ∈ translations (T := T), ∀ g' ∈ translations,
    g.trans g'.symm ∈ translations := by
  rintro g ⟨c, hc⟩ g' ⟨c', hc'⟩
  refine ⟨c - c', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  have : g'.symm (g x) = g x - c' := by
    apply g'.injective; rw [Equiv.apply_symm_apply, hc']; abel
  rw [this, hc]; abel

theorem affine_closed : ∀ g ∈ affine (K := K), ∀ g' ∈ affine, g.trans g'.symm ∈ affine := by
  rintro g ⟨a, b, ha, hg⟩ g' ⟨a', b', ha', hg'⟩
  refine ⟨a / a', (b - b') / a', div_pos ha ha', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  have : g'.symm (g x) = (g x - b') / a' := by
    apply g'.injective; rw [Equiv.apply_symm_apply, hg']; field_simp; ring
  rw [this, hg]; field_simp; ring

theorem orderOnly_closed [LinearOrder T] : ∀ g ∈ orderOnly (T := T), ∀ g' ∈ orderOnly, g.trans g'.symm ∈ orderOnly := by
  intro g hg g' hg' x y hxy
  simp only [Equiv.trans_apply]
  have h := hg hxy
  by_contra hle
  push Not at hle
  have := hg'.monotone hle
  simp only [Equiv.apply_symm_apply] at this
  exact absurd h (not_lt.2 this)

theorem refl_mem_translations [AddCommGroup T] : Equiv.refl T ∈ translations := ⟨0, fun x => by simp⟩
theorem refl_mem_affine : Equiv.refl K ∈ affine := ⟨1, 0, one_pos, fun x => by simp⟩
theorem refl_mem_orderOnly [Preorder T] : Equiv.refl T ∈ orderOnly := strictMono_id

/-- Translation by `c`. -/
def shift [AddCommGroup T] (c : T) : T ≃ T := ⟨fun x => x + c, fun x => x - c, fun x => by simp, fun x => by simp⟩

/-- Scaling by `2`. -/
noncomputable def double : K ≃ K := ⟨fun x => 2 * x, fun x => x / 2, fun x => by simp, fun x => by field_simp⟩

/-- A kinked re-grading: identity on the negatives, doubling on the positives.  Strictly increasing,
not affine. -/
noncomputable def kink : K ≃ K where
  toFun x := if x ≤ 0 then x else 2 * x
  invFun x := if x ≤ 0 then x else x / 2
  left_inv x := by
    by_cases h : x ≤ 0
    · simp [h]
    · have : ¬ 2 * x ≤ 0 := by linarith
      simp [h, this]
  right_inv x := by
    by_cases h : x ≤ 0
    · simp [h]
    · have : ¬ x / 2 ≤ 0 := by
        push Not at h ⊢; positivity
      simp [h, this]; ring

theorem kink_strictMono : StrictMono (kink (K := K)) := by
  intro x y hxy
  show (if x ≤ 0 then x else 2 * x) < (if y ≤ 0 then y else 2 * y)
  split_ifs <;> linarith

/-- Three occurrences to be dated. -/
abbrev E3 := Fin 3

/-- The delay from occurrence `0` to occurrence `1`. -/
def delay [Sub T] (t : E3 → T) : T := t 1 - t 0

/-- The date of occurrence `0`. -/
def date (t : E3 → T) : T := t 0

/-- The ratio of the second interval to the first, by Lean's total division: it is `0` when `t 1 = t 0`. -/
noncomputable def ratio (t : E3 → K) : K := (t 2 - t 1) / (t 1 - t 0)

/-- Did occurrence `0` precede occurrence `1`? -/
noncomputable def before [LinearOrder T] (t : E3 → T) : Bool := decide (t 0 < t 1)

theorem delay_invariant [AddCommGroup T] : Invariant translations (delay (T := T)) := by
  rintro t g ⟨c, hc⟩
  simp only [delay, Function.comp, hc]; abel

theorem date_not_invariant [AddCommGroup T] [Nontrivial T] : ¬ Invariant translations (date (T := T)) := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (0 : T)
  have := h (fun _ => 0) (shift c) ⟨c, fun x => rfl⟩
  simp [date, shift, hc] at this

omit [IsStrictOrderedRing K] in
theorem ratio_invariant : Invariant affine (ratio (K := K)) := by
  rintro t g ⟨a, b, ha, hg⟩
  simp only [ratio, Function.comp, hg]
  by_cases h : t 1 - t 0 = 0
  · have h' : a * t 1 + b - (a * t 0 + b) = 0 := by
      have : a * t 1 + b - (a * t 0 + b) = a * (t 1 - t 0) := by ring
      rw [this, h, mul_zero]
    rw [h, h', div_zero, div_zero]
  · have : a * t 1 + b - (a * t 0 + b) = a * (t 1 - t 0) := by ring
    rw [this, show a * t 2 + b - (a * t 1 + b) = a * (t 2 - t 1) by ring, mul_div_mul_left _ _ ha.ne']

theorem delay_not_affine_invariant : ¬ Invariant affine (delay (T := K)) := by
  intro h
  have := h (fun i => ((i : ℕ) : K)) double ⟨2, 0, two_pos, fun x => by simp [double]⟩
  simp [delay, double] at this

theorem before_invariant [LinearOrder T] : Invariant orderOnly (before (T := T)) := by
  intro t g hg
  simp only [before, Function.comp_apply, decide_eq_decide]
  exact hg.lt_iff_lt

theorem ratio_not_order_invariant : ¬ Invariant orderOnly (ratio (K := K)) := by
  intro h
  have := h (fun i => ((i : ℕ) : K) - 1) kink kink_strictMono
  simp only [ratio, Function.comp, kink, Equiv.coe_fn_mk] at this
  norm_num at this

/-! ## Two clocks agreeing within a tolerance -/

variable [AddCommGroup T] [LinearOrder T]

/-- With readings `r₁` (exact clock) and `r₂` (a clock agreeing within `ε`), the cases are the unknown
offsets `δ`, `|δ| ≤ ε`; the second occurrence was truly at `r₂ - δ`. -/
def offsets (ε : T) : Set T := {δ | |δ| ≤ ε}

/-- Did the first occurrence precede the second? -/
noncomputable def crossBefore (r₁ r₂ : T) (δ : T) : Bool := decide (r₁ < r₂ - δ)

theorem cross_clock_before_field [IsOrderedAddMonoid T] (ε r₁ r₂ : T) (hε : 0 ≤ ε) :
    (r₁ + ε < r₂ → Field (offsets ε) (crossBefore r₁ r₂) = {true}) ∧
    (r₂ + ε ≤ r₁ → Field (offsets ε) (crossBefore r₁ r₂) = {false}) ∧
    (r₂ - ε ≤ r₁ → r₁ < r₂ + ε → Field (offsets ε) (crossBefore r₁ r₂) = {true, false}) := by
  have h0 : (0 : T) ∈ offsets ε := by simp [offsets, hε]
  have bound : ∀ δ ∈ offsets ε, -ε ≤ δ ∧ δ ≤ ε := fun δ hδ => abs_le.1 hδ
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have key : ∀ δ ∈ offsets ε, crossBefore r₁ r₂ δ = true := fun δ hδ =>
      decide_eq_true (lt_sub_iff_add_lt.2 ((add_le_add_right (bound δ hδ).2 r₁).trans_lt h))
    exact Set.Subset.antisymm (Set.image_subset_iff.2 key) (Set.singleton_subset_iff.2 ⟨0, h0, key 0 h0⟩)
  · have key : ∀ δ ∈ offsets ε, crossBefore r₁ r₂ δ = false := fun δ hδ =>
      decide_eq_false (not_lt.2 (sub_le_iff_le_add.2 (((le_sub_iff_add_le.2 h).trans_eq (sub_eq_add_neg _ _)).trans
        (add_le_add_right (bound δ hδ).1 r₁))))
    exact Set.Subset.antisymm (Set.image_subset_iff.2 key) (Set.singleton_subset_iff.2 ⟨0, h0, key 0 h0⟩)
  · ext b; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, -, rfl⟩; cases crossBefore r₁ r₂ δ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨-ε, by simp [offsets, abs_neg, abs_of_nonneg hε], by simpa [crossBefore] using h2⟩
      · exact ⟨ε, by simp [offsets, abs_of_nonneg hε], by simpa [crossBefore] using h1⟩

/-! ## Re-gradings without the identity -/

namespace Counterexamples

/-- A clock known to run exactly one unit ahead. -/
def ahead : Set (ℝ ≃ ℝ) := {shift 1}

theorem date_settled_ahead : ∃ Q', SuffOn (cases (E := E3) ahead) (fun p => date p.1) reading Q' := by
  refine ⟨fun c => c 0 - 1, fun p hp => ?_⟩
  have h2 : p.2 = shift 1 := hp
  simp [reading, date, h2, shift]

theorem date_not_invariant_ahead : ¬ Invariant (E := E3) ahead date := by
  intro h
  have := h (fun _ => 0) (shift 1) rfl
  simp [date, shift] at this

end Counterexamples

end Cascade.Histories.Time.Clocks
