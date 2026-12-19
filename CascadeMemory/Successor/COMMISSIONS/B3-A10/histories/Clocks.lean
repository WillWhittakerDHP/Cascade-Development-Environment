import Cascade.Answer.Field
import Cascade.Sufficiency
import Mathlib.Tactic

/-!
# B3-A10 · Clocks: which temporal claims a clock can settle

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

PA-C05 asks "which results need all times to lie on one known clock, and what replaces that when a
record dates things relative to other occurrences or to an undated *now*?".  The organizing answer
here is an invariance principle in the spirit of Klein's Erlangen programme: a clock is known only
up to a set `G` of admissible re-gradings of its readings, and **a temporal claim is settled by the
readings exactly when it is invariant under `G`** (`settled_iff_invariant`, a Book I sufficiency
statement through `Cascade.Sufficiency.SuffOn`; it needs only that `G` contains the identity).  The
closure lemmas (`translations_closed`, …) record that the four sets are groupoid-like, which the
principle itself does not use.  Different clock suppositions are different `G`:

| what is known of the clock | admissible re-gradings | settled (examples) | not settled |
|---|---|---|---|
| a calibrated common clock | identity | every claim | — |
| an unknown origin ("relative dating") | translations | elapsed time, delay (`delay_invariant`) | dates (`date_not_invariant`) |
| an unknown origin and rate (drift) | positive affine maps | ratios of durations (`ratio_invariant`) | delays (`delay_not_affine_invariant`) |
| only the order of readings | strictly increasing bijections | before/after (`before_invariant`) | delays and ratios (`ratio_not_order_invariant`) |

So "before" needs much less than "how long", and "how long" less than "when".  A record that dates
occurrences relative to one another can settle every translation-invariant claim and no other.

Two clocks.  When a second clock is known to agree with the first only within `ε`, an order claim
across the clocks is settled exactly when the readings differ by more than `ε`
(`cross_clock_before_field`); inside that band both answers survive.  This is the simplest form of
the missing common-time supply named in PA-B03 and PA-C05.

Not covered: same-stamp occurrences (their order is not a function of any stamps; the preparation's
`History/Places.lean` and `Records/Stamped.lean` treat it historically), and clocks known only on a
part of the history.
-/

set_option autoImplicit false

namespace CascadeResearch.Clocks

open Cascade.Answer Cascade.Sufficiency

variable {E T A : Type}

/-- A situation of a clocked inquiry: the true times of the occurrences `E`, and the unknown re-grading
`g ∈ G` that the clock applies to them. -/
def cases (G : Set (T ≃ T)) : Set ((E → T) × (T ≃ T)) := {p | p.2 ∈ G}

/-- What the clock shows. -/
def reading (p : (E → T) × (T ≃ T)) : E → T := p.2 ∘ p.1

/-- The claim `Q` about true times is invariant under the admissible re-gradings. -/
def Invariant (G : Set (T ≃ T)) (Q : (E → T) → A) : Prop := ∀ t, ∀ g ∈ G, Q (g ∘ t) = Q t

/-- **A clock settles exactly the claims invariant under its admissible re-gradings.**  Only the identity
is needed, and only for "settled ⇒ invariant": invariance alone gives settling, because `g ∘ t = g' ∘ t'`
forces `Q t = Q (g ∘ t) = Q (g' ∘ t') = Q t'`.  (The critic's `ClockProbe.date_settled_ahead` shows
the identity cannot be dropped: a clock known to run exactly one unit ahead settles dates.) -/
theorem settled_iff_invariant (G : Set (T ≃ T)) (h1 : Equiv.refl T ∈ G) (Q : (E → T) → A) [Nonempty A] :
    (∃ Q' : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading Q') ↔ Invariant G Q := by
  constructor
  · rintro ⟨Q', hQ⟩ t g hg
    have e1 := hQ (t, g) hg
    have e2 := hQ (g ∘ t, Equiv.refl T) h1
    simp only [reading] at e1 e2
    rw [e2, e1]; rfl
  · intro hinv
    classical
    refine ⟨fun c => if h : ∃ p ∈ cases G, reading p = c then Q (Classical.choose h).1
      else Classical.arbitrary A, fun p hp => ?_⟩
    have h : ∃ p' ∈ cases G, reading p' = reading p := ⟨p, hp, rfl⟩
    simp only [dif_pos h]
    obtain ⟨hp', he⟩ := Classical.choose_spec h
    -- `Q p'.1 = Q (p'.2 ∘ p'.1) = Q (p.2 ∘ p.1) = Q p.1`
    symm
    calc Q (Classical.choose h).1 = Q ((Classical.choose h).2 ∘ (Classical.choose h).1) :=
          (hinv _ _ hp').symm
      _ = Q (p.2 ∘ p.1) := congrArg Q he
      _ = Q p.1 := hinv _ _ hp

/-! ## Four clock suppositions on the real line -/

/-- Unknown origin: translations. -/
def translations : Set (ℝ ≃ ℝ) := {g | ∃ c, ∀ x, g x = x + c}

/-- Unknown origin and rate: increasing affine maps. -/
def affine : Set (ℝ ≃ ℝ) := {g | ∃ a b, 0 < a ∧ ∀ x, g x = a * x + b}

/-- Only order: strictly increasing bijections. -/
def orderOnly : Set (ℝ ≃ ℝ) := {g | StrictMono g}

theorem translations_closed : ∀ g ∈ translations, ∀ g' ∈ translations, g.trans g'.symm ∈ translations := by
  rintro g ⟨c, hc⟩ g' ⟨c', hc'⟩
  refine ⟨c - c', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  have : g'.symm (g x) = g x - c' := by
    apply g'.injective; rw [Equiv.apply_symm_apply, hc']; ring
  rw [this, hc]; ring

theorem affine_closed : ∀ g ∈ affine, ∀ g' ∈ affine, g.trans g'.symm ∈ affine := by
  rintro g ⟨a, b, ha, hg⟩ g' ⟨a', b', ha', hg'⟩
  refine ⟨a / a', (b - b') / a', div_pos ha ha', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  have : g'.symm (g x) = (g x - b') / a' := by
    apply g'.injective; rw [Equiv.apply_symm_apply, hg']; field_simp; ring
  rw [this, hg]; field_simp; ring

theorem orderOnly_closed : ∀ g ∈ orderOnly, ∀ g' ∈ orderOnly, g.trans g'.symm ∈ orderOnly := by
  intro g hg g' hg' x y hxy
  simp only [Equiv.trans_apply]
  have h := hg hxy
  by_contra hle
  push Not at hle
  have := hg'.monotone hle
  simp only [Equiv.apply_symm_apply] at this
  exact absurd h (not_lt.2 this)

theorem refl_mem_translations : Equiv.refl ℝ ∈ translations := ⟨0, fun x => by simp⟩
theorem refl_mem_affine : Equiv.refl ℝ ∈ affine := ⟨1, 0, one_pos, fun x => by simp⟩
theorem refl_mem_orderOnly : Equiv.refl ℝ ∈ orderOnly := strictMono_id

/-- Translation by `c`. -/
def shift (c : ℝ) : ℝ ≃ ℝ := ⟨fun x => x + c, fun x => x - c, fun x => by simp, fun x => by simp⟩

/-- Scaling by `2`. -/
noncomputable def double : ℝ ≃ ℝ := ⟨fun x => 2 * x, fun x => x / 2, fun x => by simp, fun x => by simp; ring⟩

/-- A kinked re-grading: identity on the negatives, doubling on the positives.  Strictly increasing,
not affine. -/
noncomputable def kink : ℝ ≃ ℝ where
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

theorem kink_strictMono : StrictMono kink := by
  intro x y hxy
  show (if x ≤ 0 then x else 2 * x) < (if y ≤ 0 then y else 2 * y)
  split_ifs <;> linarith

/-- Two or three occurrences on the real line. -/
abbrev E3 := Fin 3

/-- The delay from occurrence `0` to occurrence `1`. -/
def delay (t : E3 → ℝ) : ℝ := t 1 - t 0

/-- The date of occurrence `0`. -/
def date (t : E3 → ℝ) : ℝ := t 0

/-- The ratio of the second interval to the first. -/
noncomputable def ratio (t : E3 → ℝ) : ℝ := (t 2 - t 1) / (t 1 - t 0)

/-- Did occurrence `0` precede occurrence `1`? -/
noncomputable def before (t : E3 → ℝ) : Bool := decide (t 0 < t 1)

/-- **An unknown origin settles delays** … -/
theorem delay_invariant : Invariant translations delay := by
  rintro t g ⟨c, hc⟩
  simp only [delay, Function.comp, hc]; ring

/-- … **and no dates.** -/
theorem date_not_invariant : ¬ Invariant translations date := by
  intro h
  have := h (fun _ => 0) (shift 1) ⟨1, fun x => rfl⟩
  simp [date, shift] at this

/-- **An unknown origin and rate settle ratios of durations** … -/
theorem ratio_invariant : Invariant affine ratio := by
  rintro t g ⟨a, b, ha, hg⟩
  simp only [ratio, Function.comp, hg]
  by_cases h : t 1 - t 0 = 0
  · have h' : a * t 1 + b - (a * t 0 + b) = 0 := by
      have : a * t 1 + b - (a * t 0 + b) = a * (t 1 - t 0) := by ring
      rw [this, h, mul_zero]
    rw [h, h', div_zero, div_zero]
  · have : a * t 1 + b - (a * t 0 + b) = a * (t 1 - t 0) := by ring
    rw [this, show a * t 2 + b - (a * t 1 + b) = a * (t 2 - t 1) by ring, mul_div_mul_left _ _ ha.ne']

/-- … **and no delays.** -/
theorem delay_not_affine_invariant : ¬ Invariant affine delay := by
  intro h
  have := h (fun i => (i : ℝ)) double ⟨2, 0, two_pos, fun x => by simp [double]⟩
  simp [delay, double] at this

/-- **Order alone settles before/after** … -/
theorem before_invariant : Invariant orderOnly before := by
  intro t g hg
  simp only [before, Function.comp_apply, decide_eq_decide]
  exact hg.lt_iff_lt

/-- … **and no ratios** (hence no delays: a delay-invariant re-grading would preserve ratios). -/
theorem ratio_not_order_invariant : ¬ Invariant orderOnly ratio := by
  intro h
  have := h (fun i => (i : ℝ) - 1) kink kink_strictMono
  simp only [ratio, Function.comp, kink, Equiv.coe_fn_mk] at this
  norm_num at this

/-- The four instances of the principle, as Book I sufficiency statements. -/
theorem delay_settled_by_relative_dating :
    ∃ Q', SuffOn (cases translations) (fun p => delay p.1) reading Q' :=
  (settled_iff_invariant translations refl_mem_translations delay).2 delay_invariant

theorem date_not_settled_by_relative_dating :
    ¬ ∃ Q', SuffOn (cases translations) (fun p => date p.1) reading Q' := fun h =>
  date_not_invariant ((settled_iff_invariant translations refl_mem_translations date).1 h)

theorem before_settled_by_order :
    ∃ Q', SuffOn (cases orderOnly) (fun p => before p.1) reading Q' :=
  (settled_iff_invariant orderOnly refl_mem_orderOnly _).2 before_invariant

theorem ratio_not_settled_by_order :
    ¬ ∃ Q', SuffOn (cases orderOnly) (fun p => ratio p.1) reading Q' := fun h =>
  ratio_not_order_invariant ((settled_iff_invariant orderOnly refl_mem_orderOnly _).1 h)

theorem ratio_settled_by_drifting_clock :
    ∃ Q', SuffOn (cases affine) (fun p => ratio p.1) reading Q' :=
  (settled_iff_invariant affine refl_mem_affine _).2 ratio_invariant

/-! ## Two clocks agreeing within a tolerance -/

/-- With readings `r₁` (exact clock) and `r₂` (a clock agreeing within `ε`), the cases are the unknown
offsets `δ`, `|δ| ≤ ε`; the second occurrence was truly at `r₂ - δ`. -/
def offsets (ε : ℝ) : Set ℝ := {δ | |δ| ≤ ε}

/-- Did the first occurrence precede the second? -/
noncomputable def crossBefore (r₁ r₂ : ℝ) (δ : ℝ) : Bool := decide (r₁ < r₂ - δ)

/-- **Across two clocks, order is settled exactly outside the tolerance band.** -/
theorem cross_clock_before_field (ε r₁ r₂ : ℝ) (hε : 0 ≤ ε) :
    (r₁ + ε < r₂ → Field (offsets ε) (crossBefore r₁ r₂) = {true}) ∧
    (r₂ + ε ≤ r₁ → Field (offsets ε) (crossBefore r₁ r₂) = {false}) ∧
    (r₂ - ε ≤ r₁ → r₁ < r₂ + ε → Field (offsets ε) (crossBefore r₁ r₂) = {true, false}) := by
  have h0 : (0 : ℝ) ∈ offsets ε := by simp [offsets, hε]
  have bound : ∀ δ ∈ offsets ε, -ε ≤ δ ∧ δ ≤ ε := fun δ hδ => abs_le.1 hδ
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · ext b; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, hδ, rfl⟩; have := bound δ hδ; simp [crossBefore]; linarith
    · rintro rfl; exact ⟨0, h0, by simp [crossBefore]; linarith⟩
  · ext b; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, hδ, rfl⟩; have := bound δ hδ; simp [crossBefore]; linarith
    · rintro rfl; exact ⟨0, h0, by simp [crossBefore]; linarith⟩
  · ext b; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, -, rfl⟩; cases crossBefore r₁ r₂ δ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨-ε, by simp [offsets, abs_neg, abs_of_nonneg hε], by simp [crossBefore]; linarith⟩
      · exact ⟨ε, by simp [offsets, abs_of_nonneg hε], by simp [crossBefore]; linarith⟩

end CascadeResearch.Clocks
