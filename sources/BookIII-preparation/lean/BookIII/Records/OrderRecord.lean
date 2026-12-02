import BookIII.Records.Recorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# BookIII.Records.OrderRecord — order, onset bounds, windows and averages

Rescaling shows that a precedence relation can determine order while leaving every positive elapsed
time possible. The four-event example separates a reported precedence from an unrelated comparison.
Two onset bounds settle readings outside the uncertainty interval. Instant and window readings
have distinct answer fields. Two sequential trials illustrate the effect of an unknown test order
under competing response laws. The final example compares marginal averages with a joint average.
-/

set_option autoImplicit false

namespace Cascade.Record

open Cascade.Answer Cascade.Family

/-! ## Precedence without stamps -/

section Order
variable {E : Type}

/-- A stamp assignment respects the reported precedences. -/
def RespectsOrder (before : E → E → Prop) (τ : E → ℝ) : Prop := ∀ a b, before a b → τ a < τ b

/-- Rescaling the clock keeps every reported precedence. -/
theorem respectsOrder_scale {before : E → E → Prop} {τ : E → ℝ} (h : RespectsOrder before τ) {c : ℝ}
    (hc : 0 < c) : RespectsOrder before (fun e => c * τ e) :=
  fun a b hab => mul_lt_mul_of_pos_left (h a b hab) hc

/-- So does shifting it. -/
theorem respectsOrder_shift {before : E → E → Prop} {τ : E → ℝ} (h : RespectsOrder before τ) (s : ℝ) :
    RespectsOrder before (fun e => τ e + s) :=
  fun a b hab => by show τ a + s < τ b + s; linarith [h a b hab]

/-- **An order record determines no duration.**  If the reported precedences are satisfiable at all and put
`a` before `b`, the elapsed time from `a` to `b` takes every positive value over the admissible stamp
assignments.  "After" is not "soon after". -/
theorem elapsed_field_of_precedence {before : E → E → Prop} {τ : E → ℝ} (h : RespectsOrder before τ)
    {a b : E} (hab : before a b) :
    Field {σ : E → ℝ | RespectsOrder before σ} (fun σ => σ b - σ a) = Set.Ioi 0 := by
  ext d
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact sub_pos.2 (hσ a b hab)
  · intro hd
    have hd' : 0 < d := hd
    have hpos : 0 < τ b - τ a := sub_pos.2 (h a b hab)
    refine ⟨fun e => d / (τ b - τ a) * τ e, respectsOrder_scale h (div_pos hd' hpos), ?_⟩
    show d / (τ b - τ a) * τ b - d / (τ b - τ a) * τ a = d
    rw [← mul_sub, div_mul_cancel₀ d (ne_of_gt hpos)]

end Order

/-! ### Four events with one reported precedence -/

namespace FourEvents

inductive Ev where
  | markA | markB | markC | markD
  deriving DecidableEq

def reported : Ev → Ev → Prop := fun a b => a = Ev.markA ∧ b = Ev.markD

def events : List Ev := [Ev.markA, Ev.markB, Ev.markC, Ev.markD]

def agrees (l : List Ev) : Bool := decide (l.idxOf Ev.markA < l.idxOf Ev.markD)

theorem twelve_of_24 : events.permutations'.length = 24 ∧ (events.permutations'.filter agrees).length = 12 := by
  decide

def secondEarly : Ev → ℝ
  | Ev.markB => 1 | Ev.markA => 2 | Ev.markD => 3 | Ev.markC => 4

def fourthEarly : Ev → ℝ
  | Ev.markA => 1 | Ev.markD => 2 | Ev.markB => 3 | Ev.markC => 4

theorem secondEarly_respects : RespectsOrder reported secondEarly := by
  rintro a b ⟨rfl, rfl⟩
  show (2 : ℝ) < 3
  norm_num

theorem fourthEarly_respects : RespectsOrder reported fourthEarly := by
  rintro a b ⟨rfl, rfl⟩
  show (1 : ℝ) < 2
  norm_num

theorem fourth_before_second_open :
    Field.Underdetermined {σ : Ev → ℝ | RespectsOrder reported σ} (fun σ => σ Ev.markD < σ Ev.markB) := by
  refine ⟨secondEarly, secondEarly_respects, fourthEarly, fourthEarly_respects, fun e => ?_⟩
  have h : (3 : ℝ) < 1 := Eq.mpr e (show (2 : ℝ) < 3 by norm_num)
  norm_num at h

theorem first_before_fourth_determined :
    Field.Determined {σ : Ev → ℝ | RespectsOrder reported σ} (fun σ => σ Ev.markA < σ Ev.markD) True :=
  ⟨⟨secondEarly, secondEarly_respects⟩, fun σ hσ => eq_true (hσ _ _ ⟨rfl, rfl⟩)⟩

theorem first_to_fourth_elapsed :
    Field {σ : Ev → ℝ | RespectsOrder reported σ} (fun σ => σ Ev.markD - σ Ev.markA) = Set.Ioi 0 :=
  elapsed_field_of_precedence secondEarly_respects ⟨rfl, rfl⟩

end FourEvents

/-! ## A bounded onset -/

/-- The onsets compatible with "not yet at `t₀`, already at `t₁`". -/
def onsets (t₀ t₁ : ℝ) : Set ℝ := {o | t₀ < o ∧ o ≤ t₁}

/-- "Present at `s`" is determined true exactly from the first sighting on. -/
theorem onset_determined_true_iff {t₀ t₁ : ℝ} (h : t₀ < t₁) (s : ℝ) :
    Field.Determined (onsets t₀ t₁) (fun o => o ≤ s) True ↔ t₁ ≤ s := by
  constructor
  · rintro ⟨-, hall⟩
    exact of_eq_true (hall t₁ ⟨h, le_refl _⟩)
  · intro hs
    exact ⟨⟨t₁, h, le_refl _⟩, fun o ho => eq_true (le_trans ho.2 hs)⟩

/-- "Present at `s`" is determined false exactly up to the last time it was known absent. -/
theorem onset_determined_false_iff {t₀ t₁ : ℝ} (h : t₀ < t₁) (s : ℝ) :
    Field.Determined (onsets t₀ t₁) (fun o => o ≤ s) False ↔ s ≤ t₀ := by
  constructor
  · rintro ⟨-, hall⟩
    by_contra hns
    have hlt : t₀ < s := not_le.1 hns
    have ho : min s t₁ ∈ onsets t₀ t₁ := ⟨lt_min hlt h, min_le_right _ _⟩
    exact of_eq_false (hall _ ho) (min_le_left _ _)
  · intro hs
    exact ⟨⟨t₁, h, le_refl _⟩, fun o ho => eq_false (not_le.2 (lt_of_le_of_lt hs ho.1))⟩

/-- **Strictly between the two looks it is open.**  A condition "already there at the inspection" has an onset
the record only bounds; any stamp for it is supplied by the reader. -/
theorem onset_underdetermined {t₀ t₁ s : ℝ} (h0 : t₀ < s) (h1 : s < t₁) :
    Field.Underdetermined (onsets t₀ t₁) (fun o => o ≤ s) :=
  ⟨s, ⟨h0, le_of_lt h1⟩, t₁, ⟨lt_trans h0 h1, le_refl _⟩,
    fun e => absurd (Eq.mp e (le_refl s)) (not_le.2 h1)⟩

/-! ## At an instant against within a window -/

open Classical in
/-- A reading that is on at the single instant `1`. -/
noncomputable def blip : ℝ → Bool := fun t => if t = 1 then true else false

theorem blip_one : blip 1 = true := by unfold blip; simp
theorem blip_two : blip 2 = false := by unfold blip; norm_num

/-- **"Not at 2 min" does not say "not within 2 min".**  Over the readings that are off at the instant `2`,
"on at some time of `[0, 2]`" is open. -/
theorem within_not_from_at :
    Field.Underdetermined {p : ℝ → Bool | p 2 = false} (fun p => ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ p t = true) := by
  refine ⟨fun _ => false, rfl, blip, blip_two, fun e => ?_⟩
  have h1 : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧ blip t = true := ⟨1, by norm_num, by norm_num, blip_one⟩
  obtain ⟨_, -, -, h⟩ := Eq.mpr e h1
  exact Bool.noConfusion h

/-- **"Within 2 min" does not say "at 2 min".**  Over the readings that are on at some time of `[0, 2]`, the
reading at the instant `2` is open. -/
theorem at_not_from_within :
    Field.Underdetermined {p : ℝ → Bool | ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ p t = true} (fun p => p 2) := by
  refine ⟨blip, ⟨1, by norm_num, by norm_num, blip_one⟩, fun _ => true, ⟨0, le_refl _, by norm_num, rfl⟩,
    fun e => ?_⟩
  have e' : blip 2 = true := e
  rw [blip_two] at e'
  exact Bool.noConfusion e'

/-! ## Sequential trials with a hidden mode -/

namespace SequentialTest

inductive Law where
    | threshold
    | memory
  deriving DecidableEq

def level : Bool → Nat
  | true => 50 | false => 35

def responds : Law → Bool → Bool → Bool
  | Law.threshold, c, _ => decide (45 ≤ level c)
  | Law.memory, c, primed => !primed && decide (33 ≤ level c)

def runTests (L : Law) : Bool → List Bool → List (Bool × Bool)
  | _, [] => []
  | primed, c :: l => (c, responds L c primed) :: runTests L true l

def fitsRecord (r : List (Bool × Bool)) : Bool :=
  decide ((true, true) ∈ r ∧ (false, false) ∈ r ∧ r.length = 2)

def alternatives : List (Law × List Bool) :=
  [(Law.threshold, [true, false]), (Law.threshold, [false, true]),
   (Law.memory, [true, false]), (Law.memory, [false, true])]

theorem compatible_cases :
    alternatives.filter (fun k => fitsRecord (runTests k.1 false k.2)) =
      [(Law.threshold, [true, false]), (Law.threshold, [false, true]), (Law.memory, [true, false])] := by
  decide

def initialResponse (k : Law × List Bool) : Bool := responds k.1 false false

theorem initialResponse_open :
    (alternatives.filter (fun k => fitsRecord (runTests k.1 false k.2))).map initialResponse = [false, false, true] := by
  decide

theorem initialResponse_settled_by_order :
    (alternatives.filter (fun k => fitsRecord (runTests k.1 false k.2) && decide (k.2 = [false, true]))).map
      initialResponse = [false] := by
  decide

end SequentialTest

/-! ## Averages -/

/-- **The averages of two channels do not determine the average of their product.**  Two logs of two samples
each, with the same averages of each channel, and averages of the product `2` and `0`.  A quantity that is not
linear in the logged channels has to be evaluated sample by sample, or the record of averages has to be shown
sufficient for it. -/
theorem means_do_not_give_mean_of_product :
    ∃ x₁ x₂ y₁ y₂ y₁' y₂' : ℝ, (y₁ + y₂) / 2 = (y₁' + y₂') / 2 ∧
      (x₁ * y₁ + x₂ * y₂) / 2 ≠ (x₁ * y₁' + x₂ * y₂') / 2 :=
  ⟨0, 2, 0, 2, 2, 0, by norm_num, by norm_num⟩

end Cascade.Record
