import Cascade.Answer.Field
import CascadeMemory.Inquiry.Acceptance.Tests
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.NormNum

/-!
# What a sufficient grant leaves unsettled for the record

After a grant that covers every open breach, whether a case is an excused departure is the question whether it is a
breach, open whenever a breach and a non-breach are both open, while "excused if a departure" is settled
(`register_after_grant`).  For a width known only to lie between 2 and 5 under a limit of 3, the grant "up to 5" covers
every open case, and neither the departure nor its amount is determined (`grant_before_measurement`).  A grant for the
joint recorded as 4 mm covers other cases if the recorded value identifies the joint than if it bounds the width
(`recorded_value_identifies_or_bounds`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set Answer Joint

theorem register_after_grant {α : Type} {J D K : Set α} (h : J ∩ D ⊆ K) :
    (∀ c ∈ J, c ∈ D ∩ K ↔ c ∈ D) ∧
    (Field.Underdetermined J (· ∈ D ∩ K) ↔ (J ∩ D).Nonempty ∧ (J \ D).Nonempty) ∧
    (J.Nonempty → Field.Determined J (fun c => c ∈ D → c ∈ K) True) := by
  have hr : ∀ c ∈ J, c ∈ D ∩ K ↔ c ∈ D := fun c hc => ⟨And.left, fun hD => ⟨hD, h ⟨hc, hD⟩⟩⟩
  refine ⟨hr, ⟨?_, ?_⟩, fun hJ => ⟨hJ, fun c hc => eq_true fun hD => h ⟨hc, hD⟩⟩⟩
  · rintro ⟨a, ha, b, hb, hne⟩
    simp only [hr a ha, hr b hb, ne_eq, eq_iff_iff] at hne
    by_cases hD : a ∈ D
    · exact ⟨⟨a, ha, hD⟩, b, hb, fun h => hne (iff_of_true hD h)⟩
    · exact ⟨⟨b, hb, by_contra fun h => hne (iff_of_false hD h)⟩, a, ha, hD⟩
  · rintro ⟨⟨a, ha, haD⟩, b, hb, hbD⟩
    exact ⟨a, ha, b, hb, fun e => hbD ((hr b hb).1 ((iff_of_eq e).1 ((hr a ha).2 haD)))⟩

theorem grant_before_measurement :
    Icc (2 : ℚ) 5 ⊆ Iic 5 ∧ ¬ Icc (2 : ℚ) 5 ⊆ Ioi 3 ∧
      Field.Underdetermined (Icc (2 : ℚ) 5 ∩ Ioi 3) (· - 3) := by
  refine ⟨fun _ h => h.2, fun h => ?_, 4, ?_, 5, ?_, ?_⟩
  · have := h (show (2 : ℚ) ∈ Icc 2 5 by constructor <;> norm_num)
    norm_num at this
  all_goals norm_num

theorem recorded_value_identifies_or_bounds :
    (∀ c, widthReported c = 4 ↔ G1 new c) ∧
    (widthReported retained ≤ 4 ∧ ¬ G1 new retained) ∧ ¬ widthTrue new ≤ 4 ∧
    G2 (fun _ => 5) new ∧ ¬ (fun _ : Joint => 5) new ≤ 4 := by
  refine ⟨fun c => ?_, ?_⟩
  · cases c <;> simp [widthReported, G1]
  · simp [widthReported, widthTrue, G1, G2]

end Cascade.Inquiry.Acceptance
