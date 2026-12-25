import CascadeMemory.Inquiry.DisturbingTests.PerformedTests
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Concealed conditions

Looking at a covered condition shows nothing until it is opened up.  A strategy settles a covered condition only
if it opens and then looks (`sublist_asks`), so within a budget it can be settled iff the budget pays for both, and an
uncovered one iff it pays for looking (`exists_settles_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Concealment

open scoped NNReal

inductive Act
  | look
  | openUp

/-- A state is the condition and whether it is covered.  Looking at a covered condition shows a blank, and so does
opening, which uncovers it. -/
def model : Model (Bool × Bool) Act (Option Bool) where
  read
    | .look, s => if s.2 then none else some s.1
    | .openUp, _ => none
  effect
    | .look, s => s
    | .openUp, s => (s.1, false)

/-- What has to be done, in this order, to see the condition. -/
def needed (covered : Bool) : List Act := if covered then [.openUp, .look] else [.look]

theorem sublist_asks {t : Tree Act (Option Bool)} {covered : Bool}
    (h : model.run t (true, covered) ≠ model.run t (false, covered)) (x : Bool) :
    (needed covered).Sublist (model.asks t (x, covered)) := by
  induction t generalizing covered with
  | done => exact absurd rfl h
  | ask e k ih =>
    cases e <;> cases covered
    · simp [needed, Model.asks]
    · exact (ih none (by simpa [Model.run, model] using h)).cons _
    · exact (ih none (by simpa [Model.run, model] using h)).cons _
    · exact (ih none (covered := false) (by simpa [Model.run, model] using h)).cons_cons _

theorem exists_settles_iff (price : Act → ℝ≥0) (covered : Bool) (B : ℝ≥0) :
    (∃ t, model.run t (true, covered) ≠ model.run t (false, covered) ∧
      ∀ x, ((model.asks t (x, covered)).map price).sum ≤ B) ↔ ((needed covered).map price).sum ≤ B := by
  refine ⟨fun ⟨t, h, hB⟩ => (((sublist_asks h true).map price).sum_le_sum (by simp)).trans (hB true), fun h =>
    ⟨preset (needed covered), ?_, fun x => ?_⟩⟩
  · cases covered <;> simp [needed, preset, Model.run, model]
  · cases covered <;> simpa [needed, preset, Model.asks] using h

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Concealment
