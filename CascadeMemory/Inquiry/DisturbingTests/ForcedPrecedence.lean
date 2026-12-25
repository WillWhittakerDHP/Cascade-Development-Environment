import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans
import Mathlib.Tactic

/-!
# When one test must come before another

Every strategy that settles a position performs `s` before `t` whenever it performs `t` with the question still open,
iff at no open position reached without `s`, by tests that each leave every branch settleable, does `t` leave every
branch settleable (`precedes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

variable {X E Y : Type} (M : Model X E Y) (s t : E)

/-- Started at the position, the strategy can come to perform `t` with some pair still to be told apart and `s` not yet
performed. -/
def Early : Tree E Y → Pairs X → Prop
  | .done _, _ => False
  | .ask e k, D => (e = t ∧ occupied D) ∨ (e ≠ s ∧ ∃ y, Early (k y) (M.branch D e y))

/-- The positions reached from `D` without `s`, by tests each of which leaves every branch settleable. -/
inductive ReachedWithout (D : Pairs X) : Pairs X → Prop
  | start : ReachedWithout D D
  | step {C : Pairs X} {e : E} : ReachedWithout D C → e ≠ s → (∀ y, M.adaptive (M.branch C e y)) → (y : Y) →
      ReachedWithout D (M.branch C e y)

variable {M s t}

theorem ReachedWithout.trans {B C D : Pairs X} (h : M.ReachedWithout s D C) (h' : M.ReachedWithout s C B) :
    M.ReachedWithout s D B := by
  induction h' with
  | start => exact h
  | step _ he ha y ih => exact ih.step he ha y

theorem precedes_iff {D : Pairs X} : (∀ T, separates D (M.run T) → ¬ M.Early s t T D) ↔
    ∀ C, M.ReachedWithout s D C → occupied C → ¬ ∀ y, M.adaptive (M.branch C t y) := by
  classical
  constructor
  · intro h C hC ho ha
    choose k hk using ha
    obtain ⟨T, hT, hE⟩ : ∃ T, separates C (M.run T) ∧ M.Early s t T C :=
      ⟨.ask t k, (M.ask_iff ..).2 hk, .inl ⟨rfl, ho⟩⟩
    clear ho hk
    induction hC generalizing T with
    | start => exact h T hT hE
    | @step C e _ he ha y ih =>
      choose k hk using ha
      refine ih (.ask e (Function.update k y T)) ((M.ask_iff ..).2 fun z => ?_) (.inr ⟨he, y, by simpa using hE⟩)
      obtain rfl | hz := eq_or_ne z y
      · simpa using hT
      · simpa [hz] using hk z
  · intro h T hT hE
    induction T generalizing D with
    | done => exact hE
    | ask e k ih =>
      have hk := (M.ask_iff ..).1 hT
      obtain ⟨rfl, ho⟩ | ⟨he, y, hy⟩ := hE
      · exact h D .start ho fun y => ⟨_, hk y⟩
      · exact ih y (fun C hC => h C ((ReachedWithout.start.step he (fun z => ⟨_, hk z⟩) y).trans hC)) (hk y) hy

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
