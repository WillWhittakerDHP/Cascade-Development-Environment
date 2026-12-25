import CascadeMemory.Observation.Retention.DeclaredQuestions
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Least self-updating summaries, for exact answers and for laws of reports

`Retention.refines_futMap` with the summary `σ` itself as the question says that on a collection closed under the
updates the map to all future values of `σ` is the least exact self-updating refinement of `σ`.  Without closure there
may be none (`Repair.no_least`), even when `σ` answers every future question (`Repair.answers_not_self`).

When reports are random, the map to the laws of all future reports is, on a collection closed under updates by
reports of positive probability, the coarsest summary that gives the law of the next report and updates itself on
every such report (`predictive_futureLaw`, `refines_futureLaw`): the causal state, or minimal sufficient statistic
for prediction.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.Exactness

namespace Repair

/-- The update: `0 ↦ 4`, `1 ↦ 6`, `2 ↦ 5`, `3 ↦ 6`, and `4, 5, 6` stay. -/
def U : Unit → Fin 7 → Fin 7 := fun _ => ![4, 6, 5, 6, 4, 5, 6]

/-- The question. -/
def q : Fin 7 → Bool := ![true, true, false, false, false, false, false]

/-- The summary: it merges `0` with `1` and `2` with `3`. -/
def σ : Fin 7 → Fin 5 := ![0, 0, 1, 1, 2, 3, 4]

theorem answers_not_self :
    Resolves Set.univ σ (Retention.futMap (fun m o => U o m) q Set.univ) ∧ ¬ Resolves Set.univ σ (σ ∘ U ()) := by
  refine ⟨fun m _ m' _ e => Retention.refines_futMap (Γ := Set.univ) (σ := q) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ h => h) ?_ m trivial m' trivial ?_, fun h => absurd (h 0 trivial 1 trivial rfl) (by decide)⟩
  · unfold Resolves; decide
  · revert m m'; decide

/-- `6` is not admitted, though `U` leads to it. -/
def admitted : Set (Fin 7) := {m | m ≠ 6}

theorem no_least : ¬ ∃ (T : Type) (τ : Fin 7 → T),
    (Resolves admitted τ σ ∧ Resolves admitted τ (τ ∘ U ())) ∧
      ∀ (T' : Type) (τ' : Fin 7 → T'), Resolves admitted τ' σ → Resolves admitted τ' (τ' ∘ U ()) →
        Resolves admitted τ' τ := by
  rintro ⟨T, τ, ⟨hσ, hU⟩, hleast⟩
  have h₁ := hleast _ (![0, 0, 2, 3, 4, 5, 4] : Fin 7 → Fin 7) (by unfold Resolves admitted; decide)
    (by unfold Resolves admitted; decide) 0 (by simp [admitted]) 1 (by simp [admitted]) rfl
  have h₂ := hleast _ (![0, 1, 2, 2, 4, 5, 5] : Fin 7 → Fin 7) (by unfold Resolves admitted; decide)
    (by unfold Resolves admitted; decide) 2 (by simp [admitted]) 3 (by simp [admitted]) rfl
  have h₃ : τ 4 = τ 6 := hU 0 (by simp [admitted]) 1 (by simp [admitted]) h₁
  have h₄ : τ 5 = τ 6 := hU 2 (by simp [admitted]) 3 (by simp [admitted]) h₂
  exact absurd (hσ 4 (by simp [admitted]) 5 (by simp [admitted]) (h₃.trans h₄.symm)) (by decide)

end Repair

section Laws

open scoped ENNReal

variable {I A O T : Type} (p : I → A → PMF O) (U : A → O → I → I)

/-- `σ` gives the law of the next report under every action, and its own next value after every report of positive
probability. -/
def Predictive (𝓕 : Set I) (σ : I → T) : Prop :=
  Resolves 𝓕 σ p ∧ ∀ a o, ∀ h ∈ 𝓕, ∀ h' ∈ 𝓕, σ h = σ h' → p h a o ≠ 0 → σ (U a o h) = σ (U a o h')

/-- The probability of reports `o₁, o₂, …` when `a₁, a₂, …` are done in turn, from the information state `h`. -/
noncomputable def futureLaw (h : I) : List (A × O) → ℝ≥0∞
  | [] => 1
  | (a, o) :: w => p h a o * futureLaw (U a o h) w

theorem predictive_futureLaw (𝓕 : Set I) : Predictive p U 𝓕 (futureLaw p U) := by
  have key : ∀ {h h'}, futureLaw p U h = futureLaw p U h' → p h = p h' := fun e =>
    funext fun a => PMF.ext fun o => by simpa [futureLaw] using congrFun e [(a, o)]
  refine ⟨fun h _ h' _ e => key e, fun a o h _ h' _ e h0 => funext fun w => ?_⟩
  have := congrFun e ((a, o) :: w)
  rw [futureLaw, futureLaw, ← key e] at this
  exact (ENNReal.mul_right_inj h0 ((p h a).apply_ne_top o)).1 this

theorem refines_futureLaw {𝓕 : Set I} (hclosed : ∀ a o, ∀ h ∈ 𝓕, p h a o ≠ 0 → U a o h ∈ 𝓕) {σ : I → T}
    (hσ : Predictive p U 𝓕 σ) : Resolves 𝓕 σ (futureLaw p U) := by
  intro h hh h' hh' e
  funext w
  induction w generalizing h h' with
  | nil => rfl
  | cons ao w ih =>
    obtain ⟨a, o⟩ := ao
    have hp := hσ.1 h hh h' hh' e
    rw [futureLaw, futureLaw, ← hp]
    by_cases h0 : p h a o = 0
    · simp [h0]
    · rw [ih _ (hclosed a o h hh h0) _ (hclosed a o h' hh' (hp ▸ h0)) (hσ.2 a o h hh h' hh' e h0)]

end Laws

end Cascade.Observation.Recovery.Exactness
