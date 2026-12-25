import CascadeMemory.Observation.Retention.InformationStates
import CascadeMemory.Observation.Retention.PartialOperations

/-!
# The least record under a summed budget

Steps and readings have costs that add up, and a function `J` gives the least cost of arriving at each state.  Whether
later readings from `Ω` can still come within the budget depends on `J` only through one test for each word: whether
some state has its cost of arrival and the cost of the word from there within the budget (`fut_budget_iff`; the bound
is strict, so no least cost need be attained).

For partial operations, if equal reports allow the same operations from `Ω`, then agreement on the words that both
states can perform is future equivalence with failure reported (`agreeWhereDefined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Withdrawal.Ledgers.EntryLedger (runOps Fut)
open scoped ENNReal

section Budget
variable {M O : Type} (w : M → M → ℝ≥0∞) (v : M → O → ℝ≥0∞)

/-- The least cost of arriving at each state after a step and a reading. -/
noncomputable def costStep (J : M → ℝ≥0∞) (y : O) (m' : M) : ℝ≥0∞ := (⨅ m, J m + w m m') + v m' y

/-- The least cost of continuing from a state with the given readings, one step before each. -/
noncomputable def costToGo : List O → M → ℝ≥0∞
  | [], _ => 0
  | y :: ys, m => ⨅ m', w m m' + v m' y + costToGo ys m'

theorem costToArrive_succ (J₀ : M → ℝ≥0∞) (y : ℕ → O) (k : ℕ) :
    costToArrive J₀ w v y (k + 1) = costStep w v (costToArrive J₀ w v y k) (y (k + 1)) := rfl

theorem iInf_runOps (ys : List O) (J : M → ℝ≥0∞) :
    ⨅ m, runOps (costStep w v) J ys m = ⨅ m, J m + costToGo w v ys m := by
  induction ys generalizing J with
  | nil => simp [runOps, costToGo]
  | cons y ys ih =>
    refine (ih _).trans ?_
    simp only [costStep, costToGo, ENNReal.iInf_add, ENNReal.add_iInf]
    rw [iInf_comm]
    simp only [add_assoc]

theorem fut_budget_iff (b : ℝ≥0∞) (Ω : Set O) (J J' : M → ℝ≥0∞) :
    Fut (costStep w v) (fun J => ∃ m, J m < b) Ω J J' ↔ ∀ ys : List O, (∀ y ∈ ys, y ∈ Ω) →
      ((∃ m, J m + costToGo w v ys m < b) ↔ ∃ m, J' m + costToGo w v ys m < b) := by
  simp only [Fut, ← iInf_lt_iff, iInf_runOps, eq_iff_iff]

end Budget

theorem agreeWhereDefined_iff {S Op T : Type} {act : S → Op → Option S} {obs : S → T} {Ω : Set Op}
    (h : ∀ s s', obs s = obs s' → ∀ o ∈ Ω, (act s o).isSome = (act s' o).isSome) (s s' : S) :
    AgreeWhereDefined act obs Ω s s' ↔
      Fut (fun x o => x.bind (act · o)) (Option.map obs) Ω (some s) (some s') := by
  rw [fut_bind_iff]
  constructor
  · intro H w hw
    induction w generalizing s s' with
    | nil => exact congrArg some (H [] (by simp) s rfl s' rfl)
    | cons o w ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hw
      have e := h s s' (H [] (by simp) s rfl s' rfl) o hw.1
      cases hs : act s o <;> cases hs' : act s' o <;> simp only [hs, hs', Option.isSome, reduceCtorEq] at e
      · simp [hs, hs']
      · simp only [List.foldlM_cons, hs, hs']
        exact ih _ _ (fun u hu t ht t' ht' => H (o :: u) (by simpa [hw.1] using hu) t
          (by simpa [hs] using ht) t' (by simpa [hs'] using ht')) hw.2
  · intro H w hw t ht t' ht'
    have := H w hw
    rw [Option.mem_def.1 ht, Option.mem_def.1 ht'] at this
    exact Option.some.inj this

end Cascade.Observation.Retention
