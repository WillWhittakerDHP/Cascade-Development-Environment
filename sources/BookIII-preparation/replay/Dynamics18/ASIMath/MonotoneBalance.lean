import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# ASIMath.MonotoneBalance — a slope-bounded balance aggregate: existence, uniqueness, rate transfer

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Real numbers via Mathlib (pinned `v4.35.0`); no physics.

## The compatibility structure

When every member of a whole responds *functionally* at one shared real potential `σ`
(`ASIMath.Functional`), and the balance says that the responses add up to a reference quantity `y`
(a conservation form: Σ responses = y), the joint condition on the channel is `F σ = y`, where `F σ` is the
sum of the member response functions at `σ` (the pool at a shared potential: C28's `PoolAt`).  This file
isolates the one hypothesis that makes that equation solvable *and* regular:

* `SlopeAgg F m`: `F` is continuous and has **slope at least `m > 0`** (`m (t − s) ≤ F t − F s` for `s ≤ t`).
  It is a hypothesis on the pooled member responses, not on any particular member: each member
  response may be nondecreasing and kinked (unilateral contact), and a single member with a positive linear
  part supplies the slope.

## What follows (all proved here)

* `SlopeAgg.exists_solve`: **existence** of a solution `σ ≥ s₀` of `F σ = y` for every `y ≥ F s₀`
  (intermediate value theorem; the upper bracket is `s₀ + (y − F s₀)/m`).  This generalizes the
  one-event existence step of `ASIInterp.BearingR.exists_settlement` (in `ASIInterp.BearingSolve`), which brackets by an inherited
  solution of a smaller aggregate.
* `SlopeAgg.unique`: **uniqueness** (`F` is injective).
* `SlopeAgg.lip`: `m |σ − σ'| ≤ |y − y'|`, and `SlopeAgg.lip_rate`: a drift bound `ρ ≤ m ρσ` on the
  reference transfers to a drift bound `ρσ` on the shared potential.  The rate bound on `σ` that the
  interpretations *assume* as a regularity law is thereby **derived** from a bound on the reference and the
  member-level slope.

Scope.  The aggregate form `Σ responses = y` and the slope bound are hypotheses; the interpretation
modules discharge them from the actual member laws.  Existence needs `y ≥ F s₀`; nothing here claims
a solution below it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

/-- A pooled response `F` that is continuous with slope at least `m > 0`. -/
structure SlopeAgg (F : ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  cont : Continuous F
  slope : ∀ s t : ℝ, s ≤ t → m * (t - s) ≤ F t - F s

namespace SlopeAgg

variable {F : ℝ → ℝ} {m : ℝ}

/-- Strict monotonicity. -/
theorem strictMono (h : SlopeAgg F m) {s t : ℝ} (hst : s < t) : F s < F t := by
  have h1 := h.slope s t hst.le
  have h2 : 0 < m * (t - s) := mul_pos h.pos (by linarith)
  linarith

/-- **Uniqueness**: the pooled response is injective. -/
theorem unique (h : SlopeAgg F m) {s t : ℝ} (hst : F s = F t) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd hst (h.strictMono hlt).ne
  · exact heq
  · exact absurd hst (h.strictMono hgt).ne'

/-- **Existence** (intermediate value theorem): for every target at least `F s₀` there is a solution at or
above `s₀`. -/
theorem exists_solve (h : SlopeAgg F m) {s₀ y : ℝ} (hy : F s₀ ≤ y) :
    ∃ σ : ℝ, s₀ ≤ σ ∧ F σ = y := by
  set u : ℝ := s₀ + (y - F s₀) / m with hu
  have hd : 0 ≤ (y - F s₀) / m := div_nonneg (by linarith) h.pos.le
  have hs₀u : s₀ ≤ u := by linarith
  have hFu : y ≤ F u := by
    have h1 := h.slope s₀ u hs₀u
    have h2 : m * (u - s₀) = y - F s₀ := by
      have e : u - s₀ = (y - F s₀) / m := by rw [hu]; ring
      rw [e]
      exact mul_div_cancel₀ _ h.pos.ne'
    linarith
  obtain ⟨σ, hσ, hFσ⟩ := intermediate_value_Icc hs₀u h.cont.continuousOn ⟨hy, hFu⟩
  exact ⟨σ, hσ.1, hFσ⟩

/-- **Lipschitz dependence of the solution on the target.** -/
theorem lip (h : SlopeAgg F m) {σ σ' y y' : ℝ} (hσ : F σ = y) (hσ' : F σ' = y') :
    m * |σ - σ'| ≤ |y - y'| := by
  subst hσ hσ'
  rcases le_total σ σ' with hle | hle
  · have h1 := h.slope σ σ' hle
    rw [abs_of_nonpos (by linarith : σ - σ' ≤ 0)]
    have h2 : 0 ≤ m * (σ' - σ) := mul_nonneg h.pos.le (by linarith)
    rw [abs_of_nonpos (by linarith : F σ - F σ' ≤ 0)]
    linarith
  · have h1 := h.slope σ' σ hle
    rw [abs_of_nonneg (by linarith : 0 ≤ σ - σ')]
    have h2 : 0 ≤ m * (σ - σ') := mul_nonneg h.pos.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ F σ - F σ')]
    linarith

/-- **A drift bound on the reference becomes a drift bound on the shared potential**: if
`ρ ≤ m ρσ` and the targets differ by at most `ρ d`, the solutions differ by at most `ρσ d`. -/
theorem lip_rate (h : SlopeAgg F m) {σ σ' y y' ρ ρσ d : ℝ} (hσ : F σ = y) (hσ' : F σ' = y')
    (hρ : ρ ≤ m * ρσ) (hd : 0 ≤ d) (hy : |y - y'| ≤ ρ * d) : |σ - σ'| ≤ ρσ * d := by
  have h1 := h.lip hσ hσ'
  have h2 : ρ * d ≤ m * ρσ * d := mul_le_mul_of_nonneg_right hρ hd
  have h3 : m * |σ - σ'| ≤ m * (ρσ * d) := by nlinarith
  exact le_of_mul_le_mul_left h3 h.pos

/-- The one-sided forms of a drift bound, as used by `ASIMath.RBoundLaw`. -/
theorem lip_rate' (h : SlopeAgg F m) {σ σ' y y' ρ ρσ d : ℝ} (hσ : F σ = y) (hσ' : F σ' = y')
    (hρ : ρ ≤ m * ρσ) (hd : 0 ≤ d) (hy : |y - y'| ≤ ρ * d) :
    σ - σ' ≤ ρσ * d ∧ σ' - σ ≤ ρσ * d := by
  have := h.lip_rate hσ hσ' hρ hd hy
  have h1 := le_abs_self (σ - σ')
  have h2 := neg_abs_le (σ - σ')
  constructor <;> linarith

end SlopeAgg

end ASIMath
