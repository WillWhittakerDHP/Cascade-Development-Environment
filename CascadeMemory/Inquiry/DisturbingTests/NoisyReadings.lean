import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance
import CascadeMemory.Inquiry.DisturbingTests.ClearingReads
import CascadeMemory.Observation.Filtering.BayesSupport

/-!
# Disturbing tests with noisy readings

The relation between the original condition and the current state becomes a joint weight, and a test becomes a kernel
from the current state to a reading and a next state.  For an exact reading and effect, the pairs of nonzero weight step
as in `GroundStep.step` (`support_step_of_exact`).  Weights on the original condition pass through every step
(`predict_const_mul`).  Let a reply reported as `a` be corrected to `b` with the transcript kept, and let the chance of
that misreport, given `b`, not depend on the original.  Then the weights are those of the likelihood of `b` and the
readings, up to a factor that is the same for every original and state (`recordWeight_eq`).

When an attribute of the original is disclosed after the first test, an error bound demanded at each value separately
is met after a first test iff that test admits continuations at each value (`guaranteed_iff_forall_admits`).  A bound
on the average error is no such intersection: with originals of weights `1/2, 1/4, 1/4`, a test that shows nothing, and
disclosure of whether the original is the first, the average error can be held to `1/4`, but given "not the first" no
continuation holds it to `1/4` (`average_not_intersection`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.NoisyReadings

open Cascade.Observation.Filtering (predict)
open scoped NNReal BigOperators
open BoundedDisturbance (Tree)

variable {F X Y E A D : Type} [Fintype X]

theorem predict_const_mul (T : X → X → ℝ≥0) (c : ℝ≥0) (p : X → ℝ≥0) :
    predict T (fun x => c * p x) = fun x' => c * predict T p x' := by
  funext x'; simp [predict, Finset.mul_sum, mul_assoc]

theorem support_step_of_exact (r : X → Y) (T : X → X) {K : X → Y → X → ℝ≥0}
    (hK : ∀ x y x', K x y x' ≠ 0 ↔ r x = y ∧ T x = x') (μ : F → X → ℝ≥0) (y : Y) :
    {z : F × X | predict (fun x x' => K x y x') (μ z.1) z.2 ≠ 0} = GroundStep.step r T y {z | μ z.1 z.2 ≠ 0} := by
  ext ⟨f, x'⟩
  simp only [Set.mem_ofPred_eq, predict, GroundStep.step, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    not_forall, mul_eq_zero, not_or, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨f, x, hx, ((hK _ _ _).1 h).1, rfl, ((hK _ _ _).1 h).2.symm⟩
  · rintro ⟨_, x, hx, hr, rfl, hT⟩
    exact ⟨x, hx, (hK _ _ _).2 ⟨hr, hT.symm⟩⟩

/-! ## Correcting a reply -/

/-- The weight of original `f` and current state `x` given the tests and readings `h`, latest first. -/
def readingWeight (K : E → X → Y → X → ℝ≥0) (p : F → X → ℝ≥0) : List (E × Y) → F → X → ℝ≥0
  | [], f => p f
  | (e, y) :: h, f => predict (fun x x' => K e x y x') (readingWeight K p h f)

/-- The chance that a strategy makes the choices recorded in `h`, given the readings before each. -/
def choiceWeight (σ : List (E × Y) → E → ℝ≥0) : List (E × Y) → ℝ≥0
  | [] => 1
  | (e, _) :: h => σ h e * choiceWeight σ h

/-- The joint weight of true reply `b`, reported reply `a`, transcript `h`, original `f` and current state `x`.  The
true reply has likelihood `c b f` and is reported as `a` with chance `r f b a`.  Tests are chosen on the reply as
reported and the record so far; the readings depend on neither reply. -/
def recordWeight (K : E → X → Y → X → ℝ≥0) (p : F → X → ℝ≥0) (c : A → F → ℝ≥0) (r : F → A → A → ℝ≥0)
    (σ : A → List (E × Y) → E → ℝ≥0) (a b : A) : List (E × Y) → F → X → ℝ≥0
  | [], f => fun x => c b f * r f b a * p f x
  | (e, y) :: h, f => predict (fun x x' => σ a h e * K e x y x') (recordWeight K p c r σ a b h f)

theorem recordWeight_eq (K : E → X → Y → X → ℝ≥0) (p : F → X → ℝ≥0) (c : A → F → ℝ≥0) (r : F → A → A → ℝ≥0)
    (σ : A → List (E × Y) → E → ℝ≥0) {a b : A} {ρ : ℝ≥0} (hr : ∀ f, r f b a = ρ) (h : List (E × Y)) (f : F) (x : X) :
    recordWeight K p c r σ a b h f x = (ρ * choiceWeight (σ a) h) * (c b f * readingWeight K p h f x) := by
  induction h generalizing x with
  | nil => simp only [recordWeight, choiceWeight, readingWeight, hr]; ring
  | cons ey h ih =>
    simp only [recordWeight, choiceWeight, readingWeight, predict, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Disclosure after the first test -/

variable [Fintype F] [Fintype Y] [DecidableEq D] [DecidableEq A]

/-- The weight on which a plan's decision differs from the answer `q` at the original. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.errorWeight (K : E → X → Y → X → ℝ≥0) (q : F → D) :
    Tree E Y D → (F → X → ℝ≥0) → ℝ≥0
  | .done d, μ => ∑ f, ∑ x, if q f = d then 0 else μ f x
  | .ask e next, μ => ∑ y, (next y).errorWeight K q fun f => predict (fun x x' => K e x y x') (μ f)

/-- The chance that the plan, performed on a subject in state `x`, ends in the decision `d`. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.chance {B : Type*} [DecidableEq B]
    (K : E → X → Y → X → ℝ≥0) : Tree E Y B → X → B → ℝ≥0
  | .done d', _, d => if d' = d then 1 else 0
  | .ask e next, x, d => ∑ y, ∑ x', K e x y x' * (next y).chance K x' d

/-- The weights with the original's attribute `α` equal to `a`. -/
def given (α : F → A) (a : A) (μ : F → X → ℝ≥0) (f : F) (x : X) : ℝ≥0 := if α f = a then μ f x else 0

/-- After the first test `e`, some continuations chosen by its reading err with chance at most `δ` given `α = a`. -/
def Admits (K : E → X → Y → X → ℝ≥0) (q : F → D) (p : F → X → ℝ≥0) (α : F → A) (δ : ℝ≥0) (a : A) (e : E) : Prop :=
  ∃ next : Y → Tree E Y D, (Tree.ask e next).errorWeight K q (given α a p) ≤ δ * ∑ f, ∑ x, given α a p f x

theorem guaranteed_iff_forall_admits [Nonempty D] (K : E → X → Y → X → ℝ≥0) (q : F → D) (p : F → X → ℝ≥0) (α : F → A)
    (δ : ℝ≥0) (S : Set A) (e : E) :
    (∃ next : A → Y → Tree E Y D, ∀ a ∈ S,
      (Tree.ask e (next a)).errorWeight K q (given α a p) ≤ δ * ∑ f, ∑ x, given α a p f x) ↔
      ∀ a ∈ S, Admits K q p α δ a e := by
  classical
  refine ⟨fun ⟨next, h⟩ a ha => ⟨next a, h a ha⟩, fun h => ?_⟩
  have : Nonempty (Y → Tree E Y D) := ⟨fun _ => .done (Classical.arbitrary D)⟩
  choose! next hnext using h
  exact ⟨next, hnext⟩

theorem average_not_intersection :
    let K : Unit → Unit → Unit → Unit → ℝ≥0 := fun _ _ _ _ => 1
    let p : Fin 3 → Unit → ℝ≥0 := fun f _ => if f = 0 then 1 / 2 else 1 / 4
    let q : Fin 3 → Bool := fun f => decide (f = 1)
    let α : Fin 3 → Bool := fun f => decide (f = 0)
    (∃ next : Bool → Unit → Tree Unit Unit Bool,
      ∑ a, (Tree.ask () (next a)).errorWeight K q (given α a p) ≤ 1 / 4) ∧ ¬ Admits K q p α (1 / 4) false () := by
  intro K p q α
  refine ⟨⟨fun _ _ => .done false, ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe]
    norm_num [Tree.errorWeight, predict, given, K, p, q, α, Fin.sum_univ_three]
  · have key (c : Tree Unit Unit Bool) (μ : Fin 3 → Unit → ℝ≥0) (h1 : 1 / 4 ≤ μ 1 ()) (h2 : 1 / 4 ≤ μ 2 ()) :
        1 / 4 ≤ c.errorWeight K q μ := by
      induction c generalizing μ with
      | done d =>
        cases d
        · simpa [Tree.errorWeight, Fin.sum_univ_three, q] using h1
        · simpa [Tree.errorWeight, Fin.sum_univ_three, q] using le_add_left h2
      | ask e next ih =>
        simpa [Tree.errorWeight] using ih () _ (by simpa [predict, K] using h1) (by simpa [predict, K] using h2)
    rintro ⟨next, h⟩
    have := (key (.ask () next) (given α false p) (by simp [given, α, p]) (by simp [given, α, p])).trans h
    rw [← NNReal.coe_le_coe] at this
    norm_num [given, α, p, Fin.sum_univ_three] at this

end Cascade.Inquiry.DisturbingTests.NoisyReadings
