import CascadeMemory.Inquiry.DisturbingTests.NoisyReadings
import CascadeMemory.Observation.Calibration.GradedLoss

/-!
# Comparing first tests with noisy readings

With noisy readings a first test can serve every two-valued question about the original as well as another does,
under every weighting of the originals, and serve the full question worse (`Gap.boolean_not_all`).  Some plan that
starts with the other test then has answer probabilities, given the original, that no random relabelling of the answers
of a plan starting with the first gives (`Gap.not_garbles`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.NoisyReadings

open Cascade.Observation.Filtering (predict)
open scoped NNReal
open BoundedDisturbance (Tree)

section KnownEffects
variable {F X Y E D : Type} [Fintype X] [DecidableEq X] [Fintype F] [Fintype Y] [DecidableEq D]

/-- Noisy readings with law `ρ` and certain effects `T`. -/
def withEffect (ρ : E → X → Y → ℝ≥0) (T : E → X → X) (e : E) (x : X) (y : Y) (x' : X) : ℝ≥0 :=
  if x' = T e x then ρ e x y else 0

/-- The original `f` has weight `w f` and is in state `σ f`. -/
def placed (σ : F → X) (w : F → ℝ≥0) (f : F) (x : X) : ℝ≥0 := if x = σ f then w f else 0

theorem error_test_placed (ρ : E → X → Y → ℝ≥0) (T : E → X → X) (q : F → D) (e : E) (next : Y → Tree E Y D) (σ : F → X)
    (w : F → ℝ≥0) : (Tree.ask e next).errorWeight (withEffect ρ T) q (placed σ w) =
      ∑ y, (next y).errorWeight (withEffect ρ T) q (placed (fun f => T e (σ f)) fun f => w f * ρ e (σ f) y) := by
  refine Finset.sum_congr rfl fun y _ => congrArg _ (funext₂ fun f x' => ?_)
  simp only [predict, placed, withEffect]
  rw [Finset.sum_eq_single (σ f) (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem error_decide_placed (K : E → X → Y → X → ℝ≥0) (q : F → D) (d : D) (σ : F → X) (w : F → ℝ≥0) :
    (Tree.done d).errorWeight K q (placed σ w) = ∑ f, if q f = d then 0 else w f :=
  Finset.sum_congr rfl fun f _ => by split <;> simp [placed]

end KnownEffects

section Answers
variable {F X Y E : Type} [Fintype X] [Fintype F] [Fintype Y]

theorem error_map {A : Type*} {D : Type} [Fintype A] [DecidableEq A] [DecidableEq D] (K : E → X → Y → X → ℝ≥0)
    (q : F → D) (σ : A → D) (c : Tree E Y A) (μ : F → X → ℝ≥0) :
    (c.map σ).errorWeight K q μ = ∑ f, ∑ a, (∑ x, μ f x * c.chance K x a) * if σ a = q f then 0 else 1 := by
  induction c generalizing μ with
  | done b =>
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Tree.chance, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    by_cases h : σ b = q f
    · simp [h]
    · simp [h, Ne.symm h]
  | ask e next ih =>
    have key (ν : X → ℝ≥0) (a : A) : ∑ x, ν x * (Tree.ask e next).chance K x a =
        ∑ y, ∑ x', predict (fun x x' => K e x y x') ν x' * (next y).chance K x' a := by
      simp only [Tree.chance, predict, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    refine (Finset.sum_congr rfl fun y _ => ih y _).trans ?_
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun f _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun a _ => by rw [key, Finset.sum_mul]))

end Answers

namespace Gap

/-- One of three originals, not yet flagged, flagged, or spent. -/
inductive State | fresh (i : Fin 3) | flagged (i : Fin 3) | spent
  deriving DecidableEq, Fintype

/-- `flag` shows nothing and flags; `read` reads a fresh original and spends it; `is m` asks a fresh or a flagged one
whether it is `m`, and spends it. -/
inductive Test | flag | read | is (m : Fin 3)

def effect : Test → State → State
  | .flag, .fresh i => .flagged i
  | .read, .fresh _ => .spent
  | .is _, _ => .spent
  | _, s => s

/-- `read` is right with probability `3/4`, and `is m` with probability `7/8` (`1` for yes, `0` for no); otherwise the
reading is always `0`. -/
noncomputable def law : Test → State → Fin 3 → ℝ≥0
  | .read, .fresh i, y => if y = i then 3 / 4 else 1 / 8
  | .is m, .fresh i, y | .is m, .flagged i, y => if y = 2 then 0 else if (y = 1 ↔ i = m) then 7 / 8 else 1 / 8
  | _, _, y => if y = 0 then 1 else 0

noncomputable abbrev kernel := withEffect law effect

theorem exists_decide_le {D : Type} [DecidableEq D] (q : Fin 3 → D) (c : Tree Test (Fin 3) D) (w : Fin 3 → ℝ≥0) :
    ∃ d, (∑ f, if q f = d then 0 else w f) ≤ c.errorWeight kernel q (placed (fun _ => .spent) w) := by
  induction c generalizing w with
  | done d => exact ⟨d, (error_decide_placed ..).ge⟩
  | ask e next ih =>
    obtain ⟨d, hd⟩ := ih 0 w
    refine ⟨d, hd.trans ?_⟩
    rw [error_test_placed]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin 3)))
    cases e <;> simp [effect, law]

theorem one_le_error_flagged (c : Tree Test (Fin 3) (Fin 3)) :
    1 ≤ c.errorWeight kernel id (placed .flagged fun _ => 1) := by
  induction c with
  | done d =>
    rw [error_decide_placed]
    fin_cases d <;> simp [Fin.sum_univ_three]
  | ask e next ih =>
    rw [error_test_placed]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin 3)))
    cases e with
    | flag => simpa [effect, law] using ih 0
    | read => simpa [effect, law] using ih 0
    | is m =>
      obtain ⟨d, hd⟩ := exists_decide_le id (next 0) fun f => 1 * law (.is m) (.flagged f) 0
      refine le_trans ?_ hd
      rw [← NNReal.coe_le_coe]
      fin_cases m <;> fin_cases d <;> norm_num [Fin.sum_univ_three, law]

theorem boolean_not_all :
    (∀ (q : Fin 3 → Bool) (w : Fin 3 → ℝ≥0) (next : Fin 3 → Tree Test (Fin 3) Bool), ∃ next',
      (Tree.ask .flag next').errorWeight kernel q (placed .fresh w) ≤
        (Tree.ask .read next).errorWeight kernel q (placed .fresh w)) ∧
    ∃ next : Fin 3 → Tree Test (Fin 3) (Fin 3), ∀ next',
      (Tree.ask .read next).errorWeight kernel id (placed .fresh fun _ => 1) <
        (Tree.ask .flag next').errorWeight kernel id (placed .fresh fun _ => 1) := by
  constructor
  · intro q w next
    choose d hd using fun y => exists_decide_le q (next y) fun f => w f * law .read (.fresh f) y
    have hr : ∑ f, ∑ y, (if q f = d y then 0 else w f * law .read (.fresh f) y) ≤
        (Tree.ask .read next).errorWeight kernel q (placed .fresh w) := by
      rw [error_test_placed, Finset.sum_comm]
      exact Finset.sum_le_sum fun y _ => hd y
    have hflag (c : Tree Test (Fin 3) Bool) :
        (Tree.ask .flag fun y => if y = 0 then c else .done true).errorWeight kernel q (placed .fresh w) =
          c.errorWeight kernel q (placed .flagged w) := by
      simp [error_test_placed, error_decide_placed, Fin.sum_univ_three, effect, law]
    suffices ∃ c : Tree Test (Fin 3) Bool, c.errorWeight kernel q (placed .flagged w) ≤
        ∑ f, ∑ y, if q f = d y then 0 else w f * law .read (.fresh f) y from
      this.elim fun c hc => ⟨_, (hflag c).trans_le (hc.trans hr)⟩
    by_cases hd' : ∃ b, ∀ y, d y = b
    · obtain ⟨b, hb⟩ := hd'
      refine ⟨.done b, (error_decide_placed ..).trans_le (Finset.sum_le_sum fun f _ => ?_)⟩
      by_cases h : q f = b
      · simp [h]
      · simp only [hb, h, if_false, ← Finset.mul_sum]
        refine le_mul_of_one_le_right zero_le ?_
        rw [← NNReal.coe_le_coe]
        fin_cases f <;> norm_num [Fin.sum_univ_three, law]
    by_cases hq : ∃ b, ∀ f, q f = b
    · obtain ⟨b, hb⟩ := hq
      exact ⟨.done b, by simp [error_decide_placed, hb]⟩
    obtain ⟨m, b, hm⟩ : ∃ m b, ∀ f, q f = if f = m then b else !b := by
      clear * - hq; revert q; decide
    refine ⟨.ask (.is m) fun y => .done (if y = 1 then b else !b), ?_⟩
    simp only [error_test_placed, error_decide_placed]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun f _ => ?_
    push Not at hd'
    obtain ⟨y, hy⟩ := hd' (q f)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ y))
    rw [if_neg (Ne.symm hy)]
    refine le_trans (b := w f * (1 / 8)) (le_of_eq ?_) (mul_le_mul_right ?_ _)
    · by_cases h : f = m <;> cases b <;> simp [hm, h, Fin.sum_univ_three, law]
    · rw [← NNReal.coe_le_coe]
      simp only [law]; split <;> norm_num
  · refine ⟨.done, fun next' => lt_of_lt_of_le ?_ ((one_le_error_flagged (next' 0)).trans ?_)⟩
    · simp only [error_test_placed, error_decide_placed]
      rw [← NNReal.coe_lt_coe]
      norm_num [Fin.sum_univ_three, law]
    · rw [error_test_placed]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin 3)))
      simp [effect, law]

/-- The probability that the plan `c` answers `a` when the original is `f`. -/
noncomputable def answerLaw {A : Type*} [DecidableEq A] (c : Tree Test (Fin 3) A) : Matrix (Fin 3) A ℝ :=
  fun f a => c.chance kernel (.fresh f) a

theorem error_map_eq_answerLaw {A : Type*} [Fintype A] [DecidableEq A] (σ : A → Fin 3) (c : Tree Test (Fin 3) A) :
    ((c.map σ).errorWeight kernel id (placed .fresh fun _ => 1) : ℝ) =
      ∑ f, ∑ a, answerLaw c f a * if σ a = f then 0 else 1 := by
  rw [error_map]
  have h (f : Fin 3) (a : A) : ∑ x, placed .fresh (fun _ => 1) f x * c.chance kernel x a =
      c.chance kernel (.fresh f) a := by
    simp [placed]
  simp only [h, answerLaw, NNReal.coe_sum, NNReal.coe_mul, id]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => by split <;> simp

theorem not_garbles : ∃ next : Fin 3 → Tree Test (Fin 3) (Fin 3), ∀ (A : Type*) [Fintype A] [DecidableEq A]
    (next' : Fin 3 → Tree Test (Fin 3) A),
    ¬ Observation.Calibration.Garbles (answerLaw (.ask .flag next')) (answerLaw (.ask .read next)) := by
  obtain ⟨next, h⟩ := boolean_not_all.2
  refine ⟨next, fun A _ _ next' hG => ?_⟩
  obtain ⟨σ, hσ⟩ := (Observation.Calibration.garbles_iff_forall_loss _ _).1 hG (Fin 3)
    (fun a f => if a = f then 0 else 1) id
  refine (h fun y => (next' y).map σ).not_ge ?_
  have hr := error_map_eq_answerLaw id (.ask .read next)
  rw [Tree.map_id] at hr
  exact NNReal.coe_le_coe.1 ((error_map_eq_answerLaw σ (.ask .flag next')).trans_le (hσ.trans_eq hr.symm))

end Gap
end Cascade.Inquiry.DisturbingTests.NoisyReadings
