import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# What worst-case errors, optimal acts and single losses determine

The closed balls that contain a set, under all metrics, determine the set (`eq_of_closedBall_iff`), and the optimal
acts in all two-act problems determine a law on a finite carrier (`law_eq_of_optimal_acts`).

For a set of reals with greatest lower bound `a` and least upper bound `b`, the worst-case error at `c` is
`(b - a) / 2 + |c - (a + b) / 2|` (`isLUB_abs_sub`).  Under a law the expected squared error at `c` is that at the mean
plus the squared distance from `c` to the mean (`sum_sq_loss`).

The laws with weights `p` at `0` and `1 - p` at `2`, `0 < p < 1`, have one support.  The optimum for squared loss is
`2 * (1 - p)`, which is neither value; the optima for zero–one loss are the values of greatest weight, and at equal
weights those for absolute loss are all of `[0, 2]` (`zero_two_optima`).

For a normal reading with variance one, `m * tanh (m * x)` is minimax over the means `{-m, m}` among measurable
estimators, and its values lie strictly between `-m` and `m` (`tanh_minimax`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering.LeastSupplies

open MeasureTheory ProbabilityTheory

/-! ## All metrics, all losses -/

theorem eq_of_closedBall_iff {X : Type} {G G' : Set X}
    (h : ∀ (_ : MetricSpace X) (c : X) (r : ℝ), G ⊆ Metric.closedBall c r ↔ G' ⊆ Metric.closedBall c r) : G = G' := by
  classical
  have key : ∀ G G' : Set X, (∀ (_ : MetricSpace X) (c : X) (r : ℝ),
      G ⊆ Metric.closedBall c r ↔ G' ⊆ Metric.closedBall c r) → G ⊆ G' := by
    intro G G' h x hx
    by_contra hx'
    -- `x` is at distance two from every other point, and the others are at distance one from each other
    let g : X → ℝ := fun z => if z = x then 3 / 2 else 1 / 2
    have hg : ∀ z, 0 < g z := fun z => by simp only [g]; split_ifs <;> norm_num
    let mX : MetricSpace X :=
      { dist := fun a b => if a = b then 0 else g a + g b
        dist_self := fun a => by simp
        dist_comm := fun a b => by simp only [eq_comm, add_comm]
        dist_triangle := fun a b c => by
          have ha := hg a; have hb := hg b; have hc := hg c
          split_ifs <;> grind
        eq_of_dist_eq_zero := fun {a b} e => by
          by_contra hab
          have ha := hg a; have hb := hg b
          simp only [if_neg hab] at e
          linarith }
    rcases G'.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · have := (h mX x (-1)).2 (Set.empty_subset _) hx
      simp at this
    · have hcx : c ≠ x := fun e => hx' (e ▸ hc)
      have := (h mX c 1).2 (fun z hz => ?_) hx
      · rw [Metric.mem_closedBall] at this
        change (if x = c then 0 else g x + g c) ≤ 1 at this
        simp only [g, if_neg hcx, if_neg hcx.symm, if_true] at this
        norm_num at this
      · have hzx : z ≠ x := fun e => hx' (e ▸ hz)
        rw [Metric.mem_closedBall]
        change (if z = c then 0 else g z + g c) ≤ 1
        simp only [g, if_neg hcx, if_neg hzx]
        split_ifs <;> norm_num
  exact (key _ _ h).antisymm (key _ _ fun m c r => (h m c r).symm)

theorem law_eq_of_optimal_acts {X : Type} [Fintype X] {p p' : X → ℝ} (hp : ∑ x, p x = 1) (hp' : ∑ x, p' x = 1)
    (h : ∀ (ℓ : X → Bool → ℝ) (a : Bool), (∀ b, ∑ x, p x * ℓ x a ≤ ∑ x, p x * ℓ x b) ↔
      ∀ b, ∑ x, p' x * ℓ x a ≤ ∑ x, p' x * ℓ x b) : p = p' := by
  classical
  funext x
  -- one act costs `t` always and the other costs one exactly at `x`
  have key : ∀ t : ℝ, t ≤ p x ↔ t ≤ p' x := fun t => by
    simpa [← Finset.sum_mul, hp, hp'] using h (fun z b => if b then t else if z = x then 1 else 0) true
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-! ## One metric, one loss -/

theorem isLUB_abs_sub {G : Set ℝ} {a b : ℝ} (ha : IsGLB G a) (hb : IsLUB G b) (c : ℝ) :
    IsLUB ((fun x => |x - c|) '' G) ((b - a) / 2 + |c - (a + b) / 2|) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := ha.1 hx; have h2 := hb.1 hx
    have h3 := le_abs_self (c - (a + b) / 2); have h4 := neg_abs_le (c - (a + b) / 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro r hr
    have h1 : c - r ≤ a := ha.2 fun x hx => by have := (abs_le.1 (hr ⟨x, hx, rfl⟩)).1; linarith
    have h2 : b ≤ c + r := hb.2 fun x hx => by have := (abs_le.1 (hr ⟨x, hx, rfl⟩)).2; linarith
    have : |c - (a + b) / 2| ≤ r - (b - a) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

theorem sum_sq_loss {ι : Type} (s : Finset ι) {w x : ι → ℝ} (hw : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (x i - c) ^ 2 =
      ∑ i ∈ s, w i * (x i - ∑ j ∈ s, w j * x j) ^ 2 + (c - ∑ j ∈ s, w j * x j) ^ 2 := by
  set μ := ∑ j ∈ s, w j * x j with hμ
  have e : ∀ d, ∑ i ∈ s, w i * (x i - d) ^ 2 = ∑ i ∈ s, w i * x i ^ 2 - 2 * d * μ + d ^ 2 := fun d => by
    rw [hμ, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_one (d ^ 2), ← hw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, e]; ring

theorem zero_two_optima {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (c : ℝ) :
    ((∀ d, p * (0 - c) ^ 2 + (1 - p) * (2 - c) ^ 2 ≤ p * (0 - d) ^ 2 + (1 - p) * (2 - d) ^ 2) ↔ c = 2 * (1 - p)) ∧
    2 * (1 - p) ∉ ({0, 2} : Set ℝ) ∧
    ((∀ d : ℝ, (if c = 0 then 0 else p) + (if c = 2 then 0 else 1 - p) ≤
        (if d = 0 then 0 else p) + (if d = 2 then 0 else 1 - p)) ↔ c = 0 ∧ 1 - p ≤ p ∨ c = 2 ∧ p ≤ 1 - p) ∧
    ((∀ d : ℝ, 1 / 2 * |0 - c| + 1 / 2 * |2 - c| ≤ 1 / 2 * |0 - d| + 1 / 2 * |2 - d|) ↔ c ∈ Set.Icc 0 2) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ?_, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, fun h d => ?_⟩⟩
  · have := h (2 * (1 - p))
    nlinarith [sq_nonneg (c - 2 * (1 - p))]
  · rintro rfl d; nlinarith [sq_nonneg (d - 2 * (1 - p))]
  · rintro (h | h) <;> simp at h <;> linarith
  · have h2 := h 0; have h3 := h 2
    by_cases hc : c = 0
    · subst hc; norm_num at h3; exact .inl ⟨rfl, by linarith⟩
    · by_cases hc' : c = 2
      · subst hc'; norm_num at h2; exact .inr ⟨rfl, by linarith⟩
      · norm_num [hc, hc'] at h2; linarith
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) d <;> split_ifs <;> simp_all <;> linarith
  · have := h 1
    norm_num at this
    constructor
    · by_contra hc; push Not at hc; rw [abs_of_neg hc, abs_of_pos (by linarith)] at this; linarith
    · by_contra hc; push Not at hc; rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at this; linarith
  · rw [zero_sub, abs_neg, abs_of_nonneg h.1, abs_of_nonneg (by linarith [h.2])]
    have h2 := neg_abs_le (0 - d); have h3 := le_abs_self (2 - d)
    linarith

/-! ## Two normal hypotheses -/

/-- The expected squared error of the estimator `δ` when the reading is normal with mean `θ` and variance one. -/
noncomputable def risk (δ : ℝ → ℝ) (θ : ℝ) : ENNReal := ∫⁻ x, ENNReal.ofReal ((δ x - θ) ^ 2) ∂gaussianReal θ 1

theorem tanh_minimax {m : ℝ} (hm : 0 < m) :
    (∀ x, |m * Real.tanh (m * x)| < m) ∧
    risk (fun x => m * Real.tanh (m * x)) (-m) = risk (fun x => m * Real.tanh (m * x)) m ∧
    ∀ δ : ℝ → ℝ, Measurable δ →
      risk (fun x => m * Real.tanh (m * x)) (-m) + risk (fun x => m * Real.tanh (m * x)) m ≤
        risk δ (-m) + risk δ m ∧
      risk (fun x => m * Real.tanh (m * x)) m ≤ max (risk δ (-m)) (risk δ m) := by
  set t : ℝ → ℝ := fun x => m * Real.tanh (m * x) with ht
  have htm : Measurable t := by
    have : Continuous fun x : ℝ => Real.tanh (m * x) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact (by fun_prop : Continuous _).div (by fun_prop) fun x => (Real.cosh_pos _).ne'
    exact (continuous_const.mul this).measurable
  have heq : risk t (-m) = risk t m := by
    rw [risk, ← gaussianReal_map_neg, lintegral_map (by fun_prop) measurable_neg, risk]
    refine lintegral_congr fun x => congrArg _ ?_
    simp only [ht, mul_neg, Real.tanh_neg]; ring
  refine ⟨fun x => ?_, heq, fun δ hδ => ?_⟩
  · rw [abs_mul, abs_of_pos hm]
    exact mul_lt_of_lt_one_right hm (Real.abs_tanh_lt_one _)
  have hr : ∀ δ : ℝ → ℝ, Measurable δ → risk δ (-m) + risk δ m = ∫⁻ x, ENNReal.ofReal
      (gaussianPDFReal (-m) 1 x * (δ x - -m) ^ 2 + gaussianPDFReal m 1 x * (δ x - m) ^ 2) := by
    intro δ hδ
    simp only [risk, gaussianReal_of_var_ne_zero _ one_ne_zero]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun x => ?_
    have h1 := gaussianPDFReal_nonneg (-m) 1 x; have h2 := gaussianPDFReal_nonneg m 1 x
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
    rfl
  have hsum : risk t (-m) + risk t m ≤ risk δ (-m) + risk δ m := by
    rw [hr t htm, hr δ hδ]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have h1 := gaussianPDFReal_nonneg (-m) 1 x; have h2 := gaussianPDFReal_nonneg m 1 x
    -- `t x` is the mean of the two hypotheses weighted by their densities at `x`
    have hmean : (gaussianPDFReal (-m) 1 x + gaussianPDFReal m 1 x) * t x =
        m * (gaussianPDFReal m 1 x - gaussianPDFReal (-m) 1 x) := by
      have e1 : -(x - m) ^ 2 / (2 * 1) = -(x ^ 2 + m ^ 2) / 2 + m * x := by ring
      have e2 : -(x - -m) ^ 2 / (2 * 1) = -(x ^ 2 + m ^ 2) / 2 + -(m * x) := by ring
      have := Real.exp_pos (m * x); have := Real.exp_pos (-(m * x))
      simp only [gaussianPDFReal, NNReal.coe_one, e1, e2, Real.exp_add, ht, Real.tanh_eq]
      field_simp
      ring
    nlinarith [mul_nonneg (add_nonneg h1 h2) (sq_nonneg (δ x - t x))]
  refine ⟨hsum, ?_⟩
  rw [heq] at hsum
  by_contra hlt
  obtain ⟨h1, h2⟩ := max_lt_iff.1 (not_le.1 hlt)
  exact absurd hsum (not_le.2 (ENNReal.add_lt_add h1 h2))

end Cascade.Observation.Filtering.LeastSupplies
