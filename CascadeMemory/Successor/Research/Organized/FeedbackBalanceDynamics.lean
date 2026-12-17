import Research.Organized.FeedbackBalance

open B3A08.Feedback (SlopeAgg)

/-!
# Scalar feedback balances: contraction, boundary examples and evolution laws

Cards x527arm2, hdrgc9p4, y4wak78q (B3-A08).  The loop balance at drive `u` is `p s = t (u - h s)`.
What only the `lab/formal-rr18-coverage` version of `Research/Organized/FeedbackBalance.lean` held:
the `Contraction`, `ZeroMargin`, `NegMargin` and `Evolution` sections.  `SlopeAgg` is
`B3A08.Feedback.SlopeAgg`; its lemmas `bijective` and `abs_le` and the `Fibre` section (snsqw6x9) are
in `Research/Organized/FeedbackBalance.lean`.

* `Contraction.*` (x527arm2): with `p` of lower slope `m > 0`, `t` `Λ`-Lipschitz, `h ≥ 0`, `Λ h < m`,
  `Φ s = p⁻¹ (t (u - h s))` is a `Λ h / m`-contraction whose fixed points are exactly the balances;
  there is exactly one balance and `|Φ^[n] s₀ - s*| ≤ (Λ h / m)^n |s₀ - s*|`.
* `ZeroMargin.*`, `NegMargin.*` (hdrgc9p4): `p s = s + s³` (lower slope 1), `t y = -y`, `h = 1`: a unique
  balance at every drive, but the response is not bounded by any `L |u|` near `0`; `p s = s`, `t y = -2y`:
  unique balance `s = 2u`.
* `Evolution.*` (y4wak78q): for the balance `s = 2(u - s)`, the iteration `s ↦ 2(u - s)` satisfies
  `s_n - s* = (-2)^n (s₀ - s*)`, while `s(τ) = s* + (s₀ - s*) exp(-3τ)` solves `ds/dτ = 2u - 3s`, tends to `s*`,
  and is the only solution with that initial value.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.FeedbackBalance

noncomputable section

/-! ## Two-sided small gain: a convergent iteration (x527arm2) -/

namespace Contraction

variable {p t : ℝ → ℝ} {m Λ h : ℝ}

/-- The inverse of a pooled response with lower slope `m`. -/
def pinv (hS : SlopeAgg p m) : ℝ → ℝ := (Equiv.ofBijective p (SlopeAgg.bijective hS)).symm

theorem p_pinv (hS : SlopeAgg p m) (y : ℝ) : p (pinv hS y) = y :=
  (Equiv.ofBijective p (SlopeAgg.bijective hS)).apply_symm_apply y

theorem pinv_p (hS : SlopeAgg p m) (s : ℝ) : pinv hS (p s) = s :=
  (Equiv.ofBijective p (SlopeAgg.bijective hS)).symm_apply_apply s

/-- `p⁻¹` is `1/m`-Lipschitz. -/
theorem pinv_lip (hS : SlopeAgg p m) (a b : ℝ) : m * |pinv hS a - pinv hS b| ≤ |a - b| := by
  have := SlopeAgg.abs_le hS (pinv hS a) (pinv hS b)
  rwa [p_pinv hS, p_pinv hS] at this

/-- The iteration map. -/
def Φ (hS : SlopeAgg p m) (t : ℝ → ℝ) (h u : ℝ) (s : ℝ) : ℝ := pinv hS (t (u - h * s))

/-- **Fixed points of `Φ` are exactly the balances.** -/
theorem fixed_iff_balance (hS : SlopeAgg p m) (u s : ℝ) :
    Φ hS t h u s = s ↔ p s = t (u - h * s) := by
  constructor
  · intro e
    have hp : p (Φ hS t h u s) = t (u - h * s) := p_pinv hS _
    rw [e] at hp
    exact hp
  · intro e; unfold Φ; rw [← e, pinv_p hS]

/-- **`Φ` is a `Λ h / m`-contraction.** -/
theorem contraction (hS : SlopeAgg p m) (hL : ∀ x y, |t x - t y| ≤ Λ * |x - y|) (hh : 0 ≤ h)
    (u s s' : ℝ) : |Φ hS t h u s - Φ hS t h u s'| ≤ (Λ * h / m) * |s - s'| := by
  have hm := hS.pos
  have h1 := pinv_lip hS (t (u - h * s)) (t (u - h * s'))
  have h2 := hL (u - h * s) (u - h * s')
  have h3 : |u - h * s - (u - h * s')| = h * |s - s'| := by
    rw [show u - h * s - (u - h * s') = h * (s' - s) by ring, abs_mul, abs_of_nonneg hh, abs_sub_comm]
  rw [h3] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  unfold Φ
  nlinarith [abs_nonneg (pinv hS (t (u - h * s)) - pinv hS (t (u - h * s')))]

/-- **Geometric convergence to any balance.** -/
theorem iterate_rate (hS : SlopeAgg p m) (hL : ∀ x y, |t x - t y| ≤ Λ * |x - y|) (hh : 0 ≤ h)
    (u s₀ sstar : ℝ) (hstar : p sstar = t (u - h * sstar)) (n : ℕ) :
    |(Φ hS t h u)^[n] s₀ - sstar| ≤ (Λ * h / m) ^ n * |s₀ - sstar| := by
  have hfix := (fixed_iff_balance hS u sstar).2 hstar
  have hq : 0 ≤ Λ * h / m := by
    have := contraction hS hL hh u 1 0
    have hpos : (0 : ℝ) ≤ |Φ hS t h u 1 - Φ hS t h u 0| := abs_nonneg _
    have : 0 ≤ (Λ * h / m) * |(1 : ℝ) - 0| := le_trans hpos this
    simpa using this
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc |Φ hS t h u ((Φ hS t h u)^[n] s₀) - sstar|
        = |Φ hS t h u ((Φ hS t h u)^[n] s₀) - Φ hS t h u sstar| := by rw [hfix]
      _ ≤ (Λ * h / m) * |(Φ hS t h u)^[n] s₀ - sstar| := contraction hS hL hh u _ _
      _ ≤ (Λ * h / m) * ((Λ * h / m) ^ n * |s₀ - sstar|) := mul_le_mul_of_nonneg_left ih hq
      _ = (Λ * h / m) ^ (n + 1) * |s₀ - sstar| := by ring

/-- **Exactly one balance under two-sided small gain** (Banach). -/
theorem existsUnique_balance (hS : SlopeAgg p m) (hL : ∀ x y, |t x - t y| ≤ Λ * |x - y|)
    (hΛ : 0 ≤ Λ) (hh : 0 ≤ h) (hsmall : Λ * h < m) (u : ℝ) :
    ∃! s, p s = t (u - h * s) := by
  have hm := hS.pos
  have hq0 : 0 ≤ Λ * h / m := div_nonneg (mul_nonneg hΛ hh) hm.le
  have hq1 : Λ * h / m < 1 := (div_lt_one hm).2 hsmall
  have hlip : LipschitzWith (Real.toNNReal (Λ * h / m)) (Φ hS t h u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hq0]
    exact contraction hS hL hh u x y
  have hK : Real.toNNReal (Λ * h / m) < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; simpa using hq1
  have hC : ContractingWith (Real.toNNReal (Λ * h / m)) (Φ hS t h u) := ⟨hK, hlip⟩
  refine ⟨ContractingWith.fixedPoint _ hC, (fixed_iff_balance hS u _).1
    (ContractingWith.fixedPoint_isFixedPt hC), fun s hs => ?_⟩
  exact ContractingWith.fixedPoint_unique hC ((fixed_iff_balance hS u s).2 hs)

end Contraction

/-! ## Unique balances on and beyond the slope boundary (hdrgc9p4) -/

namespace ZeroMargin

def p (s : ℝ) : ℝ := s + s ^ 3
def t (y : ℝ) : ℝ := -y

/-- `p` has lower slope `1`: the difference quotient is `1 + a² + ab + b² ≥ 1`. -/
theorem p_slope : SlopeAgg p 1 where
  pos := one_pos
  cont := by unfold p; fun_prop
  slope := fun s r hsr => by
    unfold p
    have : 0 ≤ (r - s) * (r ^ 2 + r * s + s ^ 2) := by
      apply mul_nonneg (by linarith)
      nlinarith [sq_nonneg (r + s), sq_nonneg r, sq_nonneg s]
    nlinarith

/-- The target `t y = -y` has downward slope exactly `1`, so with `h = 1` the margin `m - c h` is `0`. -/
theorem t_downward (x y : ℝ) (hxy : x ≤ y) : t y - t x = -(1 * (y - x)) := by unfold t; ring

theorem balance_iff (u s : ℝ) : p s = t (u - 1 * s) ↔ s ^ 3 = -u := by
  unfold p t; constructor <;> intro h <;> linarith

/-- **A unique balance at every drive.** -/
theorem existsUnique (u : ℝ) : ∃! s, p s = t (u - 1 * s) := by
  simp only [balance_iff]
  have hmono : StrictMono (fun s : ℝ => s ^ 3) := Odd.strictMono_pow (by decide)
  have hcont : Continuous (fun s : ℝ => s ^ 3) := by fun_prop
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := -(|u| + 1)) (b := |u| + 1) (f := fun s : ℝ => s ^ 3)
    (by linarith [abs_nonneg u]) hcont.continuousOn (by
      constructor
      · have h1 : (-(|u| + 1)) ^ 3 = -((|u| + 1) ^ 3) := by ring
        have h2 : |u| + 1 ≤ (|u| + 1) ^ 3 := by
          nlinarith [abs_nonneg u, sq_nonneg (|u| + 1)]
        show (-(|u| + 1)) ^ 3 ≤ -u
        rw [h1]; linarith [neg_abs_le (-u), abs_neg u, le_abs_self u, neg_abs_le u]
      · have h2 : |u| + 1 ≤ (|u| + 1) ^ 3 := by
          nlinarith [abs_nonneg u, sq_nonneg (|u| + 1)]
        show -u ≤ (|u| + 1) ^ 3
        linarith [neg_le_abs u])
  exact ⟨s, hs, fun s' hs' => hmono.injective (hs'.trans hs.symm)⟩

/-- **No bound `|s| ≤ L |u|` near zero**: the response is not Lipschitz at drive `0`
(compare `u = -ε³`, `s = ε`). -/
theorem not_lipschitz_at_zero :
    ¬ ∃ L δ : ℝ, 0 < δ ∧ ∀ u s, |u| < δ → p s = t (u - 1 * s) → |s| ≤ L * |u| := by
  rintro ⟨L, δ, hδ, hb⟩
  set ε := min (1 / 2) (min (δ / 2) (1 / (2 * (|L| + 1)))) with hε
  have hL1 : 0 < |L| + 1 := by linarith [abs_nonneg L]
  have hε0 : 0 < ε := by
    apply lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεL : ε ≤ 1 / (2 * (|L| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hcube : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
  have hu : |-(ε ^ 3)| < δ := by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith
  have hbal : p ε = t (-(ε ^ 3) - 1 * ε) := (balance_iff _ _).2 (by ring)
  have := hb _ _ hu hbal
  rw [abs_neg, abs_of_pos hε0, abs_of_pos (by positivity)] at this
  -- ε ≤ L ε³ ≤ |L| ε³ < ε
  have h1 : L * ε ^ 3 ≤ |L| * ε ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
  have h2 : (|L| + 1) * ε ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hεL
    nlinarith
  have h3 : |L| * ε ^ 3 < ε := by
    have : ε ^ 2 ≤ ε := by nlinarith
    have : |L| * ε ^ 2 < 1 := by nlinarith [abs_nonneg L]
    have : |L| * ε ^ 3 = (|L| * ε ^ 2) * ε := by ring
    nlinarith
  linarith

end ZeroMargin

namespace NegMargin

/-- `p s = s` (slope `1`), `t y = -2y` (downward slope `2`), `h = 1`: margin `1 - 2 < 0`, yet the balance
is unique and globally Lipschitz, `s = 2u`. -/
theorem balance_iff (u s : ℝ) : s = -2 * (u - 1 * s) ↔ s = 2 * u := by
  constructor <;> intro h <;> linarith

/-- **A unique balance at every drive**, despite the negative margin. -/
theorem existsUnique (u : ℝ) : ∃! s : ℝ, s = -2 * (u - 1 * s) :=
  ⟨2 * u, (balance_iff u _).2 rfl, fun s hs => (balance_iff u s).1 hs⟩

theorem lipschitz (u u' s s' : ℝ) (hs : s = -2 * (u - 1 * s)) (hs' : s' = -2 * (u' - 1 * s')) :
    |s - s'| ≤ 2 * |u - u'| := by
  rw [(balance_iff u s).1 hs, (balance_iff u' s').1 hs', ← mul_sub, abs_mul]
  norm_num

end NegMargin

/-! ## One balance, opposite evolution laws (y4wak78q) -/

namespace Evolution

/-- The balance of `s = 2 (u - s)` is `s* = 2u/3`. -/
theorem balance_iff (u s : ℝ) : s = 2 * (u - s) ↔ s = 2 * u / 3 := by
  constructor <;> intro h <;> linarith

/-- The iteration `s ↦ 2 (u - s)`. -/
def step (u s : ℝ) : ℝ := 2 * (u - s)

/-- **The iteration multiplies the error by `-2`.** -/
theorem iterate_error (u s₀ : ℝ) (n : ℕ) :
    (step u)^[n] s₀ - 2 * u / 3 = (-2) ^ n * (s₀ - 2 * u / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, pow_succ]
    linear_combination (-2) * ih

/-- **It diverges from every non-equilibrium start.** -/
theorem iterate_diverges (u s₀ : ℝ) (hs : s₀ ≠ 2 * u / 3) :
    Filter.Tendsto (fun n => |(step u)^[n] s₀ - 2 * u / 3|) Filter.atTop Filter.atTop := by
  simp only [iterate_error, abs_mul, abs_pow]
  norm_num
  apply Filter.Tendsto.atTop_mul_const (abs_pos.2 (sub_ne_zero.2 hs))
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The relaxation `s(τ) = s* + (s₀ - s*) exp(-3τ)`. -/
def relax (u s₀ τ : ℝ) : ℝ := 2 * u / 3 + (s₀ - 2 * u / 3) * Real.exp (-3 * τ)

/-- **It solves `ds/dτ = 2u - 3s`.** -/
theorem relax_deriv (u s₀ τ : ℝ) : HasDerivAt (relax u s₀) (2 * u - 3 * relax u s₀ τ) τ := by
  unfold relax
  have h1 : HasDerivAt (fun τ => Real.exp (-3 * τ)) (Real.exp (-3 * τ) * (-3)) τ := by
    have := ((hasDerivAt_id τ).const_mul (-3 : ℝ)).exp
    convert this using 1
    all_goals simp
  have := (h1.const_mul (s₀ - 2 * u / 3)).const_add (2 * u / 3)
  convert this using 1
  ring

theorem relax_zero (u s₀ : ℝ) : relax u s₀ 0 = s₀ := by simp [relax]

/-- **It converges to the balance.** -/
theorem relax_tendsto (u s₀ : ℝ) :
    Filter.Tendsto (relax u s₀) Filter.atTop (nhds (2 * u / 3)) := by
  unfold relax
  have h : Filter.Tendsto (fun τ : ℝ => Real.exp (-3 * τ)) Filter.atTop (nhds 0) := by
    have := Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (show (-3 : ℝ) < 0 by norm_num))
    simpa [Function.comp_def] using this
  simpa using (h.const_mul (s₀ - 2 * u / 3)).const_add (2 * u / 3)

/-- **Uniqueness**: any solution of `ds/dτ = 2u - 3s` on the whole line is the relaxation with its own
initial value. -/
theorem relax_unique (u : ℝ) (s : ℝ → ℝ) (hs : ∀ τ, HasDerivAt s (2 * u - 3 * s τ) τ) (τ : ℝ) :
    s τ = relax u (s 0) τ := by
  let g : ℝ → ℝ := fun τ => (s τ - 2 * u / 3) * Real.exp (3 * τ)
  have hg : ∀ τ, HasDerivAt g 0 τ := by
    intro τ
    have he : HasDerivAt (fun τ => Real.exp (3 * τ)) (Real.exp (3 * τ) * 3) τ := by
      have := ((hasDerivAt_id τ).const_mul (3 : ℝ)).exp
      convert this using 1
      all_goals simp
    have := ((hs τ).sub_const (2 * u / 3)).mul he
    convert this using 1
    ring
  have hconst : g τ = g 0 := is_const_of_deriv_eq_zero
    (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) τ 0
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hconst
  unfold relax
  have hpos : Real.exp (3 * τ) ≠ 0 := (Real.exp_pos _).ne'
  have hinv : Real.exp (-3 * τ) * Real.exp (3 * τ) = 1 := by
    rw [← Real.exp_add]; simp
  have : s τ - 2 * u / 3 = (s 0 - 2 * u / 3) * Real.exp (-3 * τ) := by
    calc (s τ - 2 * u / 3) = (s τ - 2 * u / 3) * Real.exp (3 * τ) * Real.exp (-3 * τ) := by
          rw [mul_assoc, mul_comm (Real.exp (3 * τ)), hinv, mul_one]
      _ = (s 0 - 2 * u / 3) * Real.exp (-3 * τ) := by rw [hconst]
  linarith

end Evolution

end

end RR18.FeedbackBalance
