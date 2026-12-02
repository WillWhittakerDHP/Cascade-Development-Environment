import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ASIMath.Rate

/-!
# ASIMath.RealRate — the rate-bound law over ℝ: Lipschitz, continuity, exact crossing times

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Depends on Mathlib (pinned `v4.35.0`) for the real numbers, Lipschitz maps and the intermediate value
theorem; the generic `ASIMath.Rate` is unchanged and its statements are reused at `K = ℝ`.

## What the real-analysis layer adds (and why ℚ cannot supply it)

`ASIMath.Rate` is order/field-only: it uses no completeness, so `RBoundLaw ch ρ` gives *lower bounds*
on exit time (`exit_lower_bound`, `enter_lower_bound`) but never the existence of an exit time.  Over
ℝ the rate bound is a Lipschitz hypothesis, hence continuity, hence (completeness) exact crossing
times:

* `rbound_iff_lipschitzOnWith` — for `0 ≤ ρ`, `(RBoundLaw ch ρ).Adm a b p` is exactly Mathlib's
  `LipschitzOnWith ρ.toNNReal (ch ∘ p) (Set.Icc a b)`: the supplied regularity law *is* Lipschitz
  regularity on the segment (the correspondence with the Lipschitz-extension sources).
* `RBoundLaw.continuousOn` — an admissible segment's scalar readout is continuous.
* `RBoundLaw.exists_first_crossing` — **exact first crossing time.**  If the readout starts strictly
  below the threshold `θ` and ends at or above it, there is a time `τ ∈ (a, b]` at which the readout
  equals `θ`, it is strictly below `θ` before `τ`, and `(θ − ch (p a)) ≤ ρ·(τ − a)`.  So the duration
  for which "readout < θ" is maintained is a real number `τ − a`, bounded below by the margin/rate
  quotient, and *attained*.
* `rat_crossing_fails` (from `sq_rbound_rat`, `no_rational_first_crossing`) — the same conclusion is false over ℚ for an admissible segment (a
  genuine failure of the order-only statement, not a technicality): `t ↦ t²` crosses `2`
  at no rational time.
* `lipschitz_extend` — scalar Lipschitz extension (Mathlib `LipschitzOnWith.extend_real`) for a
  rate-bounded scalar readout.  It extends the *scalar readout only*; it does **not** construct a
  jointly formed trace (see the counterexample in `ASIInterp.ThermalR`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

section Real
variable {V : Type*} {ch : V → ℝ} {ρ : ℝ} {a b : ℝ} {p : ℝ → V}

/-- The rate-bound law as an explicit absolute-value inequality. -/
theorem rbound_iff_abs :
    (RBoundLaw ch ρ).Adm a b p ↔
      ∀ s t, a ≤ s → s ≤ t → t ≤ b → |ch (p t) - ch (p s)| ≤ ρ * (t - s) := by
  constructor
  · intro h s t hs hst ht
    obtain ⟨h1, h2⟩ := h s t hs hst ht
    exact abs_le.2 ⟨by linarith, h1⟩
  · intro h s t hs hst ht
    have := abs_le.1 (h s t hs hst ht)
    constructor <;> linarith [this.1, this.2]

/-- **The rate-bound law is Lipschitz regularity.**  For `0 ≤ ρ`, an admissible segment is exactly a
`ρ`-Lipschitz readout on the closed interval. -/
theorem rbound_iff_lipschitzOnWith (hρ : 0 ≤ ρ) :
    (RBoundLaw ch ρ).Adm a b p ↔ LipschitzOnWith ρ.toNNReal (ch ∘ p) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  simp only [Real.dist_eq, Real.coe_toNNReal _ hρ, Function.comp]
  constructor
  · intro h x hx y hy
    rcases le_total x y with hxy | hxy
    · have := rbound_iff_abs.1 h x y hx.1 hxy hy.2
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
      rw [abs_sub_comm] at this
      exact this
    · have := rbound_iff_abs.1 h y x hy.1 hxy hx.2
      rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      exact this
  · intro h
    rw [rbound_iff_abs]
    intro s t hs hst ht
    have := h t ⟨le_trans hs hst, ht⟩ s ⟨hs, le_trans hst ht⟩
    rwa [abs_of_nonneg (sub_nonneg.2 hst)] at this

/-- An admissible segment's scalar readout is continuous on the segment. -/
theorem RBoundLaw.continuousOn (hρ : 0 ≤ ρ) (h : (RBoundLaw ch ρ).Adm a b p) :
    ContinuousOn (ch ∘ p) (Set.Icc a b) :=
  ((rbound_iff_lipschitzOnWith hρ).1 h).continuousOn

/-- **Exact first crossing time.**  Under the rate bound, a readout that starts strictly below the
threshold and ends at or above it crosses at a time `τ ∈ (a, b]`: the readout equals `θ` at `τ`, is
strictly below `θ` before `τ`, and the elapsed time is bounded below by `(θ − ch (p a)) / ρ`
(stated division-free). -/
theorem RBoundLaw.exists_first_crossing (hρ : 0 ≤ ρ) (hab : a ≤ b) (h : (RBoundLaw ch ρ).Adm a b p) {θ : ℝ}
    (ha : ch (p a) < θ) (hb : θ ≤ ch (p b)) :
    ∃ τ, a < τ ∧ τ ≤ b ∧ ch (p τ) = θ ∧ (∀ t, a ≤ t → t < τ → ch (p t) < θ) ∧
      θ - ch (p a) ≤ ρ * (τ - a) := by
  set f := ch ∘ p with hf
  have hc : ContinuousOn f (Set.Icc a b) := RBoundLaw.continuousOn hρ h
  set S : Set ℝ := Set.Icc a b ∩ f ⁻¹' Set.Ici θ with hS
  have hSc : IsClosed S :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨b, ⟨hab, le_refl b⟩, hb⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
  have hτb : τ ≤ b := hτS.1.2
  have hθτ : θ ≤ f τ := hτS.2
  have haτ : a < τ := by
    rcases lt_or_eq_of_le hτS.1.1 with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at hθτ
      exact absurd ha (not_lt.2 hθτ)
  have hbefore : ∀ t, a ≤ t → t < τ → f t < θ := by
    intro t hat htτ
    by_contra hge
    have hmem : t ∈ S := ⟨⟨hat, le_trans htτ.le hτb⟩, not_lt.1 hge⟩
    exact absurd (csInf_le hSbdd hmem) (not_le.2 htτ)
  have hfτ : f τ = θ := by
    apply le_antisymm _ hθτ
    by_contra hgt
    have hgt' : θ < f τ := lt_of_not_ge hgt
    have hca : ContinuousOn f (Set.Icc a τ) := hc.mono (Set.Icc_subset_Icc_right hτb)
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc haτ.le hca ⟨ha.le, hgt'.le⟩
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact absurd hfs (ne_of_lt (hbefore s hs.1 hlt))
    · rw [heq] at hfs
      exact absurd hfs (ne_of_gt hgt')
  refine ⟨τ, haτ, hτb, hfτ, hbefore, ?_⟩
  have := (h a τ (le_refl a) haτ.le hτb).1
  simp only [hf, Function.comp] at hfτ ⊢
  linarith

/-- **Intermediate value for an admissible segment.** -/
theorem RBoundLaw.exists_crossing (hρ : 0 ≤ ρ) (h : (RBoundLaw ch ρ).Adm a b p) {θ : ℝ}
    (hab : a ≤ b) (ha : ch (p a) ≤ θ) (hb : θ ≤ ch (p b)) :
    ∃ τ, a ≤ τ ∧ τ ≤ b ∧ ch (p τ) = θ := by
  obtain ⟨τ, hτ⟩ := intermediate_value_Icc hab (RBoundLaw.continuousOn hρ h) ⟨ha, hb⟩
  exact ⟨τ, hτ.1.1, hτ.1.2, hτ.2⟩

/-- **Scalar Lipschitz extension of a rate-bounded readout.**  A `ρ`-rate-bounded scalar readout on a
subset of the time line extends to a `ρ`-Lipschitz function on all of ℝ.  This extends the scalar
readout only: it does not say that the extension is the readout of any jointly formed behaviour. -/
theorem lipschitz_extend {ρ : NNReal} {s : Set ℝ} {f : ℝ → ℝ} (hf : LipschitzOnWith ρ f s) :
    ∃ g : ℝ → ℝ, LipschitzWith ρ g ∧ Set.EqOn f g s :=
  hf.extend_real

end Real

/-! ## The first crossing does not exist over ℚ for an admissible segment -/

section Rat

/-- `t ↦ t²` is rate-bounded by `4` on `[0,2]` over ℚ. -/
theorem sq_rbound_rat : (RBoundLaw (fun q : ℚ => q) (4 : ℚ)).Adm 0 2 (fun t : ℚ => t * t) := by
  intro s t hs hst ht
  have e : t * t - s * s = (t + s) * (t - s) := by ring
  have h1 : (t + s) * (t - s) ≤ 4 * (t - s) := by nlinarith
  have h2 : 0 ≤ (t + s) * (t - s) := by nlinarith
  constructor
  · rw [e]; exact h1
  · rw [show s * s - t * t = -((t + s) * (t - s)) by ring]
    nlinarith

/-- There is no rational square root of `2` (elementary: via numerator and denominator squares). -/
theorem no_rat_sqrt_two : ¬ ∃ q : ℚ, q * q = 2 := by
  rintro ⟨q, hq⟩
  have h2 : (2 : ℚ).num = 2 := rfl
  have hs : IsSquare (2 : ℚ) := ⟨q, hq.symm⟩
  have hn : IsSquare ((2 : ℚ).num) := (Rat.isSquare_iff.1 hs).1
  rw [h2] at hn
  obtain ⟨r, hr⟩ := hn
  rcases le_or_gt |r| 1 with h | h
  · nlinarith [abs_mul_abs_self r, abs_nonneg r]
  · nlinarith [abs_mul_abs_self r, abs_nonneg r]

/-- **The exact-crossing conclusion fails over ℚ.**  The readout `t ↦ t²` is admissible on `[0,2]`
(rate bound `4`), starts below `2` and ends above it, yet equals `2` at no rational time. -/
theorem no_rational_first_crossing :
    ¬ ∃ τ : ℚ, 0 ≤ τ ∧ τ ≤ 2 ∧ τ * τ = 2 := by
  rintro ⟨τ, -, -, h⟩
  exact no_rat_sqrt_two ⟨τ, h⟩

/-- **The exact-crossing conclusion fails over ℚ, as one statement.**  The readout `t ↦ t * t` on `[0,2]`
is admissible (rate bound `4`), starts strictly below `2`, ends above it, and no rational time
equals `2`; so the conclusion of `RBoundLaw.exists_first_crossing` (a time where the readout equals
the threshold) fails for this admissible segment. -/
theorem rat_crossing_fails :
    (RBoundLaw (fun q : ℚ => q) (4 : ℚ)).Adm 0 2 (fun t : ℚ => t * t) ∧
      (0 : ℚ) * 0 < 2 ∧ 2 ≤ (2 : ℚ) * 2 ∧ ¬ ∃ τ : ℚ, 0 ≤ τ ∧ τ ≤ 2 ∧ τ * τ = 2 :=
  ⟨sq_rbound_rat, by norm_num, by norm_num, no_rational_first_crossing⟩

end Rat

end ASIMath
