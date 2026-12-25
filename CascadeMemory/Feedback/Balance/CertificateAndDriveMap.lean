import Mathlib
import CascadeMemory.Feedback.Balance.CertificateReach
import CascadeMemory.Feedback.ResponseWarrants.ScalarInstance

/-!
# Between the slope certificate and the drive map

If `h ≥ 0`, the target is continuous and falls at rate at most `c`, and `p s - c h s` is strictly increasing and takes
every value, then every drive has exactly one balance (`existsUnique_balance_of_excess`).  This is weaker than the
certificate `c h < m`: for `p s = s + s³`, target `-y` and `h = 1` no choice of constants gives a margin above zero
(`ZeroMargin.slopeAgg_iff`, `downSlope_mul_iff`), and `p s - s = s³`.

For `h ≠ 0` every real function is the drive map of some target (`U_surjective`).  With a discontinuous target the
balance can be unique at every drive and jump (`exists_bijective_U_not_continuousAt`).  For continuous `p` and `t` and
a bijective drive map the balance is a continuous function of the drive (`exists_continuous_balance`); it need not be
Lipschitz (`ZeroMargin.not_lipschitz_at_zero`).
-/

set_option autoImplicit false

open Function Set

namespace Cascade.Feedback.Balance

theorem existsUnique_balance_of_excess {p t : ℝ → ℝ} {c h : ℝ} (ht : Continuous t) (hd : DownSlope t c) (hh : 0 ≤ h)
    (hm : StrictMono fun s => p s - c * h * s) (hs : Surjective fun s => p s - c * h * s) (u : ℝ) :
    ∃! s, p s = t (u - h * s) := by
  have hp : Continuous p :=
    ((hm.monotone.continuous_of_surjective hs).add (continuous_const_mul (c * h))).congr fun s => by simp
  have key {a b : ℝ} (hab : a ≤ b) :
      p b - c * h * b - (p a - c * h * a) ≤ loopG p t h u b - loopG p t h u a := by
    have := hd (u - h * a) (u - h * b) (by nlinarith)
    simp only [loopG]; linarith
  have hG : StrictMono (loopG p t h u) := fun a b hab => by linarith [key hab.le, hm hab]
  obtain ⟨a, ha⟩ := hs (p 0 - c * h * 0 - |loopG p t h u 0|)
  obtain ⟨b, hb⟩ := hs (p 0 - c * h * 0 + |loopG p t h u 0|)
  dsimp only at ha hb
  have ha0 : a ≤ 0 := hm.le_iff_le.1 (by linarith [abs_nonneg (loopG p t h u 0)])
  have hb0 : 0 ≤ b := hm.le_iff_le.1 (by linarith [abs_nonneg (loopG p t h u 0)])
  obtain ⟨s, -, e⟩ := intermediate_value_Icc (ha0.trans hb0) (f := loopG p t h u)
    (hp.sub (ht.comp (by fun_prop))).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by linarith [key ha0, le_abs_self (loopG p t h u 0)], by linarith [key hb0, neg_abs_le (loopG p t h u 0)]⟩)
  exact ⟨s, sub_eq_zero.1 e, fun x hx => hG.injective ((sub_eq_zero.2 hx).trans e.symm)⟩

theorem downSlope_mul_iff {k c : ℝ} : DownSlope (k * ·) c ↔ -k ≤ c := by
  refine ⟨fun H => by linarith [H 1 0 zero_le_one], fun H y y' hy => ?_⟩
  nlinarith [sub_nonneg.2 hy]

theorem slopeAgg_mul_iff {k m : ℝ} : SlopeAgg (k * ·) m ↔ 0 < m ∧ m ≤ k := by
  refine ⟨fun H => ⟨H.pos, by linarith [H.slope 0 1 zero_le_one]⟩, fun H => ⟨H.1, by fun_prop, fun s t hst => ?_⟩⟩
  nlinarith [sub_nonneg.2 hst]

theorem Scalar.Examples.ZeroMargin.slopeAgg_iff {m : ℝ} : SlopeAgg p m ↔ 0 < m ∧ m ≤ 1 := by
  refine ⟨fun H => ⟨H.pos, ?_⟩, fun H => ⟨H.1, p_slope.cont, fun s t hst => ?_⟩⟩
  · by_contra! h
    have := H.slope 0 (min 1 ((m - 1) / 2)) (le_min zero_le_one (by linarith))
    have h1 : 0 < min 1 ((m - 1) / 2) := lt_min one_pos (by linarith)
    have h2 := min_le_left 1 ((m - 1) / 2)
    have h3 := min_le_right 1 ((m - 1) / 2)
    simp only [p] at this
    nlinarith [mul_pos h1 h1]
  · exact (mul_le_mul_of_nonneg_right H.2 (sub_nonneg.2 hst)).trans (p_slope.slope s t hst)

open Scalar.Fibre
open ResponseWarrants.ScalarInstance (balance_all_iff_U)

theorem U_surjective (p : ℝ ≃ ℝ) {h : ℝ} (hh : h ≠ 0) : Surjective fun t => U p t h := fun V =>
  ⟨fun e => p ((V e - e) / h), funext fun e => by simp [U, k, mul_div_cancel₀ _ hh]⟩

theorem exists_bijective_U_not_continuousAt :
    ∃ t r : ℝ → ℝ, Bijective (U (Equiv.refl ℝ) t 1) ∧ (∀ u s, Balance (Equiv.refl ℝ) t 1 u s ↔ s = r u) ∧
      ¬ ContinuousAt r 0 := by
  let σ : Equiv.Perm ℝ := Equiv.swap 0 1
  have hB u s : Balance (Equiv.refl ℝ) (fun e => σ e - e) 1 u s ↔ s = u - σ u := by
    have : σ (u - s) = u ↔ u - s = σ u := Equiv.swap_apply_eq_iff
    simp only [Balance, Equiv.refl_apply, one_mul]
    constructor <;> intro e
    · linarith [this.1 (by linarith)]
    · linarith [this.2 (by linarith)]
  refine ⟨fun e => σ e - e, fun u => u - σ u, (balance_all_iff_U _ _ _).2.2.1 fun u => ?_, hB, fun H => ?_⟩
  · exact ⟨_, (hB u _).2 rfl, fun s hs => (hB u s).1 hs⟩
  · obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 H 1 one_pos
    obtain ⟨x, h0, hx⟩ := exists_between (lt_min hδ one_pos)
    have := h (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact hx.trans_le (min_le_left _ _))
    simp [σ, Equiv.swap_apply_of_ne_of_ne h0.ne' (hx.trans_le (min_le_right _ _)).ne] at this

theorem exists_continuous_balance {p : ℝ ≃ ℝ} {t : ℝ → ℝ} {h : ℝ} (hp : Continuous p) (ht : Continuous t)
    (hU : Bijective (U p t h)) : ∃ r : ℝ → ℝ, Continuous r ∧ ∀ u s, Balance p t h u s ↔ s = r u := by
  have inv (f : ℝ ≃ ℝ) (hf : Continuous f) : Continuous f.symm := by
    rcases hf.strictMono_of_inj f.injective with m | m
    · exact (m.orderIsoOfSurjective f f.surjective).toHomeomorph.symm.continuous.congr fun y =>
        f.injective (((m.orderIsoOfSurjective f f.surjective).apply_symm_apply y).trans (f.apply_symm_apply y).symm)
    · have m' : StrictMono fun x => f (-x) := fun a b h => m (neg_lt_neg h)
      have s' : Surjective fun x => f (-x) := fun y => ⟨-f.symm y, by simp⟩
      exact (m'.orderIsoOfSurjective _ s').toHomeomorph.symm.continuous.neg.congr fun y =>
        f.injective (((m'.orderIsoOfSurjective _ s').apply_symm_apply y).trans (f.apply_symm_apply y).symm)
  have hk : Continuous (k p t) := (inv p hp).comp ht
  have hUc : Continuous (U p t h) := continuous_id.add (continuous_const.mul hk)
  refine ⟨fun u => k p t ((Equiv.ofBijective _ hU).symm u), hk.comp (inv (Equiv.ofBijective _ hU) hUc),
    fun u s => ?_⟩
  obtain ⟨s₀, -, h₀⟩ := (balance_all_iff_U p t h).2.2.2 hU u
  let e := (Equiv.ofBijective _ hU).symm u
  have he : U p t h e = u := (Equiv.ofBijective _ hU).apply_symm_apply u
  have hb : Balance p t h u (k p t e) := (fibreEquiv p t h u ⟨e, he⟩).2
  exact ⟨fun hs => (h₀ s hs).trans (h₀ _ hb).symm, fun hs => hs ▸ hb⟩

end Cascade.Feedback.Balance
