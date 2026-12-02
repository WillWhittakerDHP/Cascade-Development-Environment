import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.Real.Lemmas
import ASIMath.Formed
import ASIInterp.BearingR

/-!
# ASIInterp.BearingSolve — the bearing bearer interface: transferable admission (`hxfer`) proved

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05.  Verification and review scope: the MathDev-05 account.  Real numbers via Mathlib (pinned).  Quasi-static; premises of `BearingR`.

## What is proved

MathDev-03/04 left open whether the *bearer* (organization plus installed data) is a
continuation-sufficient interface of the unilateral-contact whole `bDyn`; the missing premise was the
event-transfer hypothesis `hxfer` of `ASIMath.orgDyn_contSufficient_bearer`, because the successor's
settlement solves a *piecewise-linear balance with a kink*, not a weighted mean.

* `bearing_xfer`: if an admission event takes `p` to `q`, every valid `p'` with the bearer of `p` is taken
  by an admission event to a present with the bearer of `q`.  The jointly formed successor is built by the
  intermediate value theorem: with `F₃(σ) = c₀σ + r₁(σ) + k₂σ` (continuous, from the bearing laws),
  `F₃(0) = F₂(0) ≤ F₂(σ'') = P'' ≤ F₃(σ'')` (`σ''` the settlement of `p'`, `F₂ = c₀σ + r₁(σ)`
  nondecreasing, the admitted member carrying `k₂σ ≥ 0` at gap `0`), so some `σₙ ∈ [0, σ'']` has
  `F₃(σₙ) = P''`.  The hot-end reference `P''` is kept; the settlement and reactions are re-formed.
* `bearing_bearer_contSufficient`: the bearer is continuation-sufficient for `bDyn` (rest + transfer).

The solution `σₙ` is obtained by existence (IVT), not by an explicit formula; uniqueness for the
specific installed data is separate (`BearingContext`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.BearingR

open ASIMath ASIMath.Move

noncomputable section

/-- The contact reaction as a function of the settlement: `k · max (σ − g) 0`. -/
def contact (k g σ : ℝ) : ℝ := k * max (σ - g) 0

theorem contact_of_law {k g σ r : ℝ} (hk : 0 < k)
    (h : (σ ≤ g ∧ r = 0) ∨ (g ≤ σ ∧ r = k * (σ - g))) : r = contact k g σ := by
  unfold contact
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, max_eq_right (by linarith)]; ring
  · rw [h2, max_eq_left (by linarith)]

theorem law_of_contact (k g σ : ℝ) :
    (σ ≤ g ∧ contact k g σ = 0) ∨ (g ≤ σ ∧ contact k g σ = k * (σ - g)) := by
  unfold contact
  rcases le_total σ g with h | h
  · left; exact ⟨h, by rw [max_eq_right (by linarith)]; ring⟩
  · right; exact ⟨h, by rw [max_eq_left (by linarith)]⟩

theorem contact_mono {k g : ℝ} (hk : 0 < k) {s t : ℝ} (h : s ≤ t) : contact k g s ≤ contact k g t := by
  unfold contact
  exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hk.le

/-- **Settlement existence for the three-bearing balance** (intermediate value theorem). -/
theorem exists_settlement (c0 k1 g1 k2 σ'' P : ℝ) (hc0 : 0 < c0) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hσ : 0 ≤ σ'') (hbal : c0 * σ'' + contact k1 g1 σ'' = P) :
    ∃ σn : ℝ, 0 ≤ σn ∧ c0 * σn + contact k1 g1 σn + k2 * σn = P := by
  set F : ℝ → ℝ := fun σ => c0 * σ + contact k1 g1 σ + k2 * σ with hF
  have hcont : Continuous F := by
    simp only [hF, contact]
    fun_prop
  have h0 : F 0 ≤ P := by
    have : c0 * 0 + contact k1 g1 0 ≤ c0 * σ'' + contact k1 g1 σ'' := by
      have := contact_mono (g := g1) hk1 hσ
      nlinarith
    simp only [hF]; linarith
  have h1 : P ≤ F σ'' := by
    simp only [hF]; nlinarith
  obtain ⟨σn, hσn, hFσ⟩ := intermediate_value_Icc hσ hcont.continuousOn ⟨h0, h1⟩
  exact ⟨σn, hσn.1, hFσ⟩

/-- **Admission is transferable along the bearer** (the bearing whole).  The jointly formed successor
exists by `exists_settlement`. -/
theorem bearing_xfer (p q p' : OPres spec.whole) (hev : OEvent (spec.attachAllowed ini) p q)
    (hp' : p'.Valid) (hb : p'.bearer = p.bearer) :
    ∃ q' : OPres spec.whole, OEvent (spec.attachAllowed ini) p' q' ∧ q'.bearer = q.bearer := by
  obtain ⟨hp, hq, hx, m, hm, t⟩ := hev
  have hm0 := hm
  obtain ⟨hG, hH, hchg, hini⟩ := hm
  rcases p with ⟨G, x, a, σ, r⟩
  rcases q with ⟨G', x', a', σ', r'⟩
  rcases p' with ⟨G'', x'', a'', σ'', r''⟩
  simp only at hG hH hx t hp hq hp' hb hm0 ⊢
  subst hG hH
  simp only [OPres.bearer, Sigma.mk.injEq] at hb
  obtain ⟨rfl, hh⟩ := hb
  have haa := eq_of_heq hh
  subst haa
  have hq' := (Opt3Spec.valid_true_iff' spec x' σ' a' r').1 hq
  have hp'' := (Opt3Spec.valid_false_iff' spec x'' σ'' a'' r'').1 hp'
  have e0 : a'' 0 (Or.inl Opt3Spec.fin3_ne_02) = a' 0 (Opt3Spec.memb_true 0) :=
    (hchg 0 _ _).1 (t.1 0 (Or.inl Opt3Spec.fin3_ne_02) (Opt3Spec.memb_true 0))
  have e1 : a'' 1 (Or.inl Opt3Spec.fin3_ne_12) = a' 1 (Opt3Spec.memb_true 1) :=
    (hchg 1 _ _).1 (t.1 1 (Or.inl Opt3Spec.fin3_ne_12) (Opt3Spec.memb_true 1))
  have hn : ¬ spec.whole.mem false 2 := by
    show ¬ Opt3Spec.memb false 2
    intro h
    rcases h with h | h
    · exact h rfl
    · exact absurd h (by decide)
  have hi := (hini 2 _).1 (t.2 2 (Opt3Spec.memb_true 2) hn)
  obtain ⟨⟨g0', hP', hs0', hr0'⟩, ⟨g1', _, hs1', hr1'⟩, ⟨g2', _, _, _⟩, _⟩ := hq'
  obtain ⟨⟨g0, hP, hs0, hr0⟩, ⟨g1, _, hs1, hr1⟩, hb2⟩ := hp''
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [spec, ini, if_true, if_neg h10, if_neg h20] at *
  rw [e1] at hr1
  have hr1c := contact_of_law g1' hr1
  have hbal : (a' 0 (Opt3Spec.memb_true 0)).1 * σ'' + contact (a' 1 (Opt3Spec.memb_true 1)).1
      (a' 1 (Opt3Spec.memb_true 1)).2 σ'' = x'' := by
    have hr0' : r'' 0 (Or.inl Opt3Spec.fin3_ne_02) = (a' 0 (Opt3Spec.memb_true 0)).1 * σ'' := by
      rw [hr0, e0]
    linarith [hb2, hr0', hr1c]
  obtain ⟨σn, hσn, hFn⟩ := exists_settlement _ _ _ (a' 2 (Opt3Spec.memb_true 2)).1 σ'' x''
    g0' g1' g2' hs0 hbal
  let rn : ∀ b, spec.whole.mem true b → spec.whole.V b := fun b _ =>
    if b = 0 then (a' 0 (Opt3Spec.memb_true 0)).1 * σn
    else if b = 1 then contact (a' 1 (Opt3Spec.memb_true 1)).1 (a' 1 (Opt3Spec.memb_true 1)).2 σn
    else (a' 2 (Opt3Spec.memb_true 2)).1 * σn
  have hval : OPres.Valid (W := spec.whole) ⟨true, x'', a', σn, rn⟩ := by
    refine (Opt3Spec.valid_true_iff' spec x'' σn a' rn).2 ?_
    refine ⟨⟨g0', hP, hσn, ?_⟩, ⟨g1', hP, hσn, ?_⟩, ⟨g2', hP, hσn, ?_⟩, ?_⟩
    · simp [rn]
    · simp only [rn, h10, if_false]
      exact law_of_contact _ _ _
    · simp only [rn, h20, h21, if_false]
      right
      exact ⟨by rw [hi.2]; exact hσn, by rw [hi.2]; ring⟩
    · simp only [spec, rn, h10, h20, h21, if_true, if_false]
      linarith [hFn]
  exact ⟨⟨true, x'', a', σn, rn⟩, ⟨hp', hval, rfl, m, hm0, t⟩, rfl⟩

/-- The bearer of the unilateral-contact whole is a continuation-sufficient interface. -/
theorem bearing_bearer_contSufficient : ContSufficient bDyn OPres.bearer :=
  orgDyn_contSufficient_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    (fun a c p _ _ => by
      intro s t _ hst _
      have : 0 ≤ t - s := by linarith
      constructor <;> simp <;> linarith)
    bearing_xfer

end

end ASIInterp.BearingR
