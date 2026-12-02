import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ASIMath.Optional
import ASIMath.RealRate

/-!
# ASIInterp.ThermalR — a real-valued thermal series interface with a genuine membership change

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Real numbers (Mathlib, pinned `v4.35.0`) via `ASIMath.RealRate`.  An instance of the abstract
`ASIMath.Opt3Spec` / `OWhole` / `orgDyn` account.  No Cascade import here (`ASIInterp.LinkR` has the
correspondence with `Cascade.SeriesDivider`).

## Interpretation (physical premises are supplied, not derived)

Paths meet at an interface whose temperature `σ` is the **shared assignment** (no path bears it).
Member `0` joins the hot end (exogenous channel `x`) to the interface, member `1` joins the interface
to a far end at temperature `e`, and member `2` is a **parallel path to a far end, admitted by an
event** (organization `false`: path 2 absent; `true`: present).  A member's response is the heat flow
*into* the interface; each member's law is its own conduction law at the same `σ` (with positive
conductance and nonnegative end temperature part of the supplied law); the balance is that the flows
into the interface sum to zero.  A non-member has no datum, no law and no response.

**Scope.**  Quasi-static: a time-parameterized family of balance solutions with the declared drifting
hot end `x(t) = 4 + t²`.  *No interface heat capacity, no transient and no duration of the
reconfiguration is modelled or asserted*; the admission event is instantaneous by convention.  The rate
bound `2` is an assumed hypothesis, verified for the families (not derived from conductances).
No actual-house warrant is claimed.

## What is demonstrated

* Real, inhabited, nonconstant, jointly constrained families `seg1` (path 2 absent) and `seg2`
  (present): formed throughout, bearer (organization and installed data) fixed, `σ` rate-bounded by `2`.
* `thermal_run`: `seg1 ; admission event ; seg2` through the actual boundary presents `seg1 2`,
  `seg2 2` (`event_12`); the shared assignment jumps `4 → 8/3` while the hot end persists
  (`event_jump`); a **genuine membership change** (`event_admits`: member 2 absent before, present
  after, satisfying the supplied admission premise).
* Exact crossing time for the Boolean test `σ < 3` along `seg1` (`seg1_crossing`: a time `τ`, `τ² = 2`,
  with `σ < 3` strictly before; `no_rational_crossing`: no rational such time).
* `thermal_event_monotone`, `thermal_maintains`: for **every** run, admission of a *cold* path (premise `ini`: positive conductance, far end at `0`; the member laws give nonnegative far ends and hot end) cannot raise `σ`, so a
  margin condition at the start yields `σ ≤ θ` at the end *across admission events* (proved from formation, the admission premise `ini` and, for maintenance, the rate bound; a hotter admitted path could raise `σ`, and `ini` excludes it).
* `scalar_extension_not_joint`: a single-point instance only: the rate-bounded scalar `2 + t`, which
  matches `σ` of family 1 at both endpoints of `[0,2]`, is not the `σ` of a formed present with the
  installed data `dat1` at `t = 1`.  It shows that scalar interpolation need not be a joint trace; it
  does not show no formed behaviour could realize such a readout under other data.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalR

open ASIMath ASIMath.Move

noncomputable section

/-- Member laws: positive conductance, nonnegative far-end temperature; member `0` also requires a
nonnegative hot end; flow into the interface. -/
abbrev spec : Opt3Spec where
  D := ℝ × ℝ
  X := ℝ
  S := ℝ
  V := ℝ
  law := fun b d x σ v =>
    0 < d.1 ∧ 0 ≤ d.2 ∧ (if b = 0 then 0 ≤ x ∧ v = d.1 * (x - σ) else v = d.1 * (d.2 - σ))
  bal2 := fun _ r0 r1 => r0 + r1 = 0
  bal3 := fun _ r0 r1 r2 => r0 + r1 + r2 = 0

/-- Admission premise of member 2: positive conductance, far end at the reference temperature `0`. -/
def ini : ℝ × ℝ → Prop := fun d => 0 < d.1 ∧ d.2 = 0

/-- Installed data of the families: conductance `1`, far end `0` for every member. -/
def dat1 : Fin 3 → ℝ × ℝ := fun _ => (1, 0)

/-- Flows of the family with path 2 absent: `σ = x/2`. -/
def f1 (t : ℝ) : Fin 3 → ℝ := fun b => if b = 0 then (4 + t ^ 2) / 2 else if b = 1 then -((4 + t ^ 2) / 2) else 0

/-- Flows of the family with path 2 present: `σ = x/3`. -/
def f2 (t : ℝ) : Fin 3 → ℝ :=
  fun b => if b = 0 then 2 * (4 + t ^ 2) / 3 else -((4 + t ^ 2) / 3)

/-- **Family 1** (path 2 absent): hot end `4 + t²`, interface temperature `(4 + t²)/2`. -/
def seg1 (t : ℝ) : OPres spec.whole :=
  spec.pres false dat1 (4 + t ^ 2) ((4 + t ^ 2) / 2) (f1 t)

/-- **Family 2** (path 2 present): same hot end, interface temperature `(4 + t²)/3`. -/
def seg2 (t : ℝ) : OPres spec.whole :=
  spec.pres true dat1 (4 + t ^ 2) ((4 + t ^ 2) / 3) (f2 t)

theorem seg1_valid (t : ℝ) : (seg1 t).Valid := by
  unfold seg1
  rw [Opt3Spec.valid_false_iff]
  have h4 : 0 ≤ 4 + t ^ 2 := by positivity
  simp only [spec, dat1, f1]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · simp; exact ⟨h4, by ring⟩
  · simp
  · simp

theorem seg2_valid (t : ℝ) : (seg2 t).Valid := by
  unfold seg2
  rw [Opt3Spec.valid_true_iff]
  have h4 : 0 ≤ 4 + t ^ 2 := by positivity
  simp only [spec, dat1, f2]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
  · simp; exact ⟨h4, by ring⟩
  · simp
  · simp
  · simp; ring

/-- The dynamics: segments formed throughout, bearer fixed, `σ` rate-bounded by `2`; events are
admissions of path 2 with premise `ini`. -/
def thDyn : Dyn ℝ (OPres spec.whole) :=
  orgDyn (spec.attachAllowed ini) (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ))
    (fun a p _ => rbound_unit _ _ a p)

theorem seg1_adm {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2) : thDyn.L.Adm a b seg1 := by
  refine ⟨fun t _ _ => seg1_valid t, ⟨fun t _ _ => rfl, ?_⟩⟩
  intro s t hs hst ht
  have hs0 : 0 ≤ s := le_trans ha hs
  have key : (t - s) * (4 - t - s) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  simp only [seg1, Opt3Spec.pres]
  constructor <;> nlinarith [key]

theorem seg2_adm {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 3) : thDyn.L.Adm a b seg2 := by
  refine ⟨fun t _ _ => seg2_valid t, ⟨fun t _ _ => rfl, ?_⟩⟩
  intro s t hs hst ht
  have hs0 : 0 ≤ s := le_trans ha hs
  have key : (t - s) * (6 - t - s) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  simp only [seg2, Opt3Spec.pres]
  constructor <;> nlinarith [key]

/-- **The admission event** at time `2`: a genuine change of membership, between the actual boundary
presents `seg1 2` and `seg2 2`. -/
theorem event_12 : OEvent (spec.attachAllowed ini) (seg1 2) (seg2 2) := by
  unfold seg1 seg2
  rw [Opt3Spec.attach_event_iff]
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact seg1_valid 2
  · exact seg2_valid 2
  · simp [ini, dat1]

/-- **A run: segment ; admission event ; segment**, composed through the shared boundary presents. -/
theorem thermal_run : Run thDyn 0 3 (seg1 0) (seg2 3) :=
  Run.seq (Run.seg (by norm_num) (seg1_adm (le_refl 0) (by norm_num)))
    (Run.seq (Run.ev (a := 2) event_12) (Run.seg (by norm_num) (seg2_adm (by norm_num) (le_refl 3))))

/-- **The shared assignment jumps across the event while the exogenous hot end persists.** -/
theorem event_jump : (seg1 2).σ = 4 ∧ (seg2 2).σ = 8 / 3 ∧ (seg1 2).x = (seg2 2).x := by
  simp only [seg1, seg2, Opt3Spec.pres]
  norm_num

/-- **Membership changes**: member 2 is absent before the event and present after, and its installed
datum satisfies the supplied admission premise. -/
theorem event_admits :
    ¬ spec.whole.mem (seg1 2).G 2 ∧ spec.whole.mem (seg2 2).G 2 ∧
      ∃ h : spec.whole.mem (seg2 2).G 2, ini ((seg2 2).a 2 h) := by
  refine ⟨?_, Opt3Spec.memb_true 2, Opt3Spec.memb_true 2, ?_⟩
  · show ¬ Opt3Spec.memb false 2
    intro h
    rcases h with h | h
    · exact h rfl
    · exact absurd h (by decide)
  · simp [seg2, Opt3Spec.pres, ini, dat1]

/-! ## Exact crossing time of the Boolean test `σ < 3` along family 1 -/

theorem seg1_rate {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2) :
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)).Adm a b seg1 :=
  (seg1_adm ha hb).2.2

/-- **The Boolean answer "σ < 3" has an exact exit time.**  Along family 1 on `[0,2]` there is a time
`τ` with `τ² = 2`, `1/2 ≤ τ ≤ 2`, `σ = 3` at `τ` and `σ < 3` strictly before. -/
theorem seg1_crossing : ∃ τ : ℝ, 1 / 2 ≤ τ ∧ τ ≤ 2 ∧ τ ^ 2 = 2 ∧ (seg1 τ).σ = 3 ∧
    ∀ t, 0 ≤ t → t < τ → (seg1 t).σ < 3 := by
  have h := RBoundLaw.exists_first_crossing (ch := fun p : OPres spec.whole => p.σ) (ρ := (2 : ℝ))
    (a := 0) (b := 2) (p := seg1) (by norm_num) (by norm_num) (seg1_rate (le_refl 0) (le_refl 2)) (θ := 3)
    (by norm_num [seg1, Opt3Spec.pres]) (by norm_num [seg1, Opt3Spec.pres])
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h
  have hτ : τ ^ 2 = 2 := by
    simp only [seg1, Opt3Spec.pres] at h3
    nlinarith
  refine ⟨τ, ?_, h2, hτ, h3, fun t ht0 htτ => h4 t ht0 htτ⟩
  simp only [seg1, Opt3Spec.pres] at h5
  nlinarith

/-- No rational time realizes the exit: the exact crossing of family 1 is irrational. -/
theorem no_rational_crossing : ¬ ∃ q : ℚ, q * q = 2 := no_rat_sqrt_two

/-! ## Admission cannot raise the interface temperature; maintenance across events -/

/-- The arithmetic core of admission monotonicity. -/
theorem thermal_arith (c0 c1 c2 e1 x σ σ' : ℝ) (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2)
    (he : 0 ≤ e1) (hx : 0 ≤ x) (hb : c0 * (x - σ) + c1 * (e1 - σ) = 0)
    (hb' : c0 * (x - σ') + c1 * (e1 - σ') + c2 * (0 - σ') = 0) : σ' ≤ σ ∧ 0 ≤ σ := by
  have hσ : 0 ≤ σ := by
    by_contra hneg
    have : σ < 0 := lt_of_not_ge hneg
    nlinarith [mul_nonneg h0.le hx, mul_nonneg h1.le he, mul_pos h0 (neg_pos.2 this),
      mul_pos h1 (neg_pos.2 this)]
  have hσ' : 0 ≤ σ' := by
    by_contra hneg
    have : σ' < 0 := lt_of_not_ge hneg
    nlinarith [mul_nonneg h0.le hx, mul_nonneg h1.le he, mul_pos h0 (neg_pos.2 this),
      mul_pos h1 (neg_pos.2 this), mul_pos h2 (neg_pos.2 this)]
  refine ⟨?_, hσ⟩
  nlinarith [mul_nonneg h2.le hσ', mul_nonneg h0.le hσ', mul_nonneg h1.le hσ']

/-- **Event monotonicity** (proved from formation, not assumed).  For an admission event between
presents of this whole the interface temperature does not rise, and it was nonnegative. -/
theorem thermal_event_monotone {p q : OPres spec.whole}
    (h : OEvent (spec.attachAllowed ini) p q) : q.σ ≤ p.σ ∧ 0 ≤ p.σ := by
  obtain ⟨hp, hq, hx, m, ⟨hG, hH, hchg, hini⟩, t⟩ := h
  rcases p with ⟨G, x, a, σ, r⟩
  rcases q with ⟨G', x', a', σ', r'⟩
  simp only at hG hH hx t hp hq ⊢
  subst hG hH hx
  replace hp := (Opt3Spec.valid_false_iff' spec x' σ a r).1 hp
  replace hq := (Opt3Spec.valid_true_iff' spec x' σ' a' r').1 hq
  have e0 : a 0 (Or.inl Opt3Spec.fin3_ne_02) = a' 0 (Opt3Spec.memb_true 0) :=
    (hchg 0 _ _).1 (t.1 0 (Or.inl Opt3Spec.fin3_ne_02) (Opt3Spec.memb_true 0))
  have e1 : a 1 (Or.inl Opt3Spec.fin3_ne_12) = a' 1 (Opt3Spec.memb_true 1) :=
    (hchg 1 _ _).1 (t.1 1 (Or.inl Opt3Spec.fin3_ne_12) (Opt3Spec.memb_true 1))
  have hn : ¬ spec.whole.mem false 2 := by
    show ¬ Opt3Spec.memb false 2
    intro h
    rcases h with h | h
    · exact h rfl
    · exact absurd h (by decide)
  have hi := (hini 2 _).1 (t.2 2 (Opt3Spec.memb_true 2) hn)
  obtain ⟨⟨g1, e1', hx0, hr0⟩, ⟨g0, e0', hr1⟩, hb2⟩ := hp
  obtain ⟨⟨g1', e1'', hx0', hr0'⟩, ⟨g0', e0'', hr1'⟩, ⟨gp, ep, hr2'⟩, hb3⟩ := hq
  simp only [ini] at hi hb2 hb3 g1 g0 hr0 hr1 hr0' hr1' hr2' ⊢
  rw [← e0] at hr0'
  rw [← e1] at hr1'
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  rw [if_neg h10] at hr1 hr1'
  rw [if_neg h20] at hr2'
  obtain ⟨hi1, hi2⟩ := hi
  rw [hi2] at hr2'
  rw [hr0, hr1] at hb2
  rw [hr0', hr1', hr2'] at hb3
  exact thermal_arith _ _ _ _ _ _ _ g1 g0 hi1 e0' hx0 hb2 hb3

/-- **Maintenance across admission events.**  Along every run of `thDyn` (segments and admission
events alike), `σ − 2t` does not increase: a bound `σ − 2a ≤ C` at the start gives `σ − 2c ≤ C` at the
end, whatever admissions occur in between.  This is a consequence of the rate bound on segments and of
`thermal_event_monotone` at events. -/
theorem thermal_maintains {a c : ℝ} {p q : OPres spec.whole} (r : Run thDyn a c p q) (C : ℝ) :
    p.σ - 2 * a ≤ C → q.σ - 2 * c ≤ C := by
  refine Run.maintains (D := thDyn) (Inv := fun t p => p.σ - 2 * t ≤ C) ?_ ?_ r
  · intro a b p hab h hi
    have := (h.2.2 a b (le_refl a) hab (le_refl b)).1
    simp only at this ⊢
    linarith
  · intro t x y h hi
    have := (thermal_event_monotone h).1
    simp only at hi ⊢
    linarith

/-! ## A scalar Lipschitz extension that is not a joint trace -/

/-- The scalar readout `t ↦ 2 + t` agrees with `σ` of family 1 at both endpoints of `[0,2]` and is
rate-bounded by `2` (indeed Lipschitz). -/
theorem scalar_ext_agrees :
    (seg1 0).σ = 2 + 0 ∧ (seg1 2).σ = 2 + 2 ∧
      (RBoundLaw (fun t : ℝ => t) (2 : ℝ)).Adm 0 2 (fun t : ℝ => 2 + t) := by
  refine ⟨by norm_num [seg1, Opt3Spec.pres], by norm_num [seg1, Opt3Spec.pres], ?_⟩
  intro s t hs hst ht
  constructor <;> linarith

/-- **The scalar extension is not the interface temperature of any formed behaviour** with the hot end
`x(1) = 5` and the installed data `dat1`: formation forces `σ = 5/2`, not `3`. -/
theorem scalar_extension_not_joint (σ : ℝ) (f : Fin 3 → ℝ)
    (hv : (spec.pres false dat1 (4 + 1 ^ 2) σ f).Valid) : σ ≠ 2 + 1 := by
  rw [Opt3Spec.valid_false_iff] at hv
  obtain ⟨⟨_, _, h0⟩, ⟨_, _, h1⟩, hb⟩ := hv
  simp only [spec, dat1] at h0 h1 hb
  simp at h0 h1
  intro hs
  rw [h0.2, h1] at hb
  linarith

end

end ASIInterp.ThermalR
