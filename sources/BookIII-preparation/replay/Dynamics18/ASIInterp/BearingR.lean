import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ASIMath.Optional
import ASIMath.RealRate

/-!
# ASIInterp.BearingR — real-valued unilateral contact with an optional bearing (genuine membership change)

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Real numbers (Mathlib, pinned `v4.35.0`) via `ASIMath.RealRate`.  An instance of the abstract
`ASIMath.Opt3Spec` / `OWhole` / `orgDyn` account (the same abstract machinery as `ASIInterp.ThermalR`,
with a different law, exogenous reference, balance and Boolean query).

## Interpretation (supplied physical premises, not derived)

A rigid beam settles by `σ ≥ 0` (the **shared assignment**, borne by no bearing) under an exogenous
load `P ≥ 0`.  Member `0` bears linearly from `σ = 0` (reaction `k σ`).  Member `1` is a **unilateral
(contact) bearing** with gap `g`: it carries nothing for `σ ≤ g` and `k (σ − g)` for `σ ≥ g` — a
*disjunctive law with a kink at engagement*.  Member `2` is an **optional** unilateral bearing of the
same kind, absent in organization `false` and **admitted by an event** in organization `true`
(admission premise: positive stiffness, gap `0`).  Each member's law holds at the same `σ`; the
balance is that the reactions sum to the load.  A non-member has no datum, no law, no reaction.

**Scope.**  Quasi-static, drifting load `P(t) = t`; no inertia, creep, friction or duration of the
admission (instantaneous by convention); the rate bound `1` on `σ` is an assumed hypothesis verified for
the families.  No actual-house warrant is claimed.

## What is demonstrated

* `seg1` (member 2 absent) and `seg2` (present): real, nonconstant, jointly constrained families, formed
  throughout, bearer fixed, `σ` rate-bounded by `1`; `seg1` has a **kink** (`seg1_kink`).
* `bearing_run`: `seg1 ; admission event ; seg2` through the actual boundary presents (`event_2`); the
  load persists while the settlement jumps `3/2 → 1` (`event_jump`); **membership changes**
  (`event_admits`).
* The Boolean query "member 1 strictly engaged" (`1 < σ`) is true just before the admission and
  false **at** the admission instant (`engaged_flips`: contact exactly, reaction `0`); it is true again
  for every later load of `seg2` (`engaged_again`).  The flip is instantaneous, not a lasting change.
* Exact engagement time `τ = 1` along `seg1` for the test `σ < 1` (`engagement_time`, from the generic
  `RBoundLaw.exists_first_crossing`).
* `bearing_event_monotone`, `bearing_maintains`: for **every** run, admission of a bearing with gap `0` and positive stiffness (premise `ini`) cannot raise `σ`, hence
  `σ − t` cannot increase across segments and admission events together.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.BearingR

open ASIMath ASIMath.Move

noncomputable section

/-- Member laws.  Datum `d = (stiffness, gap)`; the exogenous reference is the load. -/
abbrev spec : Opt3Spec where
  D := ℝ × ℝ
  X := ℝ
  S := ℝ
  V := ℝ
  law := fun b d P σ v =>
    0 < d.1 ∧ 0 ≤ P ∧ 0 ≤ σ ∧
      (if b = 0 then v = d.1 * σ
       else (σ ≤ d.2 ∧ v = 0) ∨ (d.2 ≤ σ ∧ v = d.1 * (σ - d.2)))
  bal2 := fun P r0 r1 => r0 + r1 = P
  bal3 := fun P r0 r1 r2 => r0 + r1 + r2 = P

/-- Admission premise of member 2: positive stiffness, gap `0`. -/
def ini : ℝ × ℝ → Prop := fun d => 0 < d.1 ∧ d.2 = 0

/-- Installed data of the families: member 0 stiffness 1; member 1 stiffness 1, gap 1; member 2
stiffness 1, gap 0. -/
def dat : Fin 3 → ℝ × ℝ := fun b => if b = 0 then (1, 0) else if b = 1 then (1, 1) else (1, 0)

/-- Settlement of family 1 (member 2 absent): `t` until contact at `t = 1`, then `(t+1)/2`. -/
def σ1 (t : ℝ) : ℝ := if t ≤ 1 then t else (t + 1) / 2

/-- Reactions of family 1. -/
def f1 (t : ℝ) : Fin 3 → ℝ :=
  fun b => if b = 0 then σ1 t else if b = 1 then (if t ≤ 1 then 0 else (t - 1) / 2) else 0

/-- Reactions of family 2 (member 2 present): settlement `(t+1)/3`, valid for `t ≥ 2`. -/
def f2 (t : ℝ) : Fin 3 → ℝ :=
  fun b => if b = 0 then (t + 1) / 3 else if b = 1 then (t - 2) / 3 else (t + 1) / 3

/-- **Family 1** (member 2 absent): load `t`, settlement `σ1 t`. -/
def seg1 (t : ℝ) : OPres spec.whole := spec.pres false dat t (σ1 t) (f1 t)

/-- **Family 2** (member 2 present): load `t`, settlement `(t+1)/3`. -/
def seg2 (t : ℝ) : OPres spec.whole := spec.pres true dat t ((t + 1) / 3) (f2 t)

theorem seg1_valid {t : ℝ} (ht : 0 ≤ t) : (seg1 t).Valid := by
  unfold seg1
  rw [Opt3Spec.valid_false_iff]
  by_cases h1 : t ≤ 1
  · simp [dat, f1, σ1, h1, ht]
  · have h1' : 1 < t := lt_of_not_ge h1
    simp [dat, f1, σ1, h1, ht]
    exact ⟨by linarith, ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩, by linarith⟩

theorem seg2_valid {t : ℝ} (ht : 2 ≤ t) : (seg2 t).Valid := by
  unfold seg2
  rw [Opt3Spec.valid_true_iff]
  have h0 : 0 ≤ t := by linarith
  simp [dat, f2, h0]
  exact ⟨by linarith, ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩,
    ⟨by linarith, Or.inr (by linarith)⟩, by linarith⟩

/-- The dynamics: segments formed throughout, bearer fixed, `σ` rate-bounded by `1`; events are
admissions of member 2 with premise `ini`. -/
def bDyn : Dyn ℝ (OPres spec.whole) :=
  orgDyn (spec.attachAllowed ini) (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ))
    (fun a p _ => rbound_unit _ _ a p)

theorem σ1_rate {s t : ℝ} (_hs : 0 ≤ s) (hst : s ≤ t) :
    σ1 t - σ1 s ≤ 1 * (t - s) ∧ σ1 s - σ1 t ≤ 1 * (t - s) := by
  unfold σ1
  split_ifs <;> constructor <;> linarith

theorem seg1_adm {a b : ℝ} (ha : 0 ≤ a) : bDyn.L.Adm a b seg1 := by
  refine ⟨fun t h _ => seg1_valid (le_trans ha h), ⟨fun t _ _ => rfl, ?_⟩⟩
  intro s t hs hst _ht
  exact σ1_rate (le_trans ha hs) hst

theorem seg2_adm {a b : ℝ} (ha : 2 ≤ a) : bDyn.L.Adm a b seg2 := by
  refine ⟨fun t h _ => seg2_valid (le_trans ha h), ⟨fun t _ _ => rfl, ?_⟩⟩
  intro s t hs hst ht
  simp only [seg2, Opt3Spec.pres]
  constructor <;> linarith

/-- **The admission event** at load `2`: a genuine change of membership, between the actual boundary
presents `seg1 2` and `seg2 2`. -/
theorem event_2 : OEvent (spec.attachAllowed ini) (seg1 2) (seg2 2) := by
  unfold seg1 seg2
  rw [Opt3Spec.attach_event_iff]
  refine ⟨seg1_valid (by norm_num), seg2_valid (le_refl 2), rfl, rfl, rfl, ?_⟩
  simp [ini, dat]

/-- **A run: segment ; admission event ; segment** through the shared boundary presents. -/
theorem bearing_run : Run bDyn 0 3 (seg1 0) (seg2 3) :=
  Run.seq (Run.seg (by norm_num) (seg1_adm (le_refl 0)))
    (Run.seq (Run.ev (a := 2) event_2) (Run.seg (by norm_num) (seg2_adm (le_refl 2))))

/-- **The load persists across the event while the settlement jumps `3/2 → 1`.** -/
theorem event_jump : (seg1 2).σ = 3 / 2 ∧ (seg2 2).σ = 1 ∧ (seg1 2).x = (seg2 2).x := by
  norm_num [seg1, seg2, σ1, Opt3Spec.pres]

/-- **Membership changes**: member 2 is absent before and present after, with an installed datum
meeting the admission premise. -/
theorem event_admits :
    ¬ spec.whole.mem (seg1 2).G 2 ∧ spec.whole.mem (seg2 2).G 2 ∧
      ∃ h : spec.whole.mem (seg2 2).G 2, ini ((seg2 2).a 2 h) := by
  refine ⟨?_, Opt3Spec.memb_true 2, Opt3Spec.memb_true 2, ?_⟩
  · show ¬ Opt3Spec.memb false 2
    intro h
    rcases h with h | h
    · exact h rfl
    · exact absurd h (by decide)
  · simp [seg2, Opt3Spec.pres, ini, dat]

/-- **The Boolean query "member 1 is strictly engaged" (`1 < σ`) is true before the admission and
false after it.** -/
theorem engaged_flips : 1 < (seg1 2).σ ∧ ¬ 1 < (seg2 2).σ := by
  norm_num [seg1, seg2, σ1, Opt3Spec.pres]

/-- **The flip is instantaneous.**  The strict test `1 < σ` is false only at the admission instant
(`t = 2`, exactly at contact, reaction `0`); for every later load in family 2 it is true again. -/
theorem engaged_again {t : ℝ} (ht : 2 < t) : 1 < (seg2 t).σ := by
  simp only [seg2, Opt3Spec.pres]; linarith

/-- The settlement of family 1 has a kink at engagement: its slope changes from `1` to `1/2`. -/
theorem seg1_kink : (seg1 1).σ - (seg1 0).σ ≠ (seg1 2).σ - (seg1 1).σ := by
  norm_num [seg1, σ1, Opt3Spec.pres]

/-- **Exact engagement time.**  Along family 1 on `[0,2]` the test `σ < 1` holds exactly until
`τ = 1`, where `σ = 1`. -/
theorem engagement_time : ∃ τ : ℝ, τ = 1 ∧ (seg1 τ).σ = 1 ∧ ∀ t, 0 ≤ t → t < τ → (seg1 t).σ < 1 := by
  have hrate : (RBoundLaw (fun p : OPres spec.whole => p.σ) (1 : ℝ)).Adm 0 2 seg1 :=
    (seg1_adm (a := 0) (b := 2) (le_refl 0)).2.2
  obtain ⟨τ, h1, h2, h3, h4, _⟩ := RBoundLaw.exists_first_crossing
    (ch := fun p : OPres spec.whole => p.σ) (ρ := (1 : ℝ)) (a := 0) (b := 2) (p := seg1)
    (by norm_num) (by norm_num) hrate (θ := 1) (by norm_num [seg1, σ1, Opt3Spec.pres])
    (by norm_num [seg1, σ1, Opt3Spec.pres])
  have hτ : τ = 1 := by
    simp only [seg1, Opt3Spec.pres, σ1] at h3
    split_ifs at h3 with hc
    · exact h3
    · linarith
  exact ⟨τ, hτ, by simpa [hτ] using h3, fun t ht0 htτ => h4 t ht0 htτ⟩

/-! ## Admission cannot raise the settlement; maintenance across events -/

/-- Arithmetic core of admission monotonicity. -/
theorem bearing_arith (c0 k g σ σ' r1 r1' r2' P : ℝ) (h0 : 0 < c0) (hk : 0 < k)
    (hr1 : (σ ≤ g ∧ r1 = 0) ∨ (g ≤ σ ∧ r1 = k * (σ - g)))
    (hr1' : (σ' ≤ g ∧ r1' = 0) ∨ (g ≤ σ' ∧ r1' = k * (σ' - g))) (hr2 : 0 ≤ r2')
    (hb : c0 * σ + r1 = P) (hb' : c0 * σ' + r1' + r2' = P) : σ' ≤ σ := by
  by_contra hn
  have hlt : σ < σ' := lt_of_not_ge hn
  have hmono : r1 ≤ r1' := by
    rcases hr1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hr1' with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rw [b1, b2]
    · rw [b1, b2]; exact mul_nonneg hk.le (by linarith)
    · exfalso; linarith
    · rw [b1, b2]; exact mul_le_mul_of_nonneg_left (by linarith) hk.le
  nlinarith [mul_pos h0 (sub_pos.2 hlt)]

/-- **Event monotonicity** (proved from formation).  An admission event does not raise the
settlement. -/
theorem bearing_event_monotone {p q : OPres spec.whole}
    (h : OEvent (spec.attachAllowed ini) p q) : q.σ ≤ p.σ := by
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
  obtain ⟨⟨g0, hP, hs0, hr0⟩, ⟨g1, _, hs1, hr1⟩, hb2⟩ := hp
  obtain ⟨⟨g0', _, _, hr0'⟩, ⟨g1', _, _, hr1'⟩, ⟨g2', _, hs2', hr2'⟩, hb3⟩ := hq
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [spec, ini, if_true, if_neg h10, if_neg h20] at *
  rw [← e0] at hr0'
  rw [← e1] at hr1'
  obtain ⟨hi1, hi2⟩ := hi
  have hr2n : 0 ≤ r' 2 (Opt3Spec.memb_true 2) := by
    rcases hr2' with ⟨_, b⟩ | ⟨_, b⟩
    · rw [b]
    · rw [b]; exact mul_nonneg g2'.le (by linarith)
  rw [hr0] at hb2
  rw [hr0'] at hb3
  exact bearing_arith _ _ _ _ _ _ _ _ _ g0 g1 hr1 hr1' hr2n hb2 hb3

/-- **Maintenance across admission events.**  Along every run, `σ − t` does not increase. -/
theorem bearing_maintains {a c : ℝ} {p q : OPres spec.whole} (r : Run bDyn a c p q) (C : ℝ) :
    p.σ - a ≤ C → q.σ - c ≤ C := by
  refine Run.maintains (D := bDyn) (Inv := fun t p => p.σ - t ≤ C) ?_ ?_ r
  · intro a b p hab h hi
    have := (h.2.2 a b (le_refl a) hab (le_refl b)).1
    simp only at this ⊢
    linarith
  · intro t x y h hi
    have := bearing_event_monotone h
    simp only at hi ⊢
    linarith

end

end ASIInterp.BearingR
