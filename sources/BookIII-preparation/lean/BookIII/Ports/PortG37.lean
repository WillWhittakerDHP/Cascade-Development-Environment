import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Cascade.Family

/-!
# Cascade.Port.G37 — endpoint agreement of the parts against one joint history through the interval

Native Book III port (draft) of the connector example of ASI Generalization37
(`history/asi/returns/Generalization/37/ASI_Generalization37_Return/source/ASI_Generalization37.lean`, v3,
SHA-256 `824db034…`), in its original numbers.  No `sorry`, no `axiom`.

## What is copied from the source model, and what is not

Copied, definition for definition (Dynamics01 `ThermalJunction`): `Bearer`, `Junction`, `Junction.Formed`
(positive installed conductances, reference in the installed range, quasi-static balance
`gh * (ref - T) = G * T`), `solve`, and the component segment law `jLaw` = formed at every instant of the closed
interval and bearer constant on it (`SegAdm`).  The quasi-static law has NO continuity or rate clause.

**The joint law** is the segment law of the source's
`JD := pairDyn initDyn passDyn Junction.key Junction.key thermal.conn.C` (Dynamics18 `pair_adm_iff`): a joint
profile `q` is admissible on `[a, b]` exactly when its first component is a component segment, its second
component is a component segment, and the connector holds AT EVERY INSTANT of the closed interval.  The
connector is the one-way thermal one (`conn_C_iff`): passive hot-side reference = initiator temperature
(`Conn`).  Here it is `JointAdm`.

Not copied: the historical `Dyn`/`Hist` types, events, and durations.  A "joint history" in this file is ONE
event-free joint segment (`JointAdm a b q`); the source's `adverse_no_joint` is about every event-free `Hist`
of `JD`, which is a finite concatenation of such segments, so `adverse_not_joint` below (no joint segment on
ANY interval `[a, b]` containing an interior instant) is the same obstruction piece by piece — but that
reduction is not formalized here.

## Results

* `same_laws`, `endpoint_presents`: one initiator profile `pI` and two passive profiles `pC`, `pA` on `[0, 1]`,
  all on the bearer `β = ⟨1, [1], 0, 100⟩`, all component segments, with EQUAL endpoint presents at `0` and `1`.
* `compat_joint`: `(pI, pC)` is a joint segment on `[0, 1]`.
* `adverse_conn_fail`, `adverse_not_joint`: `pA` has reference `Tᵢ + t (1 - t)`; the connector fails at every
  `t ∈ (0, 1)`, so `(pI, pA)` is no joint segment on any interval containing an interior instant.
* `endpoint_agreement_not_joint_realizability` (headline) and the answer-field form
  `joint_open_on_endpoint_record` / `joint_determined_by_interval_connector`.
* **What is needed along the interval** (`joint_iff_forced`): over a given initiator segment and a passive
  start bearer `βp`, the joint segments are exactly the passive profiles with
  `p₂ t = solve βp (p₁ t).T` at EVERY instant (and the initiator temperature in `βp`'s range throughout).
  `forced_passive`: over `pI` on `β`, the passive part is `pC` at every instant.
* **Exact scope of the endpoint countermodel.**
  `adverse_pair_specific`: the failure is of the PAIR — `pA` is the passive part of a joint segment over a
  different initiator (`hA2`), which differs from `pI` at every interior instant.
  `endpoints_do_not_fix_interior_under_connector`: with the connector throughout, the endpoint presents still
  do not fix the interior (`href'`), because the component law has no rate or continuity clause.
  `interval_datum_needed`: agreement with the connector at any finite set of instants that misses one interior
  instant is not enough (stated for the two endpoints plus one further sample point `s`: a bump vanishing at
  `0`, `s`, `1` still breaks the connector elsewhere).
-/

set_option autoImplicit false

namespace Cascade.Port.G37

open Cascade.Answer Cascade.Family

noncomputable section

/-! ## The model (copied from Dynamics01 `ThermalJunction`) -/

/-- Installed hot conductance, installed cold branches, installed range of the reference. -/
@[ext] structure Bearer where
  gh : ℝ
  cold : List ℝ
  lo : ℝ
  hi : ℝ

/-- Total cold conductance. -/
def Bearer.G (β : Bearer) : ℝ := β.cold.sum

/-- Positive installed conductances. -/
def Bearer.Inst (β : Bearer) : Prop := 0 < β.gh ∧ ∀ g ∈ β.cold, 0 < g

/-- A junction present: bearer, hot-side reference, temperature. -/
@[ext] structure Junction where
  b : Bearer
  ref : ℝ
  T : ℝ

/-- Formation: installed data positive, reference in range, quasi-static balance. -/
def Junction.Formed (x : Junction) : Prop :=
  x.b.Inst ∧ x.b.lo ≤ x.ref ∧ x.ref ≤ x.b.hi ∧ x.b.gh * (x.ref - x.T) = x.b.G * x.T

/-- The completion of a bearer at a reference. -/
def solve (β : Bearer) (r : ℝ) : Junction := ⟨β, r, β.gh * r / (β.gh + β.G)⟩

theorem Bearer.den_pos {β : Bearer} (h : β.Inst) : 0 < β.gh + β.G :=
  add_pos_of_pos_of_nonneg h.1 (List.sum_nonneg fun g hg => le_of_lt (h.2 g hg))

theorem solve_formed {β : Bearer} {r : ℝ} (h : β.Inst) (h1 : β.lo ≤ r) (h2 : r ≤ β.hi) :
    (solve β r).Formed := by
  refine ⟨h, h1, h2, ?_⟩
  have hd : β.gh + β.G ≠ 0 := ne_of_gt (Bearer.den_pos h)
  have hT : β.gh * r / (β.gh + β.G) * (β.gh + β.G) = β.gh * r := div_mul_cancel₀ _ hd
  show β.gh * (r - β.gh * r / (β.gh + β.G)) = β.G * (β.gh * r / (β.gh + β.G))
  linear_combination (-1 : ℝ) * hT

theorem Junction.Formed.T_eq {x : Junction} (h : x.Formed) : x.T = x.b.gh * x.ref / (x.b.gh + x.b.G) := by
  have hd : x.b.gh + x.b.G ≠ 0 := ne_of_gt (Bearer.den_pos h.1)
  have hbal : x.b.gh * (x.ref - x.T) = x.b.G * x.T := h.2.2.2
  rw [eq_div_iff hd]
  linear_combination (-1 : ℝ) * hbal

/-- A formed junction is the completion of its bearer at its reference. -/
theorem Junction.Formed.eq_solve {x : Junction} (h : x.Formed) : x = solve x.b x.ref :=
  Junction.ext rfl rfl h.T_eq

/-- **Component segment law** (`jLaw`): formed at every instant of `[a, b]`, bearer constant. -/
def SegAdm (a b : ℝ) (p : ℝ → Junction) : Prop :=
  (∀ t, a ≤ t → t ≤ b → (p t).Formed) ∧ ∀ t, a ≤ t → t ≤ b → (p t).b = (p a).b

/-- A quasi-static segment driven by any reference profile within the range (`quasi_adm`). -/
theorem quasi_adm {β : Bearer} (hβ : β.Inst) {a b : ℝ} (r : ℝ → ℝ)
    (hr : ∀ t, a ≤ t → t ≤ b → β.lo ≤ r t ∧ r t ≤ β.hi) : SegAdm a b (fun t => solve β (r t)) :=
  ⟨fun t h1 h2 => solve_formed hβ (hr t h1 h2).1 (hr t h1 h2).2, fun _ _ _ => rfl⟩

/-- **The connector** (`thermal.conn.C`): the passive reference is the initiator temperature. -/
def Conn (x₁ x₂ : Junction) : Prop := x₂.ref = x₁.T

/-- **The joint law** (the segment law of `pairDyn initDyn passDyn key key C`): two component segments and the
connector at every instant of the closed interval. -/
def JointAdm (a b : ℝ) (q : ℝ → Junction × Junction) : Prop :=
  SegAdm a b (fun t => (q t).1) ∧ SegAdm a b (fun t => (q t).2) ∧
    ∀ t, a ≤ t → t ≤ b → Conn (q t).1 (q t).2

/-- No joint segment through a connector failure (`not_pair_adm_of_conn_fail`). -/
theorem not_joint_of_conn_fail {a b t : ℝ} {q : ℝ → Junction × Junction} (h1 : a ≤ t) (h2 : t ≤ b)
    (hfail : ¬ Conn (q t).1 (q t).2) : ¬ JointAdm a b q :=
  fun hq => hfail (hq.2.2 t h1 h2)

/-! ## What is needed along the interval -/

/-- **Compatibility along the interval, exactly.**  Over an initiator segment `p₁` on `[a, b]` and a passive
start bearer `βp`, the pair `(p₁, p₂)` is a joint segment if and only if at EVERY instant of `[a, b]` the
initiator temperature lies in `βp`'s range and the passive present is the completion of `βp` at that
temperature.  (Source: `passive_forced`, `every_seg_is_pairSeg`, `pairSeg_adm_iff`.) -/
theorem joint_iff_forced {βp : Bearer} (hβ : βp.Inst) {a b : ℝ} (hab : a ≤ b) {p₁ p₂ : ℝ → Junction}
    (h₁ : SegAdm a b p₁) (hb : (p₂ a).b = βp) :
    JointAdm a b (fun t => (p₁ t, p₂ t)) ↔
      ∀ t, a ≤ t → t ≤ b → (βp.lo ≤ (p₁ t).T ∧ (p₁ t).T ≤ βp.hi) ∧ p₂ t = solve βp (p₁ t).T := by
  constructor
  · rintro ⟨-, h₂, hc⟩ t h1 h2
    have hf : (p₂ t).Formed := h₂.1 t h1 h2
    have hbt : (p₂ t).b = βp := (h₂.2 t h1 h2).trans hb
    have hr : (p₂ t).ref = (p₁ t).T := hc t h1 h2
    have e : p₂ t = solve βp (p₁ t).T := by
      have := hf.eq_solve
      rw [hbt, hr] at this
      exact this
    refine ⟨⟨?_, ?_⟩, e⟩
    · have := hf.2.1
      rw [hbt, hr] at this
      exact this
    · have := hf.2.2.1
      rw [hbt, hr] at this
      exact this
  · intro h
    have ea : p₂ a = solve βp (p₁ a).T := (h a le_rfl hab).2
    refine ⟨h₁, ⟨fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩, fun t h1 h2 => ?_⟩
    · show (p₂ t).Formed
      rw [(h t h1 h2).2]
      exact solve_formed hβ (h t h1 h2).1.1 (h t h1 h2).1.2
    · show (p₂ t).b = (p₂ a).b
      rw [(h t h1 h2).2, ea]
      rfl
    · show (p₂ t).ref = (p₁ t).T
      rw [(h t h1 h2).2]
      rfl

/-! ## The case, in the source's numbers -/

/-- The fixed installed bearer on both sides: hot conductance `1`, one cold branch `1`, range `[0, 100]`. -/
def β : Bearer := ⟨1, [1], 0, 100⟩

theorem β_inst : β.Inst :=
  ⟨one_pos, fun g hg => by rw [show g = 1 from List.mem_singleton.1 hg]; exact one_pos⟩

theorem β_G : β.G = 1 := List.sum_singleton

theorem solve_T (r : ℝ) : (solve β r).T = r / 2 := by
  show β.gh * r / (β.gh + β.G) = r / 2
  rw [β_G]
  show (1 : ℝ) * r / (1 + 1) = r / 2
  ring

/-- The supplied initiating reference on `[0, 1]`. -/
def href (t : ℝ) : ℝ := 10 + 5 * t

/-- The initiator profile. -/
def pI (t : ℝ) : Junction := solve β (href t)

/-- The interior perturbation `t (1 - t)`. -/
def bump (t : ℝ) : ℝ := t * (1 - t)

/-- Compatible passive profile: reference = initiator temperature. -/
def pC (t : ℝ) : Junction := solve β (pI t).T

/-- Adverse passive profile: reference = initiator temperature `+ t (1 - t)`. -/
def pA (t : ℝ) : Junction := solve β ((pI t).T + bump t)

theorem pI_T (t : ℝ) : (pI t).T = (10 + 5 * t) / 2 := solve_T _

theorem pC_T (t : ℝ) : (pC t).T = (10 + 5 * t) / 4 := by
  show (solve β (pI t).T).T = _
  rw [solve_T, pI_T]
  ring

theorem pA_ref (t : ℝ) : (pA t).ref = (pI t).T + bump t := rfl

theorem bump_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < bump t := mul_pos h0 (by linarith)

theorem bump_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bump t := mul_nonneg h0 (by linarith)

theorem bump_le {t : ℝ} : bump t ≤ 1 / 4 := by
  unfold bump
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem hI : SegAdm 0 1 pI :=
  quasi_adm β_inst href fun t _ _ =>
    ⟨show (0 : ℝ) ≤ 10 + 5 * t by linarith, show 10 + 5 * t ≤ (100 : ℝ) by linarith⟩

theorem hC : SegAdm 0 1 pC :=
  quasi_adm β_inst (fun t => (pI t).T) fun t _ _ =>
    ⟨show (0 : ℝ) ≤ (pI t).T by rw [pI_T]; linarith, show (pI t).T ≤ (100 : ℝ) by rw [pI_T]; linarith⟩

theorem hA : SegAdm 0 1 pA :=
  quasi_adm β_inst (fun t => (pI t).T + bump t) fun t h1 h2 =>
    ⟨show (0 : ℝ) ≤ (pI t).T + bump t by rw [pI_T]; linarith [bump_nonneg h1 h2],
     show (pI t).T + bump t ≤ (100 : ℝ) by rw [pI_T]; linarith [@bump_le t]⟩

/-- **Same fixed laws, same bearer.** -/
theorem same_laws :
    SegAdm 0 1 pI ∧ SegAdm 0 1 pC ∧ SegAdm 0 1 pA ∧ ∀ t, (pI t).b = β ∧ (pC t).b = β ∧ (pA t).b = β :=
  ⟨hI, hC, hA, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem pA_zero : pA 0 = pC 0 := by
  show solve β ((pI 0).T + 0 * (1 - 0)) = solve β (pI 0).T
  rw [show (pI 0).T + 0 * (1 - 0) = (pI 0).T by ring]

theorem pA_one : pA 1 = pC 1 := by
  show solve β ((pI 1).T + 1 * (1 - 1)) = solve β (pI 1).T
  rw [show (pI 1).T + 1 * (1 - 1) = (pI 1).T by ring]

/-- **The whole endpoint presents agree** (bearer, reference, temperature), at `0` and at `1`. -/
theorem endpoint_presents : (pI 0, pA 0) = (pI 0, pC 0) ∧ (pI 1, pA 1) = (pI 1, pC 1) := by
  rw [pA_zero, pA_one]
  exact ⟨rfl, rfl⟩

/-- The compatible pair satisfies the connector at every instant. -/
theorem compat_conn (t : ℝ) : Conn (pI t) (pC t) := rfl

/-- **The compatible pair is a joint segment on `[0, 1]`.** -/
theorem compat_joint : JointAdm 0 1 (fun t => (pI t, pC t)) := ⟨hI, hC, fun t _ _ => compat_conn t⟩

/-- **The adverse pair fails the connector at every interior instant**, by exactly `t (1 - t)`. -/
theorem adverse_gap (t : ℝ) : (pA t).ref - (pI t).T = t * (1 - t) := by
  rw [pA_ref]
  unfold bump
  ring

theorem adverse_conn_fail {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ¬ Conn (pI t) (pA t) := by
  intro h
  have h' : (pA t).ref = (pI t).T := h
  rw [pA_ref] at h'
  linarith [bump_pos h0 h1]

/-- **No joint segment through the adverse pair** on any interval containing an interior instant of `[0, 1]`. -/
theorem adverse_not_joint {a b t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) (h0 : 0 < t) (ht : t < 1) :
    ¬ JointAdm a b (fun s => (pI s, pA s)) :=
  not_joint_of_conn_fail h1 h2 (adverse_conn_fail h0 ht)

/-- **Endpoint agreement of the parts is not joint realizability through the interval.**  Same component laws
on the same bearer; equal whole endpoint presents; one pair is a joint segment; the other violates the joint
law at every interior instant and is no joint segment on `[0, 1]`. -/
theorem endpoint_agreement_not_joint_realizability :
    (SegAdm 0 1 pI ∧ SegAdm 0 1 pC ∧ SegAdm 0 1 pA) ∧
    ((pI 0, pA 0) = (pI 0, pC 0) ∧ (pI 1, pA 1) = (pI 1, pC 1)) ∧
    JointAdm 0 1 (fun t => (pI t, pC t)) ∧
    (∀ t, 0 < t → t < 1 → ¬ Conn (pI t) (pA t)) ∧
    ¬ JointAdm 0 1 (fun t => (pI t, pA t)) :=
  ⟨⟨hI, hC, hA⟩, endpoint_presents, compat_joint, fun _ h0 h1 => adverse_conn_fail h0 h1,
    adverse_not_joint (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Over `pI` on `β` the passive part is forced at every instant**: any joint segment on `[0, 1]` whose
initiator is `pI` and whose passive start bearer is `β` has passive profile `pC` throughout. -/
theorem forced_passive {p₂ : ℝ → Junction} (hb : (p₂ 0).b = β)
    (hj : JointAdm 0 1 (fun t => (pI t, p₂ t))) : ∀ t, 0 ≤ t → t ≤ 1 → p₂ t = pC t :=
  fun t h1 h2 => ((joint_iff_forced β_inst zero_le_one hI hb).1 hj t h1 h2).2

/-! ## The same statement as an answer field -/

/-- Passive component segments on `[0, 1]` (the separate family; no connector). -/
def passiveSegs : Set (ℝ → Junction) := {p | SegAdm 0 1 p}

/-- The endpoint record of the passive part: its whole presents at `0` and at `1`. -/
def endpointRecord (p : ℝ → Junction) : Prop := p 0 = pC 0 ∧ p 1 = pC 1

/-- The question: is the pair with the held initiator `pI` one joint segment on `[0, 1]`? -/
def jointlyRealized (p : ℝ → Junction) : Prop := JointAdm 0 1 (fun t => (pI t, p t))

/-- **On the endpoint record the question is open**: `pC` yes, `pA` no. -/
theorem joint_open_on_endpoint_record :
    Field.Underdetermined (restrict passiveSegs endpointRecord) jointlyRealized :=
  ⟨pC, ⟨hC, rfl, rfl⟩, pA, ⟨hA, pA_zero, pA_one⟩, fun h =>
    adverse_not_joint (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Eq.mp h compat_joint)⟩

/-- The interval datum: the connector with `pI` at every instant of `[0, 1]`. -/
def connectorThroughout (p : ℝ → Junction) : Prop := ∀ t, 0 ≤ t → t ≤ 1 → Conn (pI t) (p t)

/-- **With the connector exposed along the interval the question is determined**, and the profile is `pC`
at every instant. -/
theorem joint_determined_by_interval_connector :
    Field.Determined (restrict passiveSegs connectorThroughout) jointlyRealized True ∧
    ∀ p ∈ restrict (restrict passiveSegs endpointRecord) connectorThroughout,
      ∀ t, 0 ≤ t → t ≤ 1 → p t = pC t := by
  refine ⟨⟨⟨pC, hC, fun t _ _ => compat_conn t⟩, fun p hp => eq_true ⟨hI, hp.1, hp.2⟩⟩, ?_⟩
  rintro p ⟨⟨hp, h0, -⟩, hc⟩ t h1 h2
  have hb : (p 0).b = β := by rw [h0]; rfl
  exact forced_passive hb ⟨hI, hp, hc⟩ t h1 h2

/-! ## Exact scope of the endpoint countermodel -/

/-- A joint segment driven by a hot-side reference profile (`pairSeg`). -/
def pairSeg (h : ℝ → ℝ) : ℝ → Junction × Junction := fun t => (solve β (h t), solve β (solve β (h t)).T)

theorem pairSeg_joint {a b : ℝ} (h : ℝ → ℝ) (hr : ∀ t, a ≤ t → t ≤ b → 0 ≤ h t ∧ h t ≤ 100) :
    JointAdm a b (pairSeg h) :=
  ⟨quasi_adm β_inst h hr,
    quasi_adm β_inst (fun t => (solve β (h t)).T) fun t h1 h2 => by
      show (0 : ℝ) ≤ (solve β (h t)).T ∧ (solve β (h t)).T ≤ 100
      rw [solve_T]
      constructor <;> linarith [(hr t h1 h2).1, (hr t h1 h2).2],
    fun _ _ _ => rfl⟩

/-- A different initiating reference `10 + 5t + 2 t (1 - t)`. -/
def hA2 (t : ℝ) : ℝ := 10 + 5 * t + 2 * (t * (1 - t))

/-- **The failure is of the pair, not of `pA`**: `pA` is the passive part of a joint segment on `[0, 1]` over
the initiator driven by `hA2`, and that initiator differs from `pI` at every interior instant. -/
theorem adverse_pair_specific :
    JointAdm 0 1 (pairSeg hA2) ∧ (∀ t, (pairSeg hA2 t).2 = pA t) ∧
      ∀ t, 0 < t → t < 1 → (pairSeg hA2 t).1 ≠ pI t := by
  refine ⟨pairSeg_joint hA2 fun t h1 h2 => ⟨?_, ?_⟩, fun t => ?_, fun t h0 h1 h => ?_⟩
  · show (0 : ℝ) ≤ hA2 t
    unfold hA2
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 - t)]
  · show hA2 t ≤ (100 : ℝ)
    unfold hA2
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 - t), sq_nonneg (t - 1 / 2)]
  · show solve β (solve β (hA2 t)).T = solve β ((pI t).T + bump t)
    rw [solve_T, pI_T]
    unfold hA2 bump
    ring_nf
  · have := congrArg Junction.ref h
    change hA2 t = href t at this
    unfold hA2 href at this
    nlinarith [mul_pos h0 (by linarith : (0 : ℝ) < 1 - t)]

/-- An alternative initiating reference with the same endpoint values. -/
def href' (t : ℝ) : ℝ := 10 + 5 * t - 10 * (t * (1 - t))

/-- **The connector does not rescue the endpoint record.**  Two joint segments on `[0, 1]` (connector
throughout in both) with the same whole joint endpoint presents and different interiors: the quasi-static
component law admits any in-range reference profile. -/
theorem endpoints_do_not_fix_interior_under_connector :
    JointAdm 0 1 (pairSeg href) ∧ JointAdm 0 1 (pairSeg href') ∧
      pairSeg href' 0 = pairSeg href 0 ∧ pairSeg href' 1 = pairSeg href 1 ∧
      ∀ t, 0 < t → t < 1 → pairSeg href' t ≠ pairSeg href t := by
  refine ⟨pairSeg_joint href fun t h1 h2 => ⟨?_, ?_⟩, pairSeg_joint href' fun t h1 h2 => ⟨?_, ?_⟩, ?_, ?_,
    fun t h0 h1 h => ?_⟩
  · show (0 : ℝ) ≤ href t
    unfold href; linarith
  · show href t ≤ (100 : ℝ)
    unfold href; linarith
  · show (0 : ℝ) ≤ href' t
    unfold href'
    nlinarith [sq_nonneg (t - 1 / 2)]
  · show href' t ≤ (100 : ℝ)
    unfold href'
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 - t)]
  · show (solve β (href' 0), solve β (solve β (href' 0)).T) = (solve β (href 0), solve β (solve β (href 0)).T)
    rw [show href' 0 = href 0 by unfold href' href; ring]
  · show (solve β (href' 1), solve β (solve β (href' 1)).T) = (solve β (href 1), solve β (solve β (href 1)).T)
    rw [show href' 1 = href 1 by unfold href' href; ring]
  · have := congrArg (fun q : Junction × Junction => q.1.ref) h
    change href' t = href t at this
    unfold href' href at this
    nlinarith [mul_pos h0 (by linarith : (0 : ℝ) < 1 - t)]

/-- The compatible joint segment is the `pairSeg` of the supplied reference. -/
theorem pairSeg_href : pairSeg href = fun t => (pI t, pC t) := rfl

/-- A passive profile that meets the connector at `0`, at `1` and at one more sampled instant `s`, and misses
it elsewhere: reference `Tᵢ + t (1 - t) (t - s)²`. -/
def pS (s t : ℝ) : Junction := solve β ((pI t).T + bump t * (t - s) ^ 2)

/-- **Finitely many checked instants do not replace the interval.**  For a sampled instant `s ∈ [0, 1]`:
`pS s` is a passive component segment, agrees with `pC` at `0`, `s` and `1` (so the connector holds there),
and the connector fails at every other interior instant; `(pI, pS s)` is no joint segment on `[0, 1]`. -/
theorem interval_datum_needed {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    SegAdm 0 1 (pS s) ∧ pS s 0 = pC 0 ∧ pS s s = pC s ∧ pS s 1 = pC 1 ∧
      (∀ t, 0 < t → t < 1 → t ≠ s → ¬ Conn (pI t) (pS s t)) ∧
      ¬ JointAdm 0 1 (fun t => (pI t, pS s t)) := by
  have hsq : ∀ t, 0 ≤ t → t ≤ 1 → (t - s) ^ 2 ≤ 1 := fun t h1 h2 => by nlinarith
  have hfail : ∀ t, 0 < t → t < 1 → t ≠ s → ¬ Conn (pI t) (pS s t) := by
    intro t h0 h1 hne h
    have h' : (pI t).T + bump t * (t - s) ^ 2 = (pI t).T := h
    have hp : 0 < bump t * (t - s) ^ 2 :=
      mul_pos (bump_pos h0 h1)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne))))
    linarith
  refine ⟨quasi_adm β_inst (fun t => (pI t).T + bump t * (t - s) ^ 2) fun t h1 h2 => ⟨?_, ?_⟩, ?_, ?_, ?_,
    hfail, ?_⟩
  · show (0 : ℝ) ≤ (pI t).T + bump t * (t - s) ^ 2
    rw [pI_T]
    nlinarith [mul_nonneg (bump_nonneg h1 h2) (sq_nonneg (t - s))]
  · show (pI t).T + bump t * (t - s) ^ 2 ≤ (100 : ℝ)
    rw [pI_T]
    nlinarith [mul_le_mul (@bump_le t) (hsq t h1 h2) (sq_nonneg (t - s)) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  · show solve β ((pI 0).T + 0 * (1 - 0) * (0 - s) ^ 2) = solve β (pI 0).T
    rw [show (pI 0).T + 0 * (1 - 0) * (0 - s) ^ 2 = (pI 0).T by ring]
  · show solve β ((pI s).T + bump s * (s - s) ^ 2) = solve β (pI s).T
    rw [show (pI s).T + bump s * (s - s) ^ 2 = (pI s).T by ring]
  · show solve β ((pI 1).T + 1 * (1 - 1) * (1 - s) ^ 2) = solve β (pI 1).T
    rw [show (pI 1).T + 1 * (1 - 1) * (1 - s) ^ 2 = (pI 1).T by ring]
  · -- pick an interior instant different from `s`
    by_cases h : s = 1 / 2
    · exact not_joint_of_conn_fail (t := 1 / 4) (by norm_num) (by norm_num)
        (hfail (1 / 4) (by norm_num) (by norm_num) (by rw [h]; norm_num))
    · exact not_joint_of_conn_fail (t := 1 / 2) (by norm_num) (by norm_num)
        (hfail (1 / 2) (by norm_num) (by norm_num) (fun e => h e.symm))

end

end Cascade.Port.G37
