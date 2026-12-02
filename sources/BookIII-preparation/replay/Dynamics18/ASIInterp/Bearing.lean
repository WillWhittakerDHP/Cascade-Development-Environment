import ASIMath.Whole
import ASIMath.Run
import ASIMath.Rate
import ASIMath.Context

/-!
# ASIInterp.Bearing — unilateral contact: a load shared among bearings, a contact kink, a membership event

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.

## Interpretation (assumptions are supplied, not derived)

A rigid beam settles by `σ` (shared assignment) under an exogenous load `P`.  Member `A` bears from
`σ ≥ 0`; member `B` is a **unilateral** (contact) bearing with gap `1`: it carries nothing while
`σ ≤ 1` and `σ − 1` once `σ ≥ 1`; member `C` is a bearing of stiffness `k3` that is *attached by an
event* (stiffness `0` is exactly "absent": its reaction is `0` under the same law).  Balance: the
reactions sum to the load.  This is a quasi-static contact/balance model with a drifting load `P(t) = t`;
it has no inertia, creep, or friction, and no actual-house warrant is claimed.

Contrast with `ASIInterp.Thermal`: the response law is **not a smooth/linear law** (contact is a
disjunction with a kink at engagement), the exogenous reference `P` is non-trivial, and the
connection event is modelled as a stiffness increase of an always-present member `C` (stiffness
`0` = no load path); it is NOT the R13 membership (`act`/`Pres`) machinery, which neither
interpretation uses.  The rate bound `1` and the event relation are stipulated, not derived.

Time domain: core `Rat`.  No completeness used.

## Demonstrated

* `Bg.whole_formed`: a formed present is a `Formed` completion of the relocated R13 `Whole` (ONE
  direction only; `Formed` is weaker: it admits e.g. `σ < 0`).
* `seg1`, `seg2`: nonconstant, formed throughout, with **a kink** (`seg1_kink`) and rate bound `1`.
* `bearing_run`: seg ; **attachment event** ; seg through the actual boundary presents; `event_jump`.
* Boolean query "B engaged" (`1 ≤ σ`): `seg1_engaged_iff`, `seg2_engaged`, and the generic
  `engage_time`/`engage_time_le` lower bounds on the time to engagement (strict `1<σ` and non-strict `1≤σ`) for every admissible segment.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Bearing

open ASIMath

/-- A bearing present: attached stiffness `k3`, exogenous load `P`, shared settlement `σ`,
and reactions `rA rB rC`. -/
structure Bg where
  k3 : Rat
  P : Rat
  σ : Rat
  rA : Rat
  rB : Rat
  rC : Rat

/-- Formation: each member's law at the shared `σ`, and the balance. -/
def Bg.Φ (x : Bg) : Prop :=
  (0 ≤ x.σ ∧ x.rA = x.σ) ∧
  ((x.σ ≤ 1 ∧ x.rB = 0) ∨ (1 ≤ x.σ ∧ x.rB = x.σ - 1)) ∧
  (0 ≤ x.k3 ∧ x.rC = x.k3 * x.σ) ∧
  x.rA + x.rB + x.rC = x.P

/-- The R13 whole: three members (`0 = A`, `1 = B`, `2 = C`), datum `(k, gap)`, unilateral law,
exogenous load as the reference, balance `Σ r = P`. -/
abbrev bearingWhole : Whole where
  M := Fin 3
  D := Rat × Rat
  BD := Unit
  X := Rat
  S := Rat
  V := Rat
  act := fun _ => True
  bd := fun _ => ()
  law := fun d σ v => (σ ≤ d.2 ∧ v = 0) ∨ (d.2 ≤ σ ∧ v = d.1 * (σ - d.2))
  bal := fun P _ r => r 0 + r 1 + r 2 = P

def Bg.cx (x : Bg) : Cx bearingWhole :=
  ⟨fun m => if m.val = 0 then (1, 0) else if m.val = 1 then (1, 1) else (x.k3, 0), x.P⟩

def Bg.resp (x : Bg) : Fin 3 → Rat :=
  fun m => if m.val = 0 then x.rA else if m.val = 1 then x.rB else x.rC

/-- **Correspondence (one direction).**  A formed bearing present is a `Formed` completion of the
relocated whole. -/
theorem Bg.whole_formed (x : Bg) (h : x.Φ) : bearingWhole.Formed x.cx x.σ x.resp := by
  obtain ⟨⟨h0, hA⟩, hB, ⟨hk, hC⟩, hbal⟩ := h
  refine ⟨?_, ?_⟩
  · intro m _
    rcases m with ⟨i, hi⟩
    simp only [Bg.cx, Bg.resp]
    match i, hi with
    | 0, _ => right; simp; grind
    | 1, _ =>
      simp
      rcases hB with ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨a, b⟩
      · right; exact ⟨a, by grind⟩
    | 2, _ => right; simp; grind
  · show x.resp 0 + x.resp 1 + x.resp 2 = x.P
    simp [Bg.resp]; exact hbal

/-! ## Dynamics -/

/-- Attachment of a bearing: load persists, stiffness increases, both sides formed.  Settlement and
reactions are re-determined by the balance, not declared to persist. -/
def Bg.E (x y : Bg) : Prop := x.Φ ∧ y.Φ ∧ y.P = x.P ∧ x.k3 < y.k3

/-- Segments: formed throughout, attached stiffness constant, settlement rate-bounded by `1`. -/
def bearingDyn : Dyn Rat Bg :=
  Dyn.ofFormation Bg.Φ
    (ILaw.inf (ConstOn Bg.k3) (RBoundLaw Bg.σ (1 : Rat)))
    Bg.E
    (fun a x _ => ⟨constOn_unit Bg.k3 a x, rbound_unit Bg.σ _ a x⟩)
    (fun h => ⟨h.1, h.2.1⟩)

/-- Family 1: `k3 = 0`, load `P = t`; settlement `t` until contact at `t = 1`, then `(t+1)/2`. -/
def seg1 (t : Rat) : Bg :=
  if t ≤ 1 then ⟨0, t, t, t, 0, 0⟩ else ⟨0, t, (t + 1) / 2, (t + 1) / 2, (t - 1) / 2, 0⟩

/-- Family 2 (after attachment, `k3 = 1`): `σ = (t+1)/3`, valid for `t ≥ 2`. -/
def seg2 (t : Rat) : Bg :=
  ⟨1, t, (t + 1) / 3, (t + 1) / 3, (t - 2) / 3, (t + 1) / 3⟩

theorem seg1_k3 (t : Rat) : (seg1 t).k3 = 0 := by unfold seg1; split <;> rfl

theorem seg1_P (t : Rat) : (seg1 t).P = t := by unfold seg1; split <;> rfl

theorem seg1_two : seg1 2 = ⟨0, 2, 3 / 2, 3 / 2, 1 / 2, 0⟩ := by
  unfold seg1; rw [if_neg (by grind)]; congr 1 <;> grind

theorem seg1_formed {t : Rat} (h : 0 ≤ t) : (seg1 t).Φ := by
  unfold seg1
  by_cases h1 : t ≤ 1
  · rw [if_pos h1]; unfold Bg.Φ; simp only; refine ⟨⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> grind
  · rw [if_neg h1]; unfold Bg.Φ; simp only; refine ⟨⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> grind

theorem seg2_formed {t : Rat} (h : 2 ≤ t) : (seg2 t).Φ := by
  unfold seg2 Bg.Φ; simp only
  refine ⟨⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> grind

theorem seg1_adm {a b : Rat} (ha : 0 ≤ a) : bearingDyn.L.Adm a b seg1 := by
  refine ⟨fun t h _ => seg1_formed (by grind), ?_, ?_⟩
  · intro t _ _; rw [seg1_k3, seg1_k3]
  · intro s t hs hst ht
    unfold seg1
    split <;> split <;> simp only <;> constructor <;> grind

theorem seg2_adm {a b : Rat} (ha : 2 ≤ a) : bearingDyn.L.Adm a b seg2 := by
  refine ⟨fun t h _ => seg2_formed (by grind), ?_, ?_⟩
  · intro t _ _; rfl
  · intro s t hs hst ht
    simp only [seg2]
    constructor <;> grind

theorem event_12 : Bg.E (seg1 2) (seg2 2) := by
  refine ⟨seg1_formed (by grind), seg2_formed (by grind), ?_, ?_⟩
  · rw [seg1_P]; rfl
  · rw [seg1_k3]; show (0:Rat) < 1; grind

/-- **The attachment redistributes load: settlement drops across the event** (`3/2 → 1`). -/
theorem event_jump : (seg1 2).σ = 3 / 2 ∧ (seg2 2).σ = 1 := by
  rw [seg1_two]; simp only [seg2]; grind

theorem bearing_run : Run bearingDyn 0 5 (seg1 0) (seg2 5) :=
  Run.seq (Run.seg (by grind) (seg1_adm (by grind)))
    (Run.seq (Run.ev (a := 2) event_12) (Run.seg (by grind) (seg2_adm (by grind))))

/-- **The contact kink**: the settlement slope halves at engagement (not a single affine law). -/
theorem seg1_kink : (seg1 1).σ - (seg1 0).σ = 1 ∧ (seg1 2).σ - (seg1 1).σ = 1 / 2 := by
  unfold seg1; simp; grind

/-- Boolean query "B engaged" (`1 ≤ σ`) along family 1. -/
theorem seg1_engaged_iff {t : Rat} (h : 0 ≤ t) : 1 ≤ (seg1 t).σ ↔ 1 ≤ t := by
  unfold seg1
  by_cases h1 : t ≤ 1
  · rw [if_pos h1]; (try simp only); (try grind)
  · rw [if_neg h1]; (try simp only); (try grind)

/-- After the attachment, `B` stays engaged (and carries `(t−2)/3`). -/
theorem seg2_engaged {t : Rat} (h : 2 ≤ t) : 1 ≤ (seg2 t).σ ∧ (seg2 t).rB = (t - 2) / 3 := by
  unfold seg2; simp; grind

/-- **Lower bound on the time to engagement**, for every admissible segment: if `σ > 1` at `t`,
then `1 − σ(a) < t − a`. -/
theorem engage_time {a b t : Rat} {p : Rat → Bg} (h : bearingDyn.L.Adm a b p)
    (hat : a ≤ t) (htb : t ≤ b) (hv : 1 < (p t).σ) : 1 - (p a).σ < 1 * (t - a) :=
  RBoundLaw.enter_lower_bound h.2.2 hat htb hv

/-- Non-strict version for the documented query `1 ≤ σ`: `1 − σ(a) ≤ t − a`. -/
theorem engage_time_le {a b t : Rat} {p : Rat → Bg} (h : bearingDyn.L.Adm a b p)
    (hat : a ≤ t) (htb : t ≤ b) (hv : 1 ≤ (p t).σ) : 1 - (p a).σ ≤ 1 * (t - a) := by
  have := (h.2.2 a t (tle_refl a) hat htb).1
  grind

end ASIInterp.Bearing
