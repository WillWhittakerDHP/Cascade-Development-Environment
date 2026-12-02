import ASI_Dynamics18
import ASIDyn.Dynamics13.Interp.Interval

/-!
# ASIDyn.Dynamics18.Interp.Coupled — one coupled-history test: a lawful joint witness and a checked failure

STATUS: Private candidate of the isolated ASI extension (Dynamics18; not accepted, not promoted; Cascade unchanged).
A consumer of the public entry `ASI_Dynamics18`.  Declared two-track case of Dynamics13 `Interp.Interval`; no
physical claim.

**Access beyond the public entry** (checked mechanically: separated review `REVIEW_DYN18_A`, probe `P_access`;
re-run as `verification/AccessD18.lean`).  This module imports the retained interpretation module
`ASIDyn.Dynamics13.Interp.Interval`.  Definitions used: `track`, `lin`, `cube`, `conn`, `joint`
(`= pairDyn (track g₁) (track g₂) id id conn`), `noEv`, `Local`, `Paired`, `EqThroughout`, `merge`, `JointHist`,
`jointHistModel`, `localModel`, `pairedModel`, `IncOn`, `hRecord`, `endRecord`, `startRecord`, `stopRecord`,
`OnLine`, `OnLineH`, `diagHist`,
`changedWitness`, `shifted`, `origWitness`, `Quad`, `OpenCase`, `openModel`, `openReadout`, `OpenEq`, `openYes`,
`openNo`, `secondLaw`.  Retained results cited in proofs: `track_inc`, `changed_line`, `eq_of_line`,
`changed_jointHist`, `diagHist_record`, `changedWitness_record`, `any_interior_instant`, `cube_zero`,
`origWitness_record`, `orig_jointHist_empty`, `openNo_readout`, `open_mixed`.  The connection mathematics is
reached through the public entry: `pairFst`, `pairSnd`, `pairHist`, `pairHist_joint_dur`, `oneSeg`,
`oneSeg_timesAny`, `oneSeg_visits`, `no_joint_of_conn_fail` (Dynamics18 `Pair`); `jointTimes`,
`timeIn_proj_overlap_iff_joint` (Dynamics17 `Joint`); `Dur`, `Dur.Icc`, `Dur.congr`, `Dur.mono`, `Dur.unique`,
`AtLeast`, `Dur.atLeast_iff` (Dynamics16); `DeterminedTrue.intro`, `Mixed.intro` (Dynamics13).

## The case

Two event-free tracks on `[0, 1]`.  A track segment of law `g` has increment `g t − g s` (`track g`).  The connector
is equality of the two readings (`conn`), required at EVERY instant of every joint segment (`pairL`).  The question
is the common-clock joint duration with BOTH readings at least `1/2` (`half`).

## Positive: the shared witness, from component profiles and the connector

| result | declaration |
|---|---|
| the joint witness is `pairHist` on the two component profiles, given the connector throughout; it is the retained `merge`/`diagHist` route | `witness`, `witness_eq_merge` |
| its two projections ARE the separate component one-segment histories (as data) | `witness_proj₁`, `witness_proj₂` |
| from a pair of local `lin` profiles reading `0` at time `0`: the connector holds (retained `changed_line`), the witness is a lawful joint history meeting the endpoint record, and its projections are both at least `1/2` for exactly `1/2` of `[0, 1]` | `witness_from_components` |
| on the WHOLE record fiber of lawful joint histories (endpoint record `(0,0)` at `0`, `(1,1)` at `1`) the joint duration is `1/2`: determined true; so is "at least `1/2`" | `joint_half_determined`, `joint_atLeast_determined` |

Route of `joint_half_determined`: record → (retained `changed_jointHist`, `Hist.maintains`) every visited present is
`(t, t)` → (Dynamics17 `timeIn_proj_overlap_iff_joint`) the projections' common-clock joint set has the duration of
the shared history's joint set → (`Dur.Icc`, `Dur.congr`) that set is `[1/2, 1]` on the open window.

## Adverse: matching endpoint records, lawful profiles, connector failing inside

| result | declaration |
|---|---|
| `t` and `t³` are lawful separate profiles with the same endpoint record (`0` at `0`, `1` at `1`), unequal at every interior instant | `orig_profiles` |
| no joint history has projections visiting exactly those two profiles at an interior instant (`no_joint_of_conn_fail`) | `orig_no_joint` |
| the `lin, cube` joint law admits no segment of positive length on ANY interval, so every `lin, cube` joint history is a single instant | `lin_cube_no_pos_seg`, `lin_cube_hist_point` (adopted from the review) |
| no lawful joint history on `[0, 1]` at all (retained Dynamics13 `orig_jointHist_empty`, its own proof; model scope) | `orig_vacant` |
| for those separate profiles the common-clock joint time with both at least `1/2` is NOT at least `1/2` (it lies in `[3/4, 1]`) | `orig_joint_not_half` |
| with the second law left open (retained `openModel`), the endpoint readout `((0,0),(1,1))` leaves the joint-duration question MIXED: `lin, lin` yes, `lin, cube` no | `open_joint_mixed` |

Controls: `sep_lin_lin_determined` — on the SEPARATE paired family with the second law fixed to `lin` (no connector
imposed), the same endpoint record already determines the joint question, because the rigid track laws force the
line; `shift_not_half` — a lawful joint history OFF the record fiber fails `JointHalf`, so the positive finding is
not vacuous.  Both adopted from the separated review (`REVIEW_DYN18_A`, probe `P_coupled`).

**What the adverse result excludes, at its exact scope.**  On the open two-law family `openModel` of SEPARATE local
profile pairs (second law `lin` or `cube`) and the endpoint readout `openReadout = ((0,0),(1,1))`, no answer to
"both readings at least `1/2` for at least `1/2` of `[0, 1]`" follows: the endpoint record does not identify the law
pair, and through it whether the connector holds.  With a fixed second law the record decides the question
(`sep_lin_lin_determined`; `joint_half_determined` under the connector).  Within this rigid track class, matching
endpoints with an interior difference force different laws, and the `lin, cube` joint law fails on every interval
(`lin_cube_no_pos_seg`); so the case does not separate "the connector fails inside these profiles" from "the two
laws are jointly incompatible everywhere".  `orig_no_joint` states the pointwise failure at each interior instant.
It excludes nothing about other records, laws or connectors.  The Dynamics17 uncoupled separate-total obstruction
(`separate_same_joint_differs`, family `PM`) is a different family and stays at its scope.  No scheduler, feedback
solver or balance law is involved.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics18.Coupled

open ASIMath ASIMath.Inquiry ASIMath.Duration ASIMath.TimedInput
open ASIInterp.Dynamics13.Interval

noncomputable section

/-! ## Components, projections, the question -/

/-- Component typed steps: none (the tracks are event-free). -/
def CEv : Empty → ℝ → ℝ → Prop := fun _ _ _ => False

theorem noStep₁ : ∀ (o : Empty) (x y : ℝ × ℝ), noEv o x y → CEv o x.1 y.1 := fun o => o.elim
theorem noStep₂ : ∀ (o : Empty) (x y : ℝ × ℝ), noEv o x y → CEv o x.2 y.2 := fun o => o.elim
theorem noStepΦ (g₁ g₂ : ℝ → ℝ) :
    ∀ (o : Empty) (x z : ℝ × ℝ), noEv o x z → (joint g₁ g₂).Φ x ∧ (joint g₁ g₂).Φ z := fun o => o.elim

/-- **Track 1 of a joint history** (generic `pairFst`). -/
def proj₁ (g₁ g₂ : ℝ → ℝ) : HistMap (joint g₁ g₂) noEv (track g₁) CEv := pairFst noStep₁

/-- **Track 2 of a joint history** (generic `pairSnd`). -/
def proj₂ (g₁ g₂ : ℝ → ℝ) : HistMap (joint g₁ g₂) noEv (track g₂) CEv := pairSnd noStep₂

/-- The reading is at least `1/2`. -/
def half (x : ℝ) : Prop := 1 / 2 ≤ x

/-- **The joint question on a joint history**: the two projections' common-clock time with both readings at least
`1/2` is exactly `1/2` of `[0, 1]`. -/
def JointHalf {g₁ g₂ : ℝ → ℝ} (h : JointHist g₁ g₂) : Prop :=
  Dur (jointTimes ((proj₁ g₁ g₂).hist h.hist) half ((proj₂ g₁ g₂).hist h.hist) half) 0 1 (1 / 2)

/-- The same question as an inner bound. -/
def JointAtLeast {g₁ g₂ : ℝ → ℝ} (h : JointHist g₁ g₂) : Prop :=
  AtLeast (jointTimes ((proj₁ g₁ g₂).hist h.hist) half ((proj₂ g₁ g₂).hist h.hist) half) 0 1 (1 / 2)

/-! ## Positive: the shared witness -/

/-- **The joint witness** from two component profiles and the connector at every instant. -/
def witness {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (hc : EqThroughout c) :
    Hist (joint g₁ g₂) noEv 0 1 (c.1.path 0, c.2.path 0) (c.1.path 1, c.2.path 1) :=
  pairHist (D₁ := track g₁) (D₂ := track g₂) (π₁ := id) (π₂ := id) (C := conn) noEv zero_le_one c.1.adm c.2.adm
    fun t h1 h2 => hc t h1 h2

/-- It is the retained route: the merged joint profile as a one-segment history. -/
theorem witness_eq_merge {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (hc : EqThroughout c) :
    ((merge c hc).toHist (Ev := noEv) zero_le_one).hist = witness c hc := rfl

/-- **Its first projection is the separate track-1 history.** -/
theorem witness_proj₁ {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (hc : EqThroughout c) :
    (proj₁ g₁ g₂).hist (witness c hc) = oneSeg (track g₁) CEv c.1.path zero_le_one c.1.adm := rfl

/-- **Its second projection is the separate track-2 history.** -/
theorem witness_proj₂ {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (hc : EqThroughout c) :
    (proj₂ g₁ g₂).hist (witness c hc) = oneSeg (track g₂) CEv c.2.path zero_le_one c.2.adm := rfl

/-- `[1/2, 1]` occupies `1/2` of `[0, 1]`. -/
theorem upper_half : Dur (Set.Icc (1 / 2 : ℝ) 1) 0 1 (1 / 2) :=
  (Dur.Icc (by norm_num) (by norm_num) le_rfl).of_eq (by norm_num)

/-- **From the component profiles to the answer.**  Two local `lin` profiles reading `0` at time `0` satisfy the
connector (retained `changed_line`); their joint witness is a lawful joint history meeting the endpoint record;
and through the generic `pairHist_joint_dur` its projections are both at least `1/2` for exactly `1/2`. -/
theorem witness_from_components (c : Paired lin lin) (hrec : startRecord lin lin c) :
    ∃ hc : EqThroughout c,
      (jointHistModel lin lin).Adm ⟨_, _, witness c hc⟩ ∧ hRecord lin lin ⟨_, _, witness c hc⟩ ∧
        JointHalf (⟨_, _, witness c hc⟩ : JointHist lin lin) := by
  have hline := changed_line hrec
  refine ⟨eq_of_line hline, trivial, ⟨?_, ?_⟩, ?_⟩
  · show (c.1.path 0, c.2.path 0) = (0, 0)
    rw [(hline 0 le_rfl zero_le_one).1, (hline 0 le_rfl zero_le_one).2]
  · show (c.1.path 1, c.2.path 1) = (1, 1)
    rw [(hline 1 zero_le_one le_rfl).1, (hline 1 zero_le_one le_rfl).2]
  · refine (pairHist_joint_dur (D₁ := track lin) (D₂ := track lin) (π₁ := id) (π₂ := id) (C := conn)
      (Ev := noEv) noStep₁ noStep₂ zero_le_one c.1.adm c.2.adm (fun t h1 h2 => eq_of_line hline t h1 h2)
      half half).2 ?_
    refine upper_half.congr fun t h1 h2 => ?_
    have e₁ := (hline t h1.le h2.le).1
    have e₂ := (hline t h1.le h2.le).2
    constructor
    · intro ht
      refine ⟨h1.le, h2.le, ?_, ?_⟩
      · show 1 / 2 ≤ c.1.path t
        rw [e₁]; exact ht.1
      · show 1 / 2 ≤ c.2.path t
        rw [e₂]; exact ht.1
    · rintro ⟨-, -, hp, -⟩
      have hp' : 1 / 2 ≤ c.1.path t := hp
      rw [e₁] at hp'
      exact ⟨hp', h2.le⟩

/-- **On a lawful joint history that stays on the line, the joint duration is `1/2`** (shared-witness route). -/
theorem jointHalf_of_line (h : JointHist lin lin) (hl : OnLineH h) : JointHalf h := by
  unfold JointHalf
  rw [timeIn_proj_overlap_iff_joint]
  refine upper_half.congr fun t h1 h2 => ?_
  constructor
  · intro ht
    obtain ⟨v, hv⟩ := h.hist.visits_exists h1.le h2.le
    refine ⟨v, hv, ?_⟩
    rw [hl t v hv]
    exact ⟨ht.1, ht.1⟩
  · rintro ⟨v, hv, hP, -⟩
    rw [hl t v hv] at hP
    exact ⟨hP, h2.le⟩

/-- **Determined on the record fiber.**  Every lawful joint history meeting the endpoint record has joint duration
`1/2`; the fiber is nonempty (`diagHist`). -/
theorem joint_half_determined : DeterminedTrue (jointHistModel lin lin) (hRecord lin lin) JointHalf :=
  DeterminedTrue.intro diagHist trivial diagHist_record fun h hc ho =>
    jointHalf_of_line h (changed_jointHist.2 h ⟨hc, ho⟩)

/-- The inner-bound form: "at least `1/2`" is determined true on the same fiber. -/
theorem joint_atLeast_determined : DeterminedTrue (jointHistModel lin lin) (hRecord lin lin) JointAtLeast :=
  DeterminedTrue.intro diagHist trivial diagHist_record fun h hc ho =>
    (jointHalf_of_line h (changed_jointHist.2 h ⟨hc, ho⟩)).atLeast_iff.2 le_rfl

/-! ## Adverse: the connector fails inside -/

/-- **Lawful separate profiles with the same endpoint record, unequal at every interior instant.** -/
theorem orig_profiles :
    endRecord lin cube origWitness ∧ ∀ t : ℝ, 0 < t → t < 1 → origWitness.1.path t ≠ origWitness.2.path t :=
  ⟨origWitness_record, fun t h0 h1 => any_interior_instant origWitness t h0 h1 cube_zero.symm⟩

/-- **No joint history through them.**  A joint history of `lin, cube` whose projections visit, at an interior
instant `t` of its span, exactly what the two separate profiles visit there, does not exist. -/
theorem orig_no_joint {a c : ℝ} {x y : ℝ × ℝ} (H : Hist (joint lin cube) noEv a c x y) {t : ℝ} (h1 : a ≤ t)
    (h2 : t ≤ c) (ht0 : 0 < t) (ht1 : t < 1)
    (hv₁ : ∀ w, ((proj₁ lin cube).hist H).Visits t w ↔
      (oneSeg (track lin) CEv origWitness.1.path zero_le_one origWitness.1.adm).Visits t w)
    (hv₂ : ∀ w, ((proj₂ lin cube).hist H).Visits t w ↔
      (oneSeg (track cube) CEv origWitness.2.path zero_le_one origWitness.2.adm).Visits t w) : False :=
  no_joint_of_conn_fail (π₁ := id) (π₂ := id) (C := conn) (noStepΦ lin cube) noStep₁ noStep₂ H h1 h2
    (u₁ := origWitness.1.path t) (u₂ := origWitness.2.path t) ((orig_profiles).2 t ht0 ht1)
    (fun w hw => ((oneSeg_visits _ _ _ t w).1 ((hv₁ w).1 hw)).2.2)
    (fun w hw => ((oneSeg_visits _ _ _ t w).1 ((hv₂ w).1 hw)).2.2)

/-- **No lawful joint history of `lin, cube` on `[0, 1]` at all** (retained, model scope). -/
theorem orig_vacant : (jointHistModel lin cube).Vacant := orig_jointHist_empty

/-- Below `3/4` the cube is below `1/2`. -/
theorem cube_half_late {t : ℝ} (h0 : 0 < t) (h : 1 / 2 ≤ t ^ 3) : 3 / 4 ≤ t := by
  rcases lt_or_ge t (3 / 4) with hlt | hge
  swap
  · exact hge
  exfalso
  have h2 : t * t < 9 / 16 := by nlinarith
  have h3 : t ^ 3 < 27 / 64 := by nlinarith [mul_pos h0 h0]
  linarith

/-- **Separate profiles `t` and `t³`: the common-clock joint time is not at least `1/2`.**  Every certified part
of it lies in `[3/4, 1]` on the open window, so occupies at most `1/4`. -/
theorem sep_not_half (p₁ : ℝ → ℝ) (h₁ : (track lin).L.Adm 0 1 p₁) (h₂ : (track cube).L.Adm 0 1 cube) :
    ¬ AtLeast (jointTimes (oneSeg (track lin) CEv p₁ zero_le_one h₁) half
      (oneSeg (track cube) CEv cube zero_le_one h₂) half) 0 1 (1 / 2) := by
  rintro ⟨S, d, hsub, hd, hτ⟩
  have hI : Dur (Set.Icc (3 / 4 : ℝ) 1) 0 1 (1 - 3 / 4) := Dur.Icc (by norm_num) (by norm_num) le_rfl
  have hle : d ≤ 1 - 3 / 4 := hI.mono hd fun t h1 h2 ht => by
    have hq := (hsub t h1 h2 ht).2
    rw [oneSeg_timesAny] at hq
    obtain ⟨-, -, hc⟩ := hq
    exact ⟨cube_half_late h1 hc, h2.le⟩
  linarith

/-- The same for the retained adverse pair `origWitness`. -/
theorem orig_joint_not_half :
    ¬ AtLeast (jointTimes (oneSeg (track lin) CEv origWitness.1.path zero_le_one origWitness.1.adm) half
      (oneSeg (track cube) CEv origWitness.2.path zero_le_one origWitness.2.adm) half) 0 1 (1 / 2) :=
  sep_not_half _ _ _

/-- Separate `lin, lin` profiles: the common-clock joint time is `1/2`. -/
theorem lin_lin_half (h₁ h₂ : (track lin).L.Adm 0 1 lin) :
    Dur (jointTimes (oneSeg (track lin) CEv lin zero_le_one h₁) half
      (oneSeg (track lin) CEv lin zero_le_one h₂) half) 0 1 (1 / 2) := by
  unfold jointTimes
  rw [oneSeg_timesAny]
  refine upper_half.congr fun t h1 h2 => ?_
  constructor
  · intro ht
    exact ⟨⟨h1.le, h2.le, ht.1⟩, ⟨h1.le, h2.le, ht.1⟩⟩
  · rintro ⟨⟨-, -, hp⟩, -⟩
    exact ⟨hp, h2.le⟩

/-- **The joint question on an open separate case.** -/
def OpenJoint (c : OpenCase) : Prop :=
  AtLeast (jointTimes (oneSeg (track lin) CEv c.2.1.path zero_le_one c.2.1.adm) half
    (oneSeg (track (secondLaw c.1)) CEv c.2.2.path zero_le_one c.2.2.adm) half) 0 1 (1 / 2)

/-- **The checked failure at record scope.**  With the second law left open, the endpoint readout leaves the joint
question mixed: `lin, lin` (connected) answers yes; `lin, cube` (connector failing inside) answers no. -/
theorem open_joint_mixed : Mixed openModel (Obs.reading openReadout ((0, 0), (1, 1))) OpenJoint :=
  Mixed.intro openYes openNo trivial rfl ((lin_lin_half _ _).atLeast_iff.2 le_rfl) trivial openNo_readout
    (sep_not_half _ _ _)

/-! ## Controls and the scope of the adverse case (adopted from the separated review `REVIEW_DYN18_A`, `P_coupled`) -/

/-- The shifted pair `(t + 1, t + 1)` satisfies the connector. -/
theorem shifted_eq : EqThroughout ((shifted, shifted) : Paired lin lin) := fun _ _ _ => rfl

def shiftHist : JointHist lin lin := SegCase.toHist zero_le_one (merge (shifted, shifted) shifted_eq)

theorem shift_off_record : ¬ hRecord lin lin shiftHist := by
  rintro ⟨h0, -⟩
  have : ((0 : ℝ) + 1, (0 : ℝ) + 1) = ((0 : ℝ), (0 : ℝ)) := h0
  simp at this

/-- **`JointHalf` is not vacuous**: the shifted lawful joint history `(t + 1, t + 1)`, off the record fiber, fails
it. -/
theorem shift_not_half : ¬ JointHalf shiftHist := by
  intro h
  unfold JointHalf at h
  rw [timeIn_proj_overlap_iff_joint] at h
  have hfull : Dur (Set.Icc (0 : ℝ) 1) 0 1 1 := (Dur.Icc le_rfl zero_le_one le_rfl).of_eq (by norm_num)
  have h' : Dur (Set.Icc (0 : ℝ) 1) 0 1 (1 / 2) := by
    refine h.congr fun t h1 h2 => ?_
    constructor
    · rintro ⟨v, hv, -⟩; exact ⟨h1.le, h2.le⟩
    · intro _
      obtain ⟨v, hv⟩ := shiftHist.hist.visits_exists h1.le h2.le
      refine ⟨v, hv, ?_⟩
      have hv' := hv
      change ((t ≥ 0 ∧ t ≤ 1 ∧ v = ((t + 1 : ℝ), (t + 1 : ℝ))) ∨ (t = 1 ∧ v = ((1 : ℝ) + 1, (1 : ℝ) + 1))) at hv'
      rcases hv' with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨show (1 : ℝ) / 2 ≤ t + 1 by linarith, show (1 : ℝ) / 2 ≤ t + 1 by linarith⟩
      · exact ⟨show (1 : ℝ) / 2 ≤ 1 + 1 by norm_num, show (1 : ℝ) / 2 ≤ 1 + 1 by norm_num⟩
  have := hfull.unique h'
  norm_num at this

/-- **The `lin, cube` joint law admits no segment of positive length**, on any interval. -/
theorem lin_cube_no_pos_seg {a b : ℝ} (hab : a < b) {q : ℝ → ℝ × ℝ} :
    ¬ (joint lin cube).L.Adm a b q := by
  rintro ⟨h₁, h₂, hc⟩
  have i₁ := track_inc h₁; have i₂ := track_inc h₂
  have key : ∀ t, a ≤ t → t ≤ b → t - a = t ^ 3 - a ^ 3 := by
    intro t ha hb
    have e1 := i₁ a t le_rfl ha hb
    have e2 := i₂ a t le_rfl ha hb
    have ca : (q a).1 = (q a).2 := hc a le_rfl hab.le
    have ct : (q t).1 = (q t).2 := hc t ha hb
    simp only [lin, cube] at e1 e2
    linarith
  set m := (a + b) / 2
  set m' := (a + 3 * b) / 4
  have k1 := key b hab.le le_rfl
  have k2 := key m (by simp only [m]; linarith) (by simp only [m]; linarith)
  have k3 := key m' (by simp only [m']; linarith) (by simp only [m']; linarith)
  have f1 : b ^ 2 + b * a + a ^ 2 = 1 := by
    have : (b - a) * (b ^ 2 + b * a + a ^ 2 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h <;> [linarith; linarith]
  have f2 : m ^ 2 + m * a + a ^ 2 = 1 := by
    have : (m - a) * (m ^ 2 + m * a + a ^ 2 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · simp only [m] at h; linarith
    · linarith
  have f3 : m' ^ 2 + m' * a + a ^ 2 = 1 := by
    have : (m' - a) * (m' ^ 2 + m' * a + a ^ 2 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · simp only [m'] at h; linarith
    · linarith
  simp only [m, m'] at f2 f3
  nlinarith [sq_nonneg (b - a), mul_pos (sub_pos.2 hab) (sub_pos.2 hab)]

/-- **Every `lin, cube` joint history is a single instant**; `orig_no_joint` therefore applies pointwise. -/
theorem lin_cube_hist_point {a c : ℝ} {x y : ℝ × ℝ} (H : Hist (joint lin cube) noEv a c x y) : a = c := by
  induction H with
  | done => rfl
  | seg p hab hp _ _ ih =>
    rcases hab.lt_or_eq with hlt | heq
    · exact absurd hp (lin_cube_no_pos_seg hlt)
    · rw [heq]; exact ih
  | evt o _ _ _ => exact o.elim

/-- The joint question on a separate `lin, lin` pair. -/
def SepJoint (c : Paired lin lin) : Prop :=
  AtLeast (jointTimes (oneSeg (track lin) CEv c.1.path zero_le_one c.1.adm) half
    (oneSeg (track lin) CEv c.2.path zero_le_one c.2.adm) half) 0 1 (1 / 2)

/-- **Control**: separate `lin, lin` pairs, no connector imposed, same endpoint record: the joint question is
determined.  The mixedness of `open_joint_mixed` comes from the open second law. -/
theorem sep_lin_lin_determined : DeterminedTrue (pairedModel lin lin) (endRecord lin lin) SepJoint := by
  refine DeterminedTrue.intro changedWitness ⟨trivial, trivial⟩ changedWitness_record fun c _ ho => ?_
  have hl := changed_line ho.1
  refine Dur.atLeast_iff ?_ |>.2 le_rfl
  unfold jointTimes; rw [oneSeg_timesAny, oneSeg_timesAny]
  refine upper_half.congr fun t h1 h2 => ?_
  have e₁ := (hl t h1.le h2.le).1; have e₂ := (hl t h1.le h2.le).2
  constructor
  · intro ht
    exact ⟨⟨h1.le, h2.le, show 1 / 2 ≤ c.1.path t by rw [e₁]; exact ht.1⟩,
           ⟨h1.le, h2.le, show 1 / 2 ≤ c.2.path t by rw [e₂]; exact ht.1⟩⟩
  · rintro ⟨⟨-, -, hp⟩, -⟩
    have hp' : 1 / 2 ≤ c.1.path t := hp
    rw [e₁] at hp'; exact ⟨hp', h2.le⟩

/-- **Summary of the test.**  Joint family under the connector: determined `1/2` on the endpoint record.  Open
separate family (second law open), same readout: the joint-duration question and the connector itself are both
mixed. -/
theorem coupled_test :
    DeterminedTrue (jointHistModel lin lin) (hRecord lin lin) JointHalf ∧
    Mixed openModel (Obs.reading openReadout ((0, 0), (1, 1))) OpenJoint ∧
    Mixed openModel (Obs.reading openReadout ((0, 0), (1, 1))) OpenEq :=
  ⟨joint_half_determined, open_joint_mixed, open_mixed⟩

end

end ASIInterp.Dynamics18.Coupled
