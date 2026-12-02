import ASIDyn.Dynamics04.Interp.ThermalEvent

/-!
# ASIDyn.Dynamics04.Interp.HiddenGuard — compatible blocks and matching readings do not supply the event

STATUS: Private candidate of the isolated ASI extension (Dynamics04; not accepted, not promoted; Cascade
unchanged).  Adverse test of `ASIMath.Dynamics.EventAssembly`, in the declared thermal model of Dynamics01.
Namespace `ASIInterp.Dynamics.EventAssembly.Thermal`.

## The instance

`thermalC` is Dynamics01's one-way thermal pair read at the COARSE key `ckey` of
`ASIDyn.Dynamics01.Interp.ThermalWitness`: hot conductance, total cold conductance, reference, temperature.
It DROPS the installed allowed range of the reference.  Segment law, formation, operation, passive account
and connector are the same (`coarse_adm_iff`, `coarse_Φ_iff`, `coarse_sev_iff`); only the retained
description differs.  The passive domain guard — the new reference must lie in the installed range — is
therefore hidden from the key.

Hot-side reference `10 + 2t` on `[0, 1]`: the initiator's temperature runs `5 → 6`.  Two joint histories:

* `pC₁`: passive bearer `βA`, range `[0, 100]`.  It ends at `(solve βi 12, solve βA 6)`, where Dynamics01's
  event `ev_lit` of `addCold 1` holds; after it the inherited `pA₂` on `[1, 2]`.
* `pX₁`: passive bearer `βX`, range `[5, 100]`.  The passive reference stays in `[5, 6]`, so the block is
  admissible.  It ends at Dynamics01's `xX = (solve βi 12, solve βX 6)`.

The component words are cut as in the positive test (initiator `1/3, 1`, passive `1/2, 1`; then
`3/2, 2` and `5/4, 2`) and carry coarse profiles.

## What holds at the range-limited start (`hidden_guard`)

* the start `pX₁ 0` is formed and has the coarse joint key of the witnessed start;
* `Parts` holds at `pX₁ 0`, `pX₁ 1`, `pA₂ 1`, `pA₂ 2`: all four component words are realized, the SAME
  words as in the witnessed history, both blocks satisfy the connector premise, the start is connected;
* the retained reading at the actual pre-event present `pX₁ 1` equals the witnessed one, and the post-event
  present is the witnessed one;
* even the initiator's local operation holds between its actual presents;
* the labelled word is witnessed piecewise at the key from the start's key (`OpKRun`).

## What fails

* there is NO typed shared event of `addCold 1` from the actual pre-event present `pX₁ 1`;
* `blocked_everywhere`: the same in EVERY realization of the first derived block from `pX₁ 0`; hence
  `no_join_from_X`, `no_word_from_X`: no joined history and no labelled realization from that start;
* `coarse_not_fit`: the operation does not replay at the coarse key (`OpFitAt` fails).
* `coarse_passive_not_segFit`: the passive SEGMENT fitting premise of `replay` fails at the coarse key
  too.  So this instance does not isolate `OpFitAt`: it shows that the conclusion of `replay` fails when
  its fitting premises are all dropped, and — by `blockX` with `blocked_everywhere` — that in THIS history
  the first block is nevertheless carried and the failure is at the event.  An instance with both segment
  premises and no operation fitting is not supplied.

The missing datum is exactly the kept passive bearer at a reference inside ITS OWN range: the post-event
passive present of the witnessed history sits on `βA`, not on the `βX` of the actual junction
(`event_iff_bearerX`, `bearerX_not_kept`).  That a mismatched post-event present gives no event is not by
itself discriminating — `Parts` never relates `Y` to `Z`.  The discriminating content is that NO
post-event present works (`no_event_at_junction`, `blocked_everywhere`), although the readings match.

Exact scope.  One model, one operation, one pair of histories, the coarse key `ckey`.  At Dynamics01's
full key the range is retained, the two starts have different keys (`full_key_separates`) and the
operation replays (`thermal_opFitAt`).  Nothing is claimed about other keys or other models.  Segment
fitting of the initiator at the coarse key is not examined.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.EventAssembly.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## The pair at the coarse key -/

/-- The coarse retained value: hot conductance, total cold conductance, reference, temperature. -/
abbrev CK : Type := ℝ × ℝ × ℝ × ℝ

/-- **The thermal one-way pair read at the coarse key.**  Same dynamics, operation, passive account and
connector (passive reference = initiator temperature); the retained description drops the installed
range. -/
def thermalC : OneWay Junction Junction CK CK JOp Bearer ℝ where
  D₁ := initDyn
  D₂ := passDyn
  π₁ := ckey
  π₂ := ckey
  Op := OpRel
  op_ev := fun o _ _ h => ⟨o, h⟩
  F := jReform
  out := fun k => k.2.2.2
  rin := fun k => k.2.2.1
  rin_ref := fun _ => rfl

/-- The segment law is that of the full-key pair. -/
theorem coarse_adm_iff (a b : ℝ) (p : ℝ → Junction × Junction) :
    thermalC.conn.dyn.L.Adm a b p ↔ thermal.conn.dyn.L.Adm a b p := Iff.rfl

/-- Joint formation is that of the full-key pair. -/
theorem coarse_Φ_iff (x : Junction × Junction) : thermalC.conn.Φ x ↔ thermal.conn.Φ x := Iff.rfl

/-- The typed shared events are those of the full-key pair. -/
theorem coarse_sev_iff (o : JOp) (x y : Junction × Junction) :
    thermalC.conn.SEv o x y ↔ thermal.conn.SEv o x y := Iff.rfl

/-- Both bearers are constant on a segment of the coarse pair. -/
theorem coarse_seg_bearers {a b : ℝ} {p : ℝ → Junction × Junction}
    (hp : thermalC.conn.dyn.L.Adm a b p) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) :
    (p t).1.b = (p a).1.b ∧ (p t).2.b = (p a).2.b :=
  thermal_seg_bearers ((coarse_adm_iff a b p).1 hp) t h1 h2

/-! ## The two histories before the event -/

/-- Hot-side reference before the event: `10 + 2t` on `[0, 1]`. -/
def hX : ℝ → ℝ := fun t => 10 + 2 * t

/-- The witnessed joint segment: passive bearer `βA`, range `[0, 100]`. -/
def pC₁ : ℝ → Junction × Junction := pairSeg βi βA hX

/-- The range-limited joint segment: passive bearer `βX`, range `[5, 100]`. -/
def pX₁ : ℝ → Junction × Junction := pairSeg βi βX hX

theorem hX_range (t : ℝ) (h1 : 0 ≤ t) (h2 : t ≤ 1) : (0 : ℝ) ≤ hX t ∧ hX t ≤ 100 := by
  have e : hX t = 10 + 2 * t := rfl
  rw [e]
  constructor <;> linarith

theorem hX_T (t : ℝ) : (solve βi (hX t)).T = (10 + 2 * t) / 2 := by
  rw [Ti]
  rfl

theorem pC₁_adm : thermal.conn.dyn.L.Adm 0 1 pC₁ :=
  pairSeg_adm βi_inst βA_inst hX (fun t h1 h2 => hX_range t h1 h2)
    (fun t h1 h2 => by
      show (0 : ℝ) ≤ (solve βi (hX t)).T ∧ (solve βi (hX t)).T ≤ 100
      rw [hX_T]
      constructor <;> linarith)

/-- The range-limited block is admissible: the passive reference stays in `[5, 6] ⊆ [5, 100]`. -/
theorem pX₁_adm : thermal.conn.dyn.L.Adm 0 1 pX₁ :=
  pairSeg_adm βi_inst βX_inst hX (fun t h1 h2 => hX_range t h1 h2)
    (fun t h1 h2 => by
      show (5 : ℝ) ≤ (solve βi (hX t)).T ∧ (solve βi (hX t)).T ≤ 100
      rw [hX_T]
      constructor <;> linarith)

theorem hX_one : hX 1 = 12 := by norm_num [hX]

/-- The witnessed block ends at the present where Dynamics01's event holds. -/
theorem pC₁_one : pC₁ 1 = (solve βi 12, solve βA 6) := by
  have e2 : (12 : ℝ) / 2 = 6 := by norm_num
  show (solve βi (hX 1), solve βA (solve βi (hX 1)).T) = (solve βi 12, solve βA 6)
  rw [hX_one, Ti, e2]

/-- The range-limited block ends at Dynamics01's blocked present `xX`. -/
theorem pX₁_one : pX₁ 1 = xX := by
  have e2 : (12 : ℝ) / 2 = 6 := by norm_num
  show (solve βi (hX 1), solve βX (solve βi (hX 1)).T) = (solve βi 12, solve βX 6)
  rw [hX_one, Ti, e2]

/-- At the coarse key the two passive bearers give the same reading at every reference. -/
theorem ckey_solve_X (r : ℝ) : ckey (solve βX r) = ckey (solve βA r) := by
  show (βX.gh, βX.G, r, βX.gh * r / (βX.gh + βX.G)) = (βA.gh, βA.G, r, βA.gh * r / (βA.gh + βA.G))
  rw [βX_G, βA_G]
  rfl

/-- **The two histories have the same coarse joint reading at every time.** -/
theorem keyX (t : ℝ) : thermalC.conn.key (pX₁ t) = thermalC.conn.key (pC₁ t) :=
  Prod.ext rfl (ckey_solve_X (solve βi (hX t)).T)

/-- At the full key they are told apart: the installed range is retained. -/
theorem full_key_separates : thermal.conn.key (pX₁ 0) ≠ thermal.conn.key (pC₁ 0) := by
  intro h
  have h' : (5 : ℝ) = 0 := congrArg (fun k : JKey × JKey => k.2.lo) h
  norm_num at h'

/-! ## The four coarse component words -/

/-- Initiator before the event, cuts `1/3`, `1`. -/
def wIc : SegWord CK := constWord (fun t => ckey (pC₁ t).1) [1 / 3, 1]

/-- Passive before the event, cuts `1/2`, `1`. -/
def wPc : SegWord CK := constWord (fun t => ckey (pC₁ t).2) [1 / 2, 1]

/-- Initiator after the event, cuts `3/2`, `2`. -/
def vIc : SegWord CK := constWord (fun t => ckey (pA₂ t).1) [3 / 2, 2]

/-- Passive after the event, cuts `5/4`, `2`. -/
def vPc : SegWord CK := constWord (fun t => ckey (pA₂ t).2) [5 / 4, 2]

/-- The coarse joint profile before the event. -/
def qC₁ : ℝ → CK × CK := fun t => thermalC.conn.key (pC₁ t)

/-- The coarse joint profile after the event. -/
def qC₂ : ℝ → CK × CK := fun t => thermalC.conn.key (pA₂ t)

theorem frameC : Frame 0 1 wIc wPc vIc vPc :=
  ⟨ascI₁, ascP₁, rfl, rfl, ascI₂, ascP₂, rfl⟩

theorem commonC_pre : cPair (common wIc wPc) = constWord qC₁ [1 / 3, 1 / 2, 1] :=
  common_lt_cuts _ _ (by norm_num) (by norm_num)

theorem commonC_post : cPair (common vIc vPc) = constWord qC₂ [5 / 4, 3 / 2, 2] :=
  common_gt_cuts _ _ (by norm_num) (by norm_num)

/-! ## The witnessed history at the coarse key -/

theorem realIc₁ : Realizes initDyn ckey (pieces 0 wIc) (pC₁ 0).1 (pC₁ 1).1 :=
  (segment_partition_run (D := initDyn) (π := ckey) (p := fun t => (pC₁ t).1) pC₁_adm.1 ascI₁ rfl).1

theorem realPc₁ : Realizes passDyn ckey (pieces 0 wPc) (pC₁ 0).2 (pC₁ 1).2 :=
  (segment_partition_run (D := passDyn) (π := ckey) (p := fun t => (pC₁ t).2) pC₁_adm.2.1 ascP₁ rfl).1

theorem realIc₂ : Realizes initDyn ckey (pieces 1 vIc) (pA₂ 1).1 (pA₂ 2).1 :=
  (segment_partition_run (D := initDyn) (π := ckey) (p := fun t => (pA₂ t).1) pA₂_adm.1 ascI₂ rfl).1

theorem realPc₂ : Realizes passDyn ckey (pieces 1 vPc) (pA₂ 1).2 (pA₂ 2).2 :=
  (segment_partition_run (D := passDyn) (π := ckey) (p := fun t => (pA₂ t).2) pA₂_adm.2.1 ascP₂ rfl).1

/-- The connector premise before the event (a property of the two coarse words). -/
theorem compatC_pre : PCompat thermalC.conn.C 0 wIc wPc :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passDyn) (π₁ := ckey) (π₂ := ckey)
    (segment_carries (D := initDyn) (π := ckey) (p := fun t => (pC₁ t).1) pC₁_adm.1 (le_refl 0)
      ascI₁ rfl)
    (segment_carries (D := passDyn) (π := ckey) (p := fun t => (pC₁ t).2) pC₁_adm.2.1 (le_refl 0)
      ascP₁ rfl)
    (fun t h1 h2 => pC₁_adm.2.2 t h1 h2)

/-- The connector premise after the event. -/
theorem compatC_post : PCompat thermalC.conn.C 1 vIc vPc :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passDyn) (π₁ := ckey) (π₂ := ckey)
    (segment_carries (D := initDyn) (π := ckey) (p := fun t => (pA₂ t).1) pA₂_adm.1 (le_refl 1)
      ascI₂ rfl)
    (segment_carries (D := passDyn) (π := ckey) (p := fun t => (pA₂ t).2) pA₂_adm.2.1 (le_refl 1)
      ascP₂ rfl)
    (fun t h1 h2 => pA₂_adm.2.2 t h1 h2)

theorem partsC : Parts thermalC.conn 0 1 wIc wPc vIc vPc (pC₁ 0) (pC₁ 1) (pA₂ 1) (pA₂ 2) :=
  ⟨realIc₁, realPc₁, realIc₂, realPc₂, compatC_pre, compatC_post,
    pC₁_adm.2.2 0 (le_refl 0) zero_le_one⟩

/-- The witnessed typed event at the end of the witnessed block. -/
theorem evC : thermalC.conn.SEv op (pC₁ 1) (pA₂ 1) := by
  rw [pC₁_one, pA₂_one]
  exact (coarse_sev_iff _ _ _).2 ev_lit

/-- **The witnessed history exists** at the coarse key, on the derived cells. -/
theorem joinC :
    EvJoin thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key 0 (cPair (common wIc wPc)) 1 op
      (cPair (common vIc vPc)) (pC₁ 0) (pC₁ 1) (pA₂ 1) (pA₂ 2) :=
  assemble frameC partsC evC

/-! ## The range-limited start: everything but the event -/

/-- The passive coarse profile of the range-limited block is the SAME function. -/
theorem coarse_profile_X : (fun t => ckey (pX₁ t).2) = (fun t => ckey (pC₁ t).2) :=
  funext fun _ => ckey_solve_X _

/-- The initiator of the range-limited block realizes the same word (it is the same behaviour). -/
theorem realIx₁ : Realizes initDyn ckey (pieces 0 wIc) (pX₁ 0).1 (pX₁ 1).1 := realIc₁

/-- The range-limited passive junction realizes the SAME coarse word. -/
theorem realPx₁ : Realizes passDyn ckey (pieces 0 wPc) (pX₁ 0).2 (pX₁ 1).2 := by
  have h := (segment_partition_run (D := passDyn) (π := ckey) (p := fun t => (pX₁ t).2) pX₁_adm.2.1
    ascP₁ rfl).1
  have e : constWord (fun t => ckey (pX₁ t).2) [1 / 2, 1] = wPc := by
    show constWord (fun t => ckey (pX₁ t).2) [1 / 2, 1] = constWord (fun t => ckey (pC₁ t).2) [1 / 2, 1]
    rw [coarse_profile_X]
  rw [← e]
  exact h

/-- **All component data hold at the range-limited presents**: the four words, both connector premises,
the connected start.  The post-event presents are the witnessed ones. -/
theorem partsX : Parts thermalC.conn 0 1 wIc wPc vIc vPc (pX₁ 0) (pX₁ 1) (pA₂ 1) (pA₂ 2) :=
  ⟨realIx₁, realPx₁, realIc₂, realPc₂, compatC_pre, compatC_post,
    pX₁_adm.2.2 0 (le_refl 0) zero_le_one⟩

/-- The range-limited block is carried on the derived cells: the interval before the event exists. -/
theorem blockX :
    Realizes thermalC.conn.dyn thermalC.conn.key (pieces 0 (cPair (common wIc wPc))) (pX₁ 0) (pX₁ 1) :=
  block_assemble thermalC.conn frameC.asc_pre₁ frameC.asc_pre₂ frameC.end_pre partsX.pre₁ partsX.pre₂
    partsX.compat_pre partsX.start

/-- Even the initiator's local operation holds between its actual presents. -/
theorem hopX : thermalC.Op op (pX₁ 1).1 (pA₂ 1).1 := by
  rw [pX₁_one, pA₂_one]
  exact hop_lit

/-- The passive bearer is NOT kept between the range-limited pre-event present and the witnessed
post-event present: this is the datum the readings do not supply. -/
theorem bearerX_not_kept : thermalC.F.bearer (pA₂ 1).2 ≠ thermalC.F.bearer (pX₁ 1).2 := by
  intro h
  have h' : βA = βX := h
  have h'' : (0 : ℝ) = 5 := congrArg Bearer.lo h'
  norm_num at h''

/-- The connector holds at the witnessed post-event start. -/
theorem hzX : thermalC.rin (thermalC.π₂ (pA₂ 1).2) = thermalC.out (thermalC.π₁ (pA₂ 1).1) :=
  pA₂_adm.2.2 1 (le_refl 1) one_le_two

/-- **Relative to the component law, the only missing premise at these presents is the kept bearer.**
Between the range-limited pre-event present and the witnessed post-event present the typed event holds
exactly when the passive bearer is kept (`sev_of_op`); it is not (`bearerX_not_kept`).  (Adapted from the
reviewer's probe `P05`.) -/
theorem event_iff_bearerX :
    thermalC.conn.SEv op (pX₁ 1) (pA₂ 1) ↔
      thermalC.F.bearer (pA₂ 1).2 = thermalC.F.bearer (pX₁ 1).2 :=
  ⟨fun h => thermalC.sev_bearer h, fun hb => sev_of_op thermalC frameC partsX hzX hopX hb⟩

/-! ## The event is blocked at the actual junction -/

/-- **No typed event from the actual pre-event present** of the range-limited block. -/
theorem no_event_at_junction : ¬ ∃ Z, thermalC.conn.SEv op (pX₁ 1) Z := by
  rintro ⟨Z, h⟩
  rw [pX₁_one] at h
  exact blocked_reformation.2.2 ⟨Z, (coarse_sev_iff _ _ _).1 h⟩

/-- The end of a realization of the first derived block has the block's last reading. -/
theorem end_key_pre {X Y : Junction × Junction}
    (h : Realizes thermalC.conn.dyn thermalC.conn.key (pieces 0 (constWord qC₁ [1 / 3, 1 / 2, 1])) X Y) :
    thermalC.conn.key Y = qC₁ 1 := by
  have h' : Realizes thermalC.conn.dyn thermalC.conn.key
      [KPiece.seg 0 (1 / 3) qC₁, KPiece.seg (1 / 3) (1 / 2) qC₁, KPiece.seg (1 / 2) 1 qC₁] X Y := h
  obtain ⟨p₁, -, -, -, -, h₂⟩ := h'
  obtain ⟨p₂, -, -, -, -, h₃⟩ := h₂
  obtain ⟨p₃, hab, -, -, hag, h₄⟩ := h₃
  obtain ⟨e, -⟩ := h₄
  rw [← e]
  exact hag 1 hab (le_refl 1)

/-- A shared event of `addCold 1` from a present whose initiator sits on `βi` at reference `12` needs
the lower end of the passive range to be at most `4` (the reference the passive part is re-formed at). -/
theorem event_needs_range {Y Z : Junction × Junction} (hb : Y.1.b = βi) (hr : Y.1.ref = 12)
    (h : thermal.conn.SEv op Y Z) : Y.2.b.lo ≤ 4 := by
  have hZ₁ : Z.1 = solve (Y.1.b.add 1) Y.1.ref := op_det h.1
  rw [hb, hr] at hZ₁
  obtain ⟨-, hZ₂, hc⟩ := (thermal_Φ_iff Z).1 h.post
  have hlo : Z.2.b.lo ≤ Z.2.ref := hZ₂.2.1
  have hbear : Z.2.b = Y.2.b := thermal.sev_bearer h
  rw [hbear, hc, hZ₁, event_values.2.1] at hlo
  exact hlo

/-- **Blocked in every realization.**  Whatever present a realization of the first derived block from the
range-limited start ends at, there is no typed event of `addCold 1` from it. -/
theorem blocked_everywhere {Y : Junction × Junction}
    (h : Realizes thermalC.conn.dyn thermalC.conn.key (pieces 0 (cPair (common wIc wPc))) (pX₁ 0) Y) :
    ¬ ∃ Z, thermalC.conn.SEv op Y Z := by
  rintro ⟨Z, hs⟩
  obtain ⟨i₁, i₂⟩ := realizes_bearers (D := thermalC.conn.dyn)
    (fun hp t h1 h2 => coarse_seg_bearers hp t h1 h2) h
  have hb₁ : Y.1.b = βi := i₁
  have hb₂ : Y.2.b = βX := i₂
  rw [commonC_pre] at h
  have hk : thermalC.conn.key Y = qC₁ 1 := end_key_pre h
  have hr : Y.1.ref = 12 := by
    have h1 : Y.1.ref = (pC₁ 1).1.ref := congrArg (fun k : CK × CK => k.1.2.2.1) hk
    rw [h1]
    exact hX_one
  have hlo := event_needs_range hb₁ hr ((coarse_sev_iff _ _ _).1 hs)
  rw [hb₂] at hlo
  have hlo' : (5 : ℝ) ≤ 4 := hlo
  norm_num at hlo'

/-- **No joined history from the range-limited start.** -/
theorem no_join_from_X :
    ¬ ∃ Y Z U : Junction × Junction,
      EvJoin thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key 0 (cPair (common wIc wPc)) 1 op
        (cPair (common vIc vPc)) (pX₁ 0) Y Z U := by
  rintro ⟨Y, Z, U, h⟩
  exact blocked_everywhere h.pre ⟨Z, h.ev⟩

/-- **No labelled realization from the range-limited start**, whatever readouts the word records. -/
theorem no_word_from_X (k l : CK × CK) :
    ¬ ∃ U : Junction × Junction,
      OpRealizes thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key
        (blockWord 0 (cPair (common wIc wPc)) 1 op k l (cPair (common vIc vPc))) (pX₁ 0) U := by
  rintro ⟨U, h⟩
  obtain ⟨Y, Z, hJ, -, -⟩ := evJoin_of_realizes thermalC.conn.labels h
  exact no_join_from_X ⟨Y, Z, U, hJ⟩

/-- The range-limited start is formed. -/
theorem pX₁_formed (t : ℝ) (h1 : 0 ≤ t) (h2 : t ≤ 1) : thermalC.conn.Φ (pX₁ t) :=
  thermal.conn.dyn.formed pX₁_adm t h1 h2

/-- **The labelled word is witnessed piecewise from the range-limited start's key**: each profile is the
trace of some segment and the event readouts those of some `addCold 1` step. -/
theorem krunX :
    OpKRun thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key
      (blockWord 0 (cPair (common wIc wPc)) 1 op (thermalC.conn.key (pC₁ 1))
        (thermalC.conn.key (pA₂ 1)) (cPair (common vIc vPc)))
      (thermalC.conn.key (pX₁ 0)) (thermalC.conn.key (pA₂ 2)) := by
  rw [keyX 0]
  exact opRealizes_kRun _ _ _ joinC.realizes

/-- **The operation does not replay at the coarse key.** -/
theorem coarse_not_fit :
    ¬ OpFitAt thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key op := by
  intro hfit
  obtain ⟨y', hy', -⟩ :=
    hfit (pC₁ 1) (pA₂ 1) (pX₁ 1) evC (pX₁_formed 1 zero_le_one (le_refl 1)) (keyX 1)
  exact no_event_at_junction ⟨y', hy'⟩

/-! ## The passive segment premise also fails at the coarse key

Adopted from the reviewer's probe `P05` (review D04-A, finding M4). -/

/-- A reference profile leaving `[5, 100]`: `6 - 2t` on `[0, 1]`. -/
def rdown : ℝ → ℝ := fun t => 6 - 2 * t

/-- **Passive segments do not fit at the coarse key.**  A passive segment on `βA` whose reference falls
to `4` has the coarse reading of `solve βX 6` at its start, and no segment from `solve βX 6` has its
profile: the range `[5, 100]` is hidden from the key.  This is the premise `SegFit S.D₂ S.π₂` of `replay`
for the coarse pair. -/
theorem coarse_passive_not_segFit : ¬ SegFit thermalC.D₂ thermalC.π₂ := by
  intro hs
  have hadm : passDyn.L.Adm 0 1 (fun t => solve βA (rdown t)) :=
    quasi_adm βA_inst rdown (fun t h1 h2 => by
      show (0 : ℝ) ≤ 6 - 2 * t ∧ 6 - 2 * t ≤ 100
      constructor <;> linarith)
  have hx' : passDyn.Φ (solve βX 6) :=
    solve_formed βX_inst (by show (5 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num)
  have hπ : ckey (solve βX 6) = ckey ((fun t => solve βA (rdown t)) 0) := by
    have e : rdown 0 = 6 := by norm_num [rdown]
    show ckey (solve βX 6) = ckey (solve βA (rdown 0))
    rw [e]
    exact ckey_solve_X 6
  obtain ⟨p', hp', hstart, hag⟩ := hs zero_le_one hadm (solve βX 6) hx' hπ
  have hf : (p' 1).Formed := hp'.1 1 zero_le_one (le_refl 1)
  have hb : (p' 1).b = (p' 0).b := hp'.2 1 zero_le_one (le_refl 1)
  have hk : ckey (p' 1) = ckey (solve βA (rdown 1)) := hag 1 zero_le_one (le_refl 1)
  have href : (p' 1).ref = rdown 1 := congrArg (fun k : CK => k.2.2.1) hk
  have hlo : (p' 1).b.lo ≤ (p' 1).ref := hf.2.1
  rw [hb, hstart, href] at hlo
  have h54 : (5 : ℝ) ≤ 6 - 2 * 1 := hlo
  norm_num at h54

/-- **Compatible blocks and matching readings do not supply the typed event.**  At the coarse key:
1. the witnessed history exists from `pC₁ 0`;
2. the range-limited start is formed and has the same coarse joint key;
3. all component data hold at `pX₁ 0`, `pX₁ 1`, `pA₂ 1`, `pA₂ 2` (four words, both connector premises);
4. the reading at the actual pre-event present equals the witnessed one;
5. the initiator's local operation holds between its actual presents;
6. the labelled word is witnessed piecewise from the start's key;
7. there is no typed event from the actual pre-event present;
8. there is no joined history from the range-limited start at all;
9. the operation does not replay at the coarse key. -/
theorem hidden_guard :
    EvJoin thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key 0 (cPair (common wIc wPc)) 1 op
        (cPair (common vIc vPc)) (pC₁ 0) (pC₁ 1) (pA₂ 1) (pA₂ 2) ∧
      (thermalC.conn.Φ (pX₁ 0) ∧ thermalC.conn.key (pX₁ 0) = thermalC.conn.key (pC₁ 0)) ∧
      Parts thermalC.conn 0 1 wIc wPc vIc vPc (pX₁ 0) (pX₁ 1) (pA₂ 1) (pA₂ 2) ∧
      thermalC.conn.key (pX₁ 1) = thermalC.conn.key (pC₁ 1) ∧
      thermalC.Op op (pX₁ 1).1 (pA₂ 1).1 ∧
      OpKRun thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key
        (blockWord 0 (cPair (common wIc wPc)) 1 op (thermalC.conn.key (pC₁ 1))
          (thermalC.conn.key (pA₂ 1)) (cPair (common vIc vPc)))
        (thermalC.conn.key (pX₁ 0)) (thermalC.conn.key (pA₂ 2)) ∧
      (¬ ∃ Z, thermalC.conn.SEv op (pX₁ 1) Z) ∧
      (¬ ∃ Y Z U : Junction × Junction,
        EvJoin thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key 0 (cPair (common wIc wPc)) 1 op
          (cPair (common vIc vPc)) (pX₁ 0) Y Z U) ∧
      ¬ OpFitAt thermalC.conn.dyn thermalC.conn.SEv thermalC.conn.key op :=
  ⟨joinC, ⟨pX₁_formed 0 (le_refl 0) zero_le_one, keyX 0⟩, partsX, keyX 1, hopX, krunX,
    no_event_at_junction, no_join_from_X, coarse_not_fit⟩

end

end ASIInterp.Dynamics.EventAssembly.Thermal
