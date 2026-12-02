import ASIDyn.Dynamics01.Interp.ThermalWitness
import ASIDyn.Dynamics03.Math.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ASIDyn.Dynamics03.Interp.ThermalMixed — the thermal junction pair with passive-side edits

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 interpretation: a test of `ASIDyn.Dynamics03.Math.Mixed`, not a thermal theory.  It continues the
declared model of `ASIDyn.Dynamics01.Interp.ThermalJunction` (quasi-static junctions, one-way connector) and reuses
its formation, fitting and witness lemmas.

## The declared edit laws (example premises)

The passive junction of Dynamics01 had NO events of its own.  Here it gets two typed edits of its installed bearer,
each at its current hot-side reference (`pEdit : BEdit Bearer ℝ PEd`):

* `PEd.resplit cs` — replace the installed cold branches by the prescribed branches `cs`.
  Guard (`pGuard`): every prescribed conductance is positive and the prescribed total equals the installed total.
  Update (`pUpd`): the cold branches become `cs`.  Carried: hot conductance, range.
* `PEd.widen lo hi` — replace the installed allowed range by `[lo, hi]`.
  Guard: the new range contains the old one (`lo ≤ old lo`, `old hi ≤ hi`).
  Update: the range becomes `[lo, hi]`.  Carried: hot conductance and every cold branch.

In both the reference is kept (it is supplied by the initiating junction, which idles) and the junction is re-formed
by its own balance law; since formation is determinate (`formed_det`) the temperature is forced.  Neither guard reads
the reference (`pGuard_frame`).  These laws are DECLARED for the example.  Nothing is claimed about how a range is
widened or a branch re-split in an installation, and the model has no continuity or rate condition.

## What is proved here

* `PRel`, `resplit_intro`, `widen_intro`, `pRel_det`: the edit steps, their existence and forced successor.
* `pEd_pfit`: each edit replays at the junction key (the key keeps the total cold conductance and the range, which
  is all the guards read; it does not keep the split).  `pEd_pfit_via_generic`: the same from the three component
  premises of the generic `BEdit.pfit`.
* `passEdDyn`, `thermalW`, `thermalM`: the passive junction with edit events, the one-way pair on it, and the mixed
  pair.  `thermalW_Φ`, `thermalW_L`, `thermalW_dyn`, `thermalW_sev`, `thermalM_sev_shared`: the joint presents, the
  joint interval law, the shared events and the whole shared-event dynamics are LITERALLY those of Dynamics01's
  `thermal` (`Iff.rfl` / `rfl`).
  `thermalM_editLaw`, `thermalM_dyn_eq_union`.
* `init_only_at_zero`: the initiator-alone branch of `thermalM` exists only where the initiator's temperature is `0`
  (installing a branch changes the temperature everywhere else, and then the passive junction cannot idle).  So
  it fires at none of the mixed-history or exchange witness presents, whose initiator temperatures are `4`, `5` and
  `6`.  `two_labels`: at reference `0`, where it does fire, ONE pair of presents carries both the `init` and the
  `shared` label, with different participation data — the label is recorded, not derived.  `two_labels_who`: the
  two participation data read against the event law at `z₀`.
* `thermalW_opFitAt` (Dynamics01's `thermal_opFitAt`, transferred), `thermalM_branchFit`, `thermalM_segFit`.
* **The witnessed mixed history** `mixA`: on `[0, 1]` the pair is driven with the passive range `[5, 100]`; at
  `t = 1` the passive junction's range is widened to `[0, 100]` (passive-alone), then the initiating junction
  installs a cold branch (shared: `6 → 4`, the passive junction re-forms at `4`); on `[1, 2]` the pair is driven
  again.  Both operation families occur.
* **A genuinely distinct same-key start** `xY` (initiator split `(1/2, 1/2)`, passive split `(2, 2)`):
  `xY_formed`, `xY_key`, `xY_ne`, `start_flows_differ_Y`.
* **Replay** `replay_Y` and its content `replay_Y_content`: in EVERY replay from `xY` the widening keeps the
  initiating junction's entire present and acts on the start's own `(2, 2)` bearer, and the shared operation acts on
  the start's own `(1/2, 1/2)` initiator; `replay_Y_differs`: the installed data after the events differ from the
  witnessed history's although times, operations, operands and every retained readout agree.

Scope.  Quasi-static idealization with supplied laws.  No physical installation, reachability or continuity claim.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics

noncomputable section

/-! ## The passive-side edits -/

/-- Passive-side edit operations with their operands. -/
inductive PEd
  | resplit (cs : List ℝ)
  | widen (lo hi : ℝ)

/-- The bearer with its cold branches replaced. -/
def Bearer.resplit (β : Bearer) (cs : List ℝ) : Bearer := { β with cold := cs }

/-- The bearer with its allowed range replaced. -/
def Bearer.rerange (β : Bearer) (lo hi : ℝ) : Bearer := { β with lo := lo, hi := hi }

/-- **The declared guards.**  `resplit cs`: positive prescribed branches with the installed total.  `widen lo hi`:
the new range contains the installed one.  Neither reads the reference. -/
def pGuard : PEd → Bearer → ℝ → Prop
  | PEd.resplit cs, β, _ => (∀ g ∈ cs, 0 < g) ∧ cs.sum = β.G
  | PEd.widen lo hi, β, _ => lo ≤ β.lo ∧ β.hi ≤ hi

/-- **The declared bearer updates.** -/
def pUpd : PEd → Bearer → Bearer
  | PEd.resplit cs, β => β.resplit cs
  | PEd.widen lo hi, β => β.rerange lo hi

/-- The passive-side edits of a junction. -/
def pEdit : BEdit Bearer ℝ PEd := ⟨pGuard, pUpd⟩

/-- The edit step of a junction: formed before and after, guard, bearer updated, reference kept. -/
def PRel : PEd → Junction → Junction → Prop := pEdit.Rel jReform Junction.Formed

theorem pRel_iff (j : PEd) (x y : Junction) :
    PRel j x y ↔ x.Formed ∧ y.Formed ∧ pGuard j x.b x.ref ∧ y.b = pUpd j x.b ∧ y.ref = x.ref := Iff.rfl

/-- The guards do not read the reference. -/
theorem pGuard_frame (j : PEd) (β : Bearer) (r r' : ℝ) (h : pGuard j β r) : pGuard j β r' := by
  cases j with
  | resplit cs => exact h
  | widen lo hi => exact h

theorem Bearer.resplit_G (β : Bearer) (cs : List ℝ) : (β.resplit cs).G = cs.sum := rfl

theorem Bearer.rerange_G (β : Bearer) (lo hi : ℝ) : (β.rerange lo hi).G = β.G := rfl

/-- **A re-split exists** from every formed junction for positive prescribed branches of the installed total. -/
theorem resplit_intro {cs : List ℝ} (hpos : ∀ g ∈ cs, 0 < g) {x : Junction} (hsum : cs.sum = x.b.G)
    (hx : x.Formed) : PRel (PEd.resplit cs) x (solve (x.b.resplit cs) x.ref) :=
  ⟨hx, solve_formed (β := x.b.resplit cs) ⟨hx.1.1, hpos⟩ hx.2.1 hx.2.2.1, ⟨hpos, hsum⟩, rfl, rfl⟩

/-- **A widening exists** from every formed junction for a range containing the installed one. -/
theorem widen_intro {lo hi : ℝ} {x : Junction} (h1 : lo ≤ x.b.lo) (h2 : x.b.hi ≤ hi) (hx : x.Formed) :
    PRel (PEd.widen lo hi) x (solve (x.b.rerange lo hi) x.ref) :=
  ⟨hx, solve_formed (β := x.b.rerange lo hi) hx.1 (le_trans h1 hx.2.1) (le_trans hx.2.2.1 h2), ⟨h1, h2⟩,
    rfl, rfl⟩

/-- The successor of an edit is forced (formation is determinate). -/
theorem pRel_det {j : PEd} {x y : Junction} (h : PRel j x y) : y = solve (pUpd j x.b) x.ref := by
  obtain ⟨-, hy, -, hb, hr⟩ := h
  have hb' : y.b = pUpd j x.b := hb
  have hr' : y.ref = x.ref := hr
  rw [hy.eq_solve, hb', hr']

/-- **Each edit replays at the junction key.**  The guards read the total cold conductance and the range, which the
key keeps; the update of the summary is decided by the summary and the operand. -/
theorem pEd_pfit (j : PEd) : PFit Junction.Formed PRel Junction.key j := by
  intro x y x' hA _ _ hx' hπ
  obtain ⟨-, hy, hg, hb, hr⟩ := hA
  have hr' : y.ref = x.ref := hr
  obtain ⟨hs, hrf, -⟩ := (key_eq_iff _ _).1 hπ
  cases j with
  | resplit cs =>
    have hg' : (∀ g ∈ cs, 0 < g) ∧ cs.sum = x.b.G := hg
    have hb' : y.b = x.b.resplit cs := hb
    have hs' : SameSum (x'.b.resplit cs) y.b := by
      rw [hb']
      exact ⟨hs.1, rfl, hs.2.2.1, hs.2.2.2⟩
    have hin : (x'.b.resplit cs).Inst := ⟨hx'.1.1, hg'.1⟩
    have hf : (⟨x'.b.resplit cs, y.ref, y.T⟩ : Junction).Formed := hy.transport hin hs'
    exact ⟨⟨x'.b.resplit cs, y.ref, y.T⟩,
      ⟨hx', hf, ⟨hg'.1, hg'.2.trans hs.2.1.symm⟩, rfl, hr'.trans hrf.symm⟩, hf, key_transport hs'⟩
  | widen lo hi =>
    have hg' : lo ≤ x.b.lo ∧ x.b.hi ≤ hi := hg
    have hb' : y.b = x.b.rerange lo hi := hb
    have hs' : SameSum (x'.b.rerange lo hi) y.b := by
      rw [hb']
      exact ⟨hs.1, hs.2.1, rfl, rfl⟩
    have hin : (x'.b.rerange lo hi).Inst := hx'.1
    have hf : (⟨x'.b.rerange lo hi, y.ref, y.T⟩ : Junction).Formed := hy.transport hin hs'
    have g1 : lo ≤ x'.b.lo := by
      rw [hs.2.2.1]
      exact hg'.1
    have g2 : x'.b.hi ≤ hi := by
      rw [hs.2.2.2]
      exact hg'.2
    exact ⟨⟨x'.b.rerange lo hi, y.ref, y.T⟩, ⟨hx', hf, ⟨g1, g2⟩, rfl, hr'.trans hrf.symm⟩, hf,
      key_transport hs'⟩

/-- **The same replay from the generic `BEdit.pfit`**: the key decides the guard, the updated bearer of the new
start is formable at its own reference, and the key after is fixed by the key before.  (Adopted from the separated
review, probe P7; it shows the generic lemma's three premises hold for the declared edits.) -/
theorem pEd_pfit_via_generic (j : PEd) : PFit Junction.Formed PRel Junction.key j := by
  refine BEdit.pfit (E := pEdit) (F := jReform) (Φ := Junction.Formed) (π := Junction.key) (j := j) ?_ ?_ ?_
  · intro x x' _ _ hπ hg
    obtain ⟨hs, -, -⟩ := (key_eq_iff _ _).1 hπ
    cases j with
    | resplit cs =>
      have hg' : (∀ g ∈ cs, 0 < g) ∧ cs.sum = x.b.G := hg
      exact ⟨hg'.1, hg'.2.trans hs.2.1.symm⟩
    | widen lo hi =>
      have hg' : lo ≤ x.b.lo ∧ x.b.hi ≤ hi := hg
      exact ⟨by show lo ≤ x'.b.lo; rw [hs.2.2.1]; exact hg'.1, by show x'.b.hi ≤ hi; rw [hs.2.2.2]; exact hg'.2⟩
  · intro x y x' hR hx' hπ
    obtain ⟨hs, hrf, -⟩ := (key_eq_iff _ _).1 hπ
    obtain ⟨-, hy, hg, hb, hr⟩ := hR
    have hb' : y.b = pUpd j x.b := hb
    have hr' : y.ref = x.ref := hr
    have hrng := hy.range
    rw [hb', hr', ← hrf] at hrng
    cases j with
    | resplit cs =>
      have hg' : (∀ g ∈ cs, 0 < g) ∧ cs.sum = x.b.G := hg
      refine ⟨solve (x'.b.resplit cs) x'.ref, solve_formed (β := x'.b.resplit cs) ⟨hx'.1.1, hg'.1⟩ ?_ ?_, rfl, rfl⟩
      · exact hx'.2.1
      · exact hx'.2.2.1
    | widen lo hi =>
      have h1 : lo ≤ x'.ref := hrng.1
      have h2 : x'.ref ≤ hi := hrng.2
      exact ⟨solve (x'.b.rerange lo hi) x'.ref, solve_formed (β := x'.b.rerange lo hi) hx'.1 h1 h2, rfl, rfl⟩
  · intro x y x' y' hR hR' hπ
    obtain ⟨hs, hrf, -⟩ := (key_eq_iff _ _).1 hπ
    have hb : y.b = pUpd j x.b := hR.2.2.2.1
    have hb' : y'.b = pUpd j x'.b := hR'.2.2.2.1
    have hr : y.ref = x.ref := hR.2.2.2.2
    have hr' : y'.ref = x'.ref := hR'.2.2.2.2
    have hss : SameSum y'.b y.b := by
      rw [hb, hb']
      cases j with
      | resplit cs => exact ⟨hs.1, rfl, hs.2.2.1, hs.2.2.2⟩
      | widen lo hi => exact ⟨hs.1, hs.2.1, rfl, rfl⟩
    have hrr : y'.ref = y.ref := by rw [hr, hr', hrf]
    exact (key_eq_iff _ _).2 ⟨hss, hrr, formed_T_of_sameSum hR.2.1 hR'.2.1 hss hrr⟩

/-! ## The mixed pair -/

theorem pEv_formed {x y : Junction} (h : ∃ j, PRel j x y) : x.Formed ∧ y.Formed := by
  obtain ⟨j, h⟩ := h
  exact ⟨h.1, h.2.1⟩

/-- The passive junction with its edits as events of its own. -/
def passEdDyn : Dyn ℝ Junction := jDyn (fun x y => ∃ j, PRel j x y) pEv_formed

theorem passEdDyn_segFit : SegFit passEdDyn Junction.key := jDyn_segFit _ pEv_formed

/-- The one-way pair of Dynamics01 with the passive junction's edit events admitted in its own dynamics. -/
def thermalW : OneWay Junction Junction JKey JKey JOp Bearer ℝ where
  D₁ := initDyn
  D₂ := passEdDyn
  π₁ := Junction.key
  π₂ := Junction.key
  Op := OpRel
  op_ev := fun o _ _ h => ⟨o, h⟩
  F := jReform
  out := JKey.T
  rin := JKey.ref
  rin_ref := fun _ => rfl

/-- **The mixed thermal pair**: shared `addCold`, initiator-alone `addCold`, and the passive-side edits.  The
initiator-alone branch exists only where installing the branch leaves the supplied temperature unchanged, which in
this model means only at initiator temperature `0` (`init_only_at_zero`). -/
def thermalM : Mixed Junction Junction JKey JKey JOp JOp PEd Bearer ℝ where
  W := thermalW
  L₁ := OpRel
  l₁_ev := fun o _ _ h => ⟨o, h⟩
  L₂ := PRel
  l₂_ev := fun j _ _ h => ⟨j, h⟩

/-- The passive-alone operations of the mixed thermal pair are the declared bearer edits. -/
theorem thermalM_editLaw : thermalM.EditLaw pEdit := fun _ _ _ => Iff.rfl

theorem pEdit_guardFrame (j : PEd) : pEdit.GuardFrame j := fun β r r' h => pGuard_frame j β r r' h

/-! ### The same joint presents, interval law and shared events as Dynamics01's `thermal` -/

theorem thermalW_Φ (x : Junction × Junction) : thermalW.conn.Φ x ↔ thermal.conn.Φ x := Iff.rfl

theorem thermalW_L : thermalW.conn.dyn.L = thermal.conn.dyn.L := rfl

/-- The shared-event dynamics of the pair with edit events IS Dynamics01's: the passive junction's own events do
not enter it. -/
theorem thermalW_dyn : thermalW.conn.dyn = thermal.conn.dyn := rfl

theorem thermalW_sev (o : JOp) (x y : Junction × Junction) :
    thermalW.conn.SEv o x y ↔ thermal.conn.SEv o x y := Iff.rfl

theorem thermalM_Φ (x : Junction × Junction) : thermalM.conn.Φ x ↔ thermal.conn.Φ x := Iff.rfl

theorem thermalM_L : thermalM.conn.dyn.L = thermal.conn.dyn.L := rfl

theorem thermalM_sev_shared (o : JOp) (x y : Junction × Junction) :
    thermalM.conn.SEv (MOp.shared o) x y ↔ thermal.conn.SEv o x y := Iff.rfl

theorem thermalM_key (x : Junction × Junction) : thermalM.conn.key x = thermal.conn.key x := rfl

/-- Joint formation, unfolded. -/
theorem thermalM_Φ_iff (x : Junction × Junction) :
    thermalM.conn.Φ x ↔ x.1.Formed ∧ x.2.Formed ∧ x.2.ref = x.1.T :=
  thermal_Φ_iff x

theorem thermalW_sup (x : Junction) : thermalW.sup x = x.T := rfl

theorem thermalW_det : thermalW.F.Det thermalW.D₂.Φ := formed_det

/-- The typed local operations cover the members' events, so the mixed dynamics is the union of Dynamics01's
shared-event dynamics and the inherited idle-partner `pairDyn`. -/
theorem thermalM_dyn_eq_union : thermalM.conn.dyn = thermalW.unionDyn :=
  thermalM.dyn_eq_union (fun _ _ h => h) (fun _ _ h => h)

/-! ### Fitting -/

/-- **Dynamics01's shared fitting result, on the pair with edit events.**  The statement is the one proved in
`ThermalJunction.thermal_opFitAt`; the passive junction's own events do not enter it. -/
theorem thermalW_opFitAt (o : JOp) : OpFitAt thermalW.conn.dyn thermalW.conn.SEv thermalW.conn.key o :=
  fun x y x' hE hx' hπ => thermal_opFitAt o x y x' hE hx' hπ

theorem thermalM_branchFit (ms : List (OpPiece ℝ (JKey × JKey) (MOp JOp JOp PEd))) : thermalM.BranchFit ms :=
  thermalM.branchFit_of_all thermalW_opFitAt op_pfit pEd_pfit ms

theorem thermalM_segFit : SegFit thermalM.conn.dyn thermalM.conn.key :=
  thermalM.segFit initDyn_segFit passEdDyn_segFit

/-! ### The initiator-alone branch, and one step with two participation labels -/

/-- **The initiator-alone branch is confined to initiator temperature `0`.**  An `init (addCold g)` step keeps the
passive junction's entire present, so the supplied temperature cannot change; with one more cold branch the balance
law gives the same temperature only at `0`.  (Adopted from the separated review, probe P3.) -/
theorem init_only_at_zero {g : ℝ} {x y : Junction × Junction}
    (h : thermalM.conn.SEv (MOp.init (JOp.addCold g)) x y) : x.1.T = 0 := by
  have hop : OpRel (JOp.addCold g) x.1 y.1 := h.1
  obtain ⟨hg, hx1, hy1, hb, hr⟩ := hop
  have hkeep : y.2 = x.2 := h.2.1
  have cx : x.2.ref = x.1.T := ((thermalM_Φ_iff x).1 h.pre).2.2
  have cy : y.2.ref = y.1.T := ((thermalM_Φ_iff y).1 h.post).2.2
  have hT : y.1.T = x.1.T := by rw [← cy, ← cx, hkeep]
  have bx : x.1.b.gh * (x.1.ref - x.1.T) = x.1.b.G * x.1.T := hx1.2.2.2
  have by' : y.1.b.gh * (y.1.ref - y.1.T) = y.1.b.G * y.1.T := hy1.2.2.2
  rw [hb, hr, hT, Bearer.add_G] at by'
  have by'' : x.1.b.gh * (x.1.ref - x.1.T) = (g + x.1.b.G) * x.1.T := by'
  have hz : g * x.1.T = 0 := by linarith
  rcases mul_eq_zero.1 hz with h0 | h0
  · exact absurd h0 (ne_of_gt hg)
  · exact h0

/-- A joint present at hot-side reference `0`: every temperature is `0`. -/
def z₀ : Junction × Junction := (solve βi 0, solve βA 0)

/-- The same pair after the initiating junction installs one more cold branch at reference `0`. -/
def z₁ : Junction × Junction := (solve (βi.add 1) 0, solve βA 0)

theorem Ti_zero : (solve βi 0).T = 0 := by
  rw [Ti]
  norm_num

theorem Ti'_zero : (solve (βi.add 1) 0).T = 0 := by
  rw [Ti']
  norm_num

theorem z₀_formed : thermalM.conn.Φ z₀ :=
  pair_formed βi_inst βA_inst (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num) Ti_zero.symm

theorem z₁_formed : thermalM.conn.Φ z₁ :=
  pair_formed βi'_inst βA_inst (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 0; norm_num) (by show (0 : ℝ) ≤ 100; norm_num) Ti'_zero.symm

/-- **One pair of presents, two recorded participations.**  At reference `0` installing a cold branch leaves the
supplied temperature at `0`.  The step from `z₀` to `z₁` is an initiator-alone `addCold 1` (the passive junction
keeps its entire present) AND a shared `addCold 1` (the passive junction re-forms on its kept bearer, to the same
present).  The two labels have different participation data, so `MOp.who` is not a function of the two presents. -/
theorem two_labels :
    thermalM.conn.SEv (MOp.init op) z₀ z₁ ∧ thermalM.conn.SEv (MOp.shared op) z₀ z₁ ∧
      (MOp.init op : MOp JOp JOp PEd).who ≠ (MOp.shared op : MOp JOp JOp PEd).who := by
  have h1 : (solve βi 0).Formed := ((thermalM_Φ_iff z₀).1 z₀_formed).1
  have hop : OpRel op (solve βi 0) (solve (βi.add 1) 0) := op_intro (g := 1) one_pos h1
  have hi : thermalM.conn.SEv (MOp.init op) z₀ z₁ :=
    (thermalM.sev_init_iff op z₀ z₁).2 ⟨⟨hop, rfl⟩, z₀_formed, z₁_formed⟩
  have hs : thermalM.conn.SEv (MOp.shared op) z₀ z₁ :=
    ⟨hop, Reform.re_refl (F := jReform) ((thermalM_Φ_iff z₀).1 z₀_formed).2.1, z₀_formed, z₁_formed⟩
  exact ⟨hi, hs, fun h => by cases h⟩

/-- The generic `Mixed.shared_as_init` gives the initiator-alone label from the shared step. -/
theorem two_labels_generic : thermalM.conn.SEv (MOp.init op) z₀ z₁ :=
  thermalM.shared_as_init thermalW_det two_labels.2.1
    (by show (solve (βi.add 1) 0).T = (solve βi 0).T; rw [Ti'_zero, Ti_zero]) two_labels.2.1.1

/-- **The two participation data read against the event law at `z₀`.**  EVERY initiator-alone `addCold 1` step
from `z₀` keeps the passive junction's entire present (`Mixed.who_initOnly_keeps`); every shared `addCold 1` step
from `z₀` is the initiating junction's operation with the passive BEARER kept (`Mixed.who_both_shared`) — at `z₀`
the kept bearer happens to force the same present. -/
theorem two_labels_who :
    (∀ y, thermalM.conn.SEv (MOp.init op) z₀ y → y.2 = z₀.2) ∧
      ∀ y, thermalM.conn.SEv (MOp.shared op) z₀ y → OpRel op z₀.1 y.1 ∧ y.2.b = z₀.2.b := by
  constructor
  · intro y h
    exact thermalM.who_initOnly_keeps (m := MOp.init op) rfl h
  · intro y h
    obtain ⟨o, ho, hop, hb⟩ := thermalM.who_both_shared (m := MOp.shared op) rfl h
    cases ho
    exact ⟨hop, hb⟩

/-! ## Installed data of the new witnesses -/

/-- Passive junction, cold split `(2, 2)`, allowed reference range `[5, 100]`. -/
def βY : Bearer := ⟨1, [2, 2], 5, 100⟩

/-- Passive junction, cold split `(3, 1)`, allowed reference range `[0, 100]`. -/
def βC : Bearer := ⟨1, [3, 1], 0, 100⟩

theorem βY_inst : βY.Inst := inst_two one_pos (by norm_num) (by norm_num)

theorem βC_inst : βC.Inst := inst_two one_pos (by norm_num) one_pos

theorem βY_G : βY.G = 4 := by norm_num [Bearer.G, βY]

theorem βC_G : βC.G = 4 := by norm_num [Bearer.G, βC]

theorem TX (r : ℝ) : (solve βX r).T = r / 5 := by
  rw [solve_T, βX_G]
  show (1 : ℝ) * r / (1 + 4) = r / 5
  norm_num

theorem TY (r : ℝ) : (solve βY r).T = r / 5 := by
  rw [solve_T, βY_G]
  show (1 : ℝ) * r / (1 + 4) = r / 5
  norm_num

theorem TC (r : ℝ) : (solve βC r).T = r / 5 := by
  rw [solve_T, βC_G]
  show (1 : ℝ) * r / (1 + 4) = r / 5
  norm_num

/-- Widening `[5, 100]` to `[0, 100]` on the `(1, 3)` bearer gives the `(1, 3)` bearer of Dynamics01. -/
theorem βX_widen : βX.rerange 0 100 = βA := rfl

/-- Widening `[5, 100]` to `[0, 100]` on the `(2, 2)` bearer gives the `(2, 2)` bearer of Dynamics01. -/
theorem βY_widen : βY.rerange 0 100 = βB := rfl

theorem sameSum_YX : SameSum βY βX := ⟨rfl, by rw [βY_G, βX_G], rfl, rfl⟩

theorem βY_ne_βX : βY ≠ βX := by
  intro h
  have h1 : βY.cold = βX.cold := congrArg Bearer.cold h
  have h2 : ([2, 2] : List ℝ) = [1, 3] := h1
  have h3 : (2 : ℝ) = 1 := (List.cons.inj h2).1
  norm_num at h3

/-- The widening operation of the witnesses. -/
def jw : PEd := PEd.widen 0 100

/-! ## The witnessed mixed history -/

/-- Hot-side reference before the events: `10 + 2t` on `[0, 1]` (the initiator's temperature runs from `5` to `6`,
inside the passive range `[5, 100]`). -/
def hX₁ : ℝ → ℝ := fun t => 10 + 2 * t

/-- The joint segment before the events, with the passive range `[5, 100]`. -/
def pX₁ : ℝ → Junction × Junction := pairSeg βi βX hX₁

theorem pX₁_adm : thermalM.conn.dyn.L.Adm 0 1 pX₁ := by
  show thermal.conn.dyn.L.Adm 0 1 (pairSeg βi βX hX₁)
  exact pairSeg_adm βi_inst βX_inst hX₁
    (fun t h1 h2 => by
      have e : hX₁ t = 10 + 2 * t := rfl
      show (0 : ℝ) ≤ hX₁ t ∧ hX₁ t ≤ 100
      rw [e]
      constructor <;> linarith)
    (fun t h1 h2 => by
      have e : (solve βi (hX₁ t)).T = (10 + 2 * t) / 2 := by
        rw [Ti]
        rfl
      show (5 : ℝ) ≤ (solve βi (hX₁ t)).T ∧ (solve βi (hX₁ t)).T ≤ 100
      rw [e]
      constructor <;> linarith)

/-- The start of the witnessed history. -/
theorem pX₁_zero : pX₁ 0 = (solve βi 10, solve βX 5) := by
  have e1 : hX₁ 0 = 10 := by norm_num [hX₁]
  have e2 : (10 : ℝ) / 2 = 5 := by norm_num
  show (solve βi (hX₁ 0), solve βX (solve βi (hX₁ 0)).T) = (solve βi 10, solve βX 5)
  rw [e1, Ti, e2]

/-- The joint present just before the events is Dynamics01's range-limited start `xX`. -/
theorem pX₁_one : pX₁ 1 = xX := by
  have e1 : hX₁ 1 = 12 := by norm_num [hX₁]
  have e2 : (12 : ℝ) / 2 = 6 := by norm_num
  show (solve βi (hX₁ 1), solve βX (solve βi (hX₁ 1)).T) = (solve βi 12, solve βX 6)
  rw [e1, Ti, e2]

theorem xX_formedM : thermalM.conn.Φ xX := xX_formed

/-- **The passive-alone widening** at reference `6`: the range `[5, 100]` becomes `[0, 100]`; the initiating
junction's entire present is kept, and so are the passive junction's branches, reference and temperature. -/
theorem widen_lit : thermalM.conn.SEv (MOp.pass jw) xX (solve βi 12, solve βA 6) := by
  have hx2 : (solve βX 6).Formed := ((thermalM_Φ_iff xX).1 xX_formedM).2.1
  have h : PRel jw (solve βX 6) (solve ((solve βX 6).b.rerange 0 100) (solve βX 6).ref) :=
    widen_intro (lo := 0) (hi := 100) (x := solve βX 6) (by show (0 : ℝ) ≤ 5; norm_num)
      (by show (100 : ℝ) ≤ 100; norm_num) hx2
  exact (thermalM.sev_pass_iff jw xX (solve βi 12, solve βA 6)).2 ⟨⟨h, rfl⟩, xX_formedM, x1_formed⟩

/-- The widening changed the passive present: its installed range. -/
theorem widen_changed : (solve βA 6 : Junction) ≠ solve βX 6 := by
  intro h
  have h1 : (0 : ℝ) = 5 := congrArg (fun x : Junction => x.b.lo) h
  norm_num at h1

/-- The retained profile before the events. -/
def qX₁ : ℝ → JKey × JKey := fun t => thermalM.conn.key (pX₁ t)

/-- **The witnessed mixed history.**  Segment on `[0, 1]`; at `t = 1` the passive-alone widening and then the shared
operation `addCold 1`; segment on `[1, 2]`.  The intermediate present is `pA₁ 1`, and the second event and the
second segment are those of Dynamics01's witnessed history. -/
theorem mixA :
    SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qX₁ qA₂ (MOp.pass jw)
      (MOp.shared op) (pX₁ 0) pX₁ pA₂ (pA₁ 1) := by
  have e1 : thermalM.conn.SEv (MOp.pass jw) (pX₁ 1) (pA₁ 1) := by
    rw [pX₁_one, pA₁_one]
    exact widen_lit
  have e2 : thermalM.conn.SEv (MOp.shared op) (pA₁ 1) (pA₂ 1) := evA
  exact ⟨zero_le_one, one_le_two, pX₁_adm, rfl, fun _ _ _ => rfl, e1, e2, pA₂_adm, fun _ _ _ => rfl⟩

/-- The supplied mixed word: both operation families, both events at the scheduled instant `1`. -/
def wordA : List (OpPiece ℝ (JKey × JKey) (MOp JOp JOp PEd)) :=
  seesWord 0 1 2 qX₁ qA₂ (MOp.pass jw) (MOp.shared op) (thermalM.conn.key (pA₁ 1))

/-- Its operations with their times, in order: the passive-alone widening, then the shared `addCold 1`. -/
theorem wordA_ops : opsOf wordA = [(1, MOp.pass jw), (1, MOp.shared op)] := rfl

/-- Their participation data: the passive part only, then both parts. -/
theorem wordA_who : (opsOf wordA).map (fun e => e.2.who) = [Who.passOnly, Who.both] := rfl

/-- The supplied retained history. -/
theorem hkA_M :
    OpKRun thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key wordA (qX₁ 0)
      (thermalM.conn.key (pA₂ 2)) :=
  opRealizes_kRun _ _ _ mixA.realizes

/-! ## A genuinely distinct start with the same retained description -/

/-- The other start: the initiator with its cold conductance split `(1/2, 1/2)`, the passive junction with the
split `(2, 2)` and the range `[5, 100]`. -/
def xY : Junction × Junction := (solve βi₂ 10, solve βY 5)

theorem xY_formed : thermalM.conn.Φ xY :=
  pair_formed βi₂_inst βY_inst (by show (0 : ℝ) ≤ 10; norm_num) (by show (10 : ℝ) ≤ 100; norm_num)
    (by show (5 : ℝ) ≤ 5; norm_num) (by show (5 : ℝ) ≤ 100; norm_num)
    (by rw [Ti₂]; norm_num)

/-- The same retained start as the witnessed history. -/
theorem xY_key : thermalM.conn.key xY = qX₁ 0 := by
  have k1 : (solve βi₂ 10).key = (solve βi 10).key :=
    (key_eq_iff _ _).2 ⟨sameSum_i, rfl, by rw [Ti₂, Ti]⟩
  have k2 : (solve βY 5).key = (solve βX 5).key :=
    (key_eq_iff _ _).2 ⟨sameSum_YX, rfl, by rw [TY, TX]⟩
  show thermalM.conn.key xY = thermalM.conn.key (pX₁ 0)
  rw [pX₁_zero]
  exact Prod.ext k1 k2

/-- A genuinely different present: the passive bearers differ. -/
theorem xY_ne : xY ≠ pX₁ 0 := by
  rw [pX₁_zero]
  intro h
  exact βY_ne_βX (congrArg (fun x : Junction × Junction => x.2.b) h)

/-- The hidden difference is operative: the branch heat flows of the two passive starts differ. -/
theorem start_flows_differ_Y : xY.2.flows = [2, 2] ∧ (pX₁ 0).2.flows = [1, 3] := by
  constructor
  · show [2 * (solve βY 5).T, 2 * (solve βY 5).T] = [2, 2]
    rw [TY]
    norm_num
  · rw [pX₁_zero]
    show [1 * (solve βX 5).T, 3 * (solve βX 5).T] = [1, 3]
    rw [TX]
    norm_num

/-! ## Replay of the mixed history from the other start -/

/-- **Replay.**  The supplied mixed history is realized from the other start: the same profiles on `[0, 1]` and
`[1, 2]`; at time `1` the SAME passive-alone widening and then the SAME shared operation, between the actual end of
the first segment and the actual start of the second, through an intermediate present with the supplied
intermediate readout; the same retained end; a timed run of the mixed dynamics over `[0, 2]`. -/
theorem replay_Y :
    ∃ (p₁ p₂ : ℝ → Junction × Junction) (m : Junction × Junction),
      SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qX₁ qA₂ (MOp.pass jw)
        (MOp.shared op) xY p₁ p₂ m ∧
      thermalM.conn.key m = thermalM.conn.key (pA₁ 1) ∧
      thermalM.conn.key (p₂ 2) = thermalM.conn.key (pA₂ 2) ∧ Run thermalM.conn.dyn 0 2 xY (p₂ 2) :=
  thermalM.sees_replay initDyn_segFit passEdDyn_segFit (thermalM_branchFit _) hkA_M xY xY_formed xY_key

/-- **What every replay from the other start does.**  The widening keeps the initiating junction's ENTIRE present
and acts on the start's own `(2, 2)` bearer, which becomes Dynamics01's `βB`; the shared operation keeps that bearer
and acts on the start's own `(1/2, 1/2)` initiator. -/
theorem replay_Y_content {p₁ p₂ : ℝ → Junction × Junction} {m : Junction × Junction}
    (h : SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qX₁ qA₂ (MOp.pass jw)
      (MOp.shared op) xY p₁ p₂ m) :
    (p₁ 1).2.b = βY ∧ m.1 = (p₁ 1).1 ∧ m.2.b = βB ∧ (p₂ 1).2.b = βB ∧ (p₂ 1).1.b = βi₂.add 1 := by
  have hb0 : (p₁ 0).2.b = βY := by
    rw [h.start]
    rfl
  have hb1 : (p₁ 1).2.b = βY := (h.adm₁.2.1.2 1 zero_le_one (le_refl 1)).trans hb0
  have hi0 : (p₁ 0).1.b = βi₂ := by
    rw [h.start]
    rfl
  have hi1 : (p₁ 1).1.b = βi₂ := (h.adm₁.1.2 1 zero_le_one (le_refl 1)).trans hi0
  have hm1 : m.1 = (p₁ 1).1 := thermalM.sev_pass_keeps h.ev₁
  have hL : PRel jw (p₁ 1).2 m.2 := h.ev₁.2.1
  have hmb : m.2.b = (p₁ 1).2.b.rerange 0 100 := hL.2.2.2.1
  have hmB : m.2.b = βB := by
    rw [hmb, hb1]
    rfl
  have hs : thermalW.conn.SEv op m (p₂ 1) := h.ev₂
  have hpb : (p₂ 1).2.b = m.2.b := thermalW.sev_bearer hs
  have hop : OpRel op m.1 (p₂ 1).1 := hs.1
  obtain ⟨-, -, -, hbb, -⟩ := hop
  have hib : (p₂ 1).1.b = βi₂.add 1 := by rw [hbb, hm1, hi1]
  exact ⟨hb1, hm1, hmB, hpb.trans hmB, hib⟩

/-- **The replay differs where the key is silent.**  After the two events every replay from the other start has
the passive bearer `(2, 2)` and the initiator branches `(1, 1/2, 1/2)`; the witnessed history has `(1, 3)` and
`(1, 1)`.  Times, operations, operands, participation and every retained readout are the same. -/
theorem replay_Y_differs {p₁ p₂ : ℝ → Junction × Junction} {m : Junction × Junction}
    (h : SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qX₁ qA₂ (MOp.pass jw)
      (MOp.shared op) xY p₁ p₂ m) :
    (p₂ 1).2.b ≠ (pA₂ 1).2.b ∧ (p₂ 1).1.b.cold = [1, 1 / 2, 1 / 2] ∧ (pA₂ 1).1.b.cold = [1, 1] := by
  obtain ⟨-, -, -, hpb, hib⟩ := replay_Y_content h
  refine ⟨?_, ?_, ?_⟩
  · rw [hpb, pA₂_one]
    exact βB_ne_βA
  · rw [hib]
    rfl
  · rw [pA₂_one]
    rfl

end

end ASIInterp.Dynamics.Thermal
