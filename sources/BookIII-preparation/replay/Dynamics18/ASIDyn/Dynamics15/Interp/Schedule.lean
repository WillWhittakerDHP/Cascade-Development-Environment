import ASIDyn.Dynamics15.Math.Attach
import ASIDyn.Dynamics15.Math.Schedule
import ASIDyn.Dynamics10.Interp.ThermalUnshared
import ASIDyn.Dynamics11.Interp.IdealReceiver

/-!
# ASIDyn.Dynamics15.Interp.Schedule — the finite thermal schedule as one actual history, read and passed on

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
An interpretation: a test of `ASIDyn.Dynamics15.Math.*` on Dynamics10's `ThermalSchedule` (the declared thermal
junction pair `thermalM`, three blocks, operations `jr`, `op` at `t = 1` through the named intermediate `mP`, `op2`
at `t = 2`).  Every law is inherited; nothing here is a thermal theory.

## Results

| result | declaration |
|---|---|
| from `joined` (Dynamics10 `sched_assemble`, the forward direction of `sched_assemble_iff`), an actual Dynamics13 history over `[0, 3]` from `pA₁ 0` to `pE₃ 3` that tracks the realized time-chained `schedWord` and whose occurrences are the named junction steps | `recovered` |
| the actual junctions at the witness level: before/after each occurrence, including `mP` shared between the two operations at `1`, and `pC₂ 2 → pE₃ 2` at `2`; the log order `jr, op` at `1`, `op2` at `2` | `rec_sides`, `rec_ops` |
| an interior reading on the nonconstant intervening block: exactly one key reading at `5/4` and at `3/2`, the two differ | `rec_interior` |
| through the ideal receiver on offset `δ`: the same occurrence order, the receiver completed at every named junction, the indication `(qC₂ t).1.T + δ` at `5/4` and `3/2` | `lifted_sides`, `lifted_interior` |
| through the regroup map (`recvFlat`, flat three-part account): the named sites re-bracketed | `flat_sides` |
| a supplied recut (one added cut in every block) and the non-strict presentation (the two operations at `1` as two stages around an empty block at `mP`) give histories that track their schedule words and have the SAME occurrence list | `recut_sites`, `nonstrict_sites` |
| split at the named junction at `2`: the prefix history and the step-plus-suffix compose; the step's local index `0` is its global index `2` | `split_offset` |
| matching retained readouts do not identify the junctions: the attempted named list of Dynamics10 `ThermalUnshared` has the same readouts, and no actual history has its junctions as occurrences | `unshared_no_history` |

`Strict` is not used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics15.Schedule

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision ASIMath.Dynamics.Readings
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIMath.Dynamics.Schedule ASIMath.Inquiry
open ASIInterp.Dynamics.Thermal ASIInterp.Dynamics.TwoEvent.Thermal ASIInterp.Dynamics.Schedule.Thermal
open ASIInterp.Dynamics.Thermal.Downstream ASIInterp.Dynamics.Schedule.ThermalUnshared

noncomputable section

/-- The joint dynamics and its typed steps. -/
abbrev JD := thermalM.conn.dyn
abbrev JE := thermalM.conn.SEv

/-- The three named occurrences of the schedule. -/
def namedSteps : List (Step ℝ TOp JJ) :=
  [⟨1, MOp.pass jr, pA₁ 1, mP⟩, ⟨1, MOp.shared op, mP, pC₂ 1⟩, ⟨2, MOp.shared op2, pC₂ 2, pE₃ 2⟩]

theorem schedEnd_three : schedEnd 0 (cPair (common cwI cwP)) (jointStages stages) = 3 := by
  rw [SFrame.schedEnd sFrame]
  exact times_in_span.1

/-- **The recovered actual history** of the finite schedule. -/
theorem recovered :
    ∃ h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3),
      Tracks thermalM.conn.key
          (schedWord 0 (cPair (common cwI cwP)) (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) wits)) h ∧
        h.stepList = namedSteps :=
  schedJoin_hist (SFrame.tframe sFrame) schedEnd_three joined

/-- A key channel on joint presents. -/
abbrev kchan : Channels Unit JJ := ⟨fun _ => JKey × JKey, fun _ v => thermalM.conn.key v⟩

/-- **The actual junctions at the witness level**, through the side windows. -/
theorem rec_sides (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3)) (hs : h.stepList = namedSteps) (v : JJ) :
    (h.Eligible (Window.before 0) v ↔ v = pA₁ 1) ∧ (h.Eligible (Window.after 0) v ↔ v = mP) ∧
      (h.Eligible (Window.before 1) v ↔ v = mP) ∧ (h.Eligible (Window.after 1) v ↔ v = pC₂ 1) ∧
      (h.Eligible (Window.before 2) v ↔ v = pC₂ 2) ∧ (h.Eligible (Window.after 2) v ↔ v = pE₃ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · show (∃ st, h.stepList[_]? = some st ∧ _) ↔ _
    rw [hs]
    exact ⟨fun ⟨st, e, hv⟩ => by cases e; exact hv, fun hv => ⟨_, rfl, hv⟩⟩

/-- The timed log, in order: two operations at `1`, one at `2`. -/
theorem rec_ops (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3)) (hs : h.stepList = namedSteps) :
    h.ops = [(1, MOp.pass jr), (1, MOp.shared op), (2, MOp.shared op2)] := by
  rw [← Hist.stepList_stamp, hs]
  rfl

/-- The schedule word contains the middle derived cell `[5/4, 3/2]` of the intervening block. -/
theorem cell_mem :
    OpPiece.seg (5 / 4 : ℝ) (3 / 2) qC₂ ∈
      schedWord 0 (cPair (common cwI cwP)) (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) wits) := by
  rw [derived_cells.1, derived_cells.2]
  simp [schedWord, segOps, constWord, keysOf, evPieces, wits, wt₁, wt₂]

/-- **An interior reading on the nonconstant intervening block**: at `5/4` and at `3/2` the history has exactly one
key reading each, `qC₂ (5/4)` and `qC₂ (3/2)`, and they differ. -/
theorem rec_interior (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3))
    (ht : Tracks thermalM.conn.key
      (schedWord 0 (cPair (common cwI cwP)) (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) wits)) h)
    (hs : h.stepList = namedSteps) (k : JKey × JKey) :
    ((⟨_, _, h⟩ : HistCase JD JE 0 3).Reading kchan ⟨(), Window.at (5 / 4)⟩ k ↔ k = qC₂ (5 / 4)) ∧
      ((⟨_, _, h⟩ : HistCase JD JE 0 3).Reading kchan ⟨(), Window.at (3 / 2)⟩ k ↔ k = qC₂ (3 / 2)) ∧
      qC₂ (5 / 4) ≠ qC₂ (3 / 2) := by
  have hne : schedWord 0 (cPair (common cwI cwP)) (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) wits) ≠ [] :=
    List.ne_nil_of_mem cell_mem
  have hl : HistCase.log [(1, MOp.pass jr), (1, MOp.shared op), (2, MOp.shared op2)]
      (⟨_, _, h⟩ : HistCase JD JE 0 3) := rec_ops h hs
  have exists_at : ∀ t, 5 / 4 ≤ t → t ≤ 3 / 2 →
      (⟨_, _, h⟩ : HistCase JD JE 0 3).Reading kchan ⟨(), Window.at t⟩ (qC₂ t) := fun t h1 h2 => by
    obtain ⟨v, hv, e⟩ := (ht.reads_iff_visits hne t (qC₂ t)).1
      (reads_iff_mem.2 ⟨_, cell_mem, h1, h2, rfl⟩)
    exact ⟨v, hv, e⟩
  have nostep : ∀ t : ℝ, t ≠ 1 → t ≠ 2 → ∀ e ∈ ([((1 : ℝ), MOp.pass jr), (1, MOp.shared op), (2, MOp.shared op2)] : List (ℝ × TOp)),
      e.1 ≠ t := fun t h1 h2 e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact fun e => h1 e.symm
    · exact fun e => h1 e.symm
    · exact fun e => h2 e.symm
  have uniq := fun t (h1 : t ≠ 1) (h2 : t ≠ 2) {r r' : JKey × JKey}
      (hr : (⟨_, _, h⟩ : HistCase JD JE 0 3).Reading kchan ⟨(), Window.at t⟩ r)
      (hr' : (⟨_, _, h⟩ : HistCase JD JE 0 3).Reading kchan ⟨(), Window.at t⟩ r') =>
    HistCase.reading_unique_of_log kchan hl (nostep t h1 h2) () hr hr'
  obtain ⟨-, -, -, hneq⟩ := mid_profile_nonconstant
  refine ⟨⟨fun hr => uniq _ (by norm_num) (by norm_num) hr (exists_at _ le_rfl (by norm_num)),
      fun e => e ▸ exists_at _ le_rfl (by norm_num)⟩,
    ⟨fun hr => uniq _ (by norm_num) (by norm_num) hr (exists_at _ (by norm_num) le_rfl),
      fun e => e ▸ exists_at _ (by norm_num) le_rfl⟩, hneq⟩

/-! ## Through the receiver and the regroup map -/

/-- The output: the initiator junction temperature. -/
def outI : JKey × JKey → ℝ := fun k => k.1.T

/-- The schedule pair as initiator of the ideal receiver. -/
abbrev outerT := recvNest thermalM.conn thermalM.conn.key outI recv

/-- The receiver completion over a joint present on offset `δ`. -/
def over (δ : ℝ) (v : JJ) : JJ × Receiver := (v, rcv δ (outI (thermalM.conn.key v)))

/-- **The occurrence list through the receiver**: the same order and times, every named junction completed by the
receiver on the offset `δ`. -/
theorem lifted_sides (δ : ℝ) (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3)) (hs : h.stepList = namedSteps) :
    ((recvLift (S := thermalM.conn) thermalM.conn.key outI recvTotal δ).hist h).stepList =
      [⟨1, MOp.pass jr, over δ (pA₁ 1), over δ mP⟩, ⟨1, MOp.shared op, over δ mP, over δ (pC₂ 1)⟩,
        ⟨2, MOp.shared op2, over δ (pC₂ 2), over δ (pE₃ 2)⟩] := by
  rw [lift_stepList, hs]
  rfl

/-- An indication channel on outer presents. -/
abbrev ichan : Channels Unit (JJ × Receiver) := ⟨fun _ => ℝ, fun _ X => X.2.ind⟩

/-- **The interior indication through the receiver**: at `5/4` and at `3/2` exactly one indication each,
`(qC₂ t).1.T + δ`. -/
theorem lifted_interior (δ : ℝ) (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3))
    (ht : Tracks thermalM.conn.key
      (schedWord 0 (cPair (common cwI cwP)) (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) wits)) h)
    (hs : h.stepList = namedSteps) (r : ℝ) :
    (((recvLift (S := thermalM.conn) thermalM.conn.key outI recvTotal δ).case
        (⟨_, _, h⟩ : HistCase JD JE 0 3)).Reading ichan ⟨(), Window.at (5 / 4)⟩ r ↔ r = (qC₂ (5 / 4)).1.T + δ) ∧
      (((recvLift (S := thermalM.conn) thermalM.conn.key outI recvTotal δ).case
        (⟨_, _, h⟩ : HistCase JD JE 0 3)).Reading ichan ⟨(), Window.at (3 / 2)⟩ r ↔ r = (qC₂ (3 / 2)).1.T + δ) := by
  have R := fun t => (recvLift (S := thermalM.conn) thermalM.conn.key outI recvTotal δ).reading_case
    kchan ichan () () (fun k => outI k + δ) (fun _ => rfl) (⟨_, _, h⟩ : HistCase JD JE 0 3) (Window.at t) r
  have i1 := fun k => (rec_interior h ht hs k).1
  have i2 := fun k => (rec_interior h ht hs k).2.1
  refine ⟨(R _).trans ⟨?_, ?_⟩, (R _).trans ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, rfl⟩
    rw [(i1 k).1 hk]
    rfl
  · rintro rfl
    exact ⟨_, (i1 _).2 rfl, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    rw [(i2 k).1 hk]
    rfl
  · rintro rfl
    exact ⟨_, (i2 _).2 rfl, rfl⟩

/-- **The named sites through the regroup map**: the lifted history read in the flat three-part account
(`recvFlat`, at the native key `recvNest_conn`) has the same occurrences with the presents re-bracketed. -/
theorem flat_sides (δ : ℝ) (h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3)) (hs : h.stepList = namedSteps) :
    ((recvFlat thermalM.conn outI recv).toFlatMap.hist
        ((recvLift (S := thermalM.conn) thermalM.conn.key outI recvTotal δ).hist h)).stepList =
      [⟨1, MOp.pass jr, assoc3 (over δ (pA₁ 1)), assoc3 (over δ mP)⟩,
        ⟨1, MOp.shared op, assoc3 (over δ mP), assoc3 (over δ (pC₂ 1))⟩,
        ⟨2, MOp.shared op2, assoc3 (over δ (pC₂ 2)), assoc3 (over δ (pE₃ 2))⟩] := by
  have e := Flat3.toFlat_stepList (recvFlat thermalM.conn outI recv)
    ((recvLift (S := thermalM.conn) thermalM.conn.key outI recvTotal δ).hist h)
  exact e.trans ((congrArg (List.map (Step.map assoc3)) (lifted_sides δ h hs)).trans rfl)

/-! ## Recut, non-strict presentation, split -/

/-- **A supplied recut keeps the named sites**: the recut schedule (one added cut in every block) has an actual
history that tracks the recut schedule word and has the same occurrence list. -/
theorem recut_sites :
    ∃ h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3),
      Tracks thermalM.conn.key (schedWord 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages
        (keysOf thermalM.conn.key (pA₁ 1) wits)) h ∧ h.stepList = namedSteps :=
  schedJoin_hist (D := JD) (Ev := JE) (π := thermalM.conn.key)
    (w := constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) (sts := recutStages) (c := 3) ⟨rfl, rfl, trivial⟩ rfl
    recut_keeps.1

/-- **The non-strict presentation**: the two operations at `1` as two stages at one time around an empty block at
`mP` (`¬ Strict`).  An actual history tracking that presentation's word, with the same occurrence list. -/
theorem nonstrict_sites :
    ¬ Strict stagesSplit ∧ ∃ h : Hist JD JE 0 3 (pA₁ 0) (pE₃ 3),
      Tracks thermalM.conn.key (schedWord 0 (cPair (common cwI cwP)) (jointStages stagesSplit)
        (keysOf thermalM.conn.key (pA₁ 1) [⟨[mP], mP⟩, ⟨[pC₂ 1], pC₂ 2⟩, wt₂])) h ∧ h.stepList = namedSteps := by
  refine ⟨sFrameSplit.2, ?_⟩
  have hc : schedEnd 0 (cPair (common cwI cwP)) (jointStages stagesSplit) = 3 := by
    rw [SFrame.schedEnd sFrameSplit.1]
    exact times_in_span.1
  exact schedJoin_hist (SFrame.tframe sFrameSplit.1) hc split_ops_at_one_parts.1

/-- **Split at the named junction at `2`, with the local index offset**: an actual history of the prefix to the
actual `pC₂ 2` (two occurrences), the named step at `2` in front of an actual history of the third block, and
their composite.  The step is occurrence `0` of the second part and occurrence `2` of the composite. -/
theorem split_offset :
    ∃ (h₁ : Hist JD JE 0 2 (pA₁ 0) (pC₂ 2)) (h₂ : Hist JD JE 2 3 (pC₂ 2) (pE₃ 3)),
      h₁.stepList.length = 2 ∧ (h₂.Eligible (Window.before 0) (pC₂ 2) ∧ h₂.Eligible (Window.after 0) (pE₃ 2)) ∧
        (∀ v, (h₁.append h₂).Eligible (Window.before 2) v ↔ h₂.Eligible (Window.before 0) v) ∧
        (∀ v, (h₁.append h₂).Eligible (Window.after 2) v ↔ h₂.Eligible (Window.after 0) v) ∧
        (h₁.append h₂).stepList = namedSteps := by
  obtain ⟨hP, hE, hS⟩ := (sched_split_assembled (S := thermalM.conn) (sts₁ := [st₁]) (st := st₂) (sts₂ := [])
    (wts₁ := [wt₁]) (wt := wt₂) (wts₂ := []) rfl).1 joined
  have hT : TFrame 0 (cPair (common cwI cwP)) (jointStages [st₁]) := ⟨(SFrame.tframe sFrame).1, trivial⟩
  have hc : schedEnd 0 (cPair (common cwI cwP)) (jointStages [st₁]) = 2 := by
    show endT 1 (cPair (common cvI cvP)) = 2
    have e := congrArg (fun l : List (GStage (JKey × JKey) TOp) => l.head?.map GStage.word) derived_cells.2
    have e' : cPair (common cvI cvP) = constWord qC₂ [5 / 4, 3 / 2, 2] := Option.some.inj e
    rw [e']
    rfl
  obtain ⟨h₁', -, s₁'⟩ := schedJoin_hist hT hc hP
  let h₁ : Hist JD JE 0 2 (pA₁ 0) (pC₂ 2) := h₁'
  have s₁ : h₁.stepList = [⟨1, MOp.pass jr, pA₁ 1, mP⟩, ⟨1, MOp.shared op, mP, pC₂ 1⟩] := s₁'
  have hc3 : endT 2 (cPair (common cxI cxP)) = 3 := by
    rw [tCommon_3]
    rfl
  obtain ⟨h₃, -, hs₃⟩ := block_hist (D := JD) (Ev := JE) (π := thermalM.conn.key) hc3 hS
  let h₂ : Hist JD JE 2 3 (pC₂ 2) (pE₃ 3) := Hist.evt (MOp.shared op2) hE.1 h₃
  refine ⟨h₁, h₂, ?_, ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [s₁]
    rfl
  · intro v
    have e := eligible_before_append h₁ h₂ 0 v
    rw [s₁] at e
    exact e
  · intro v
    have e := eligible_after_append h₁ h₂ 0 v
    rw [s₁] at e
    exact e
  · rw [append_stepList, s₁]
    show _ ++ (⟨2, MOp.shared op2, pC₂ 2, pE₃ 2⟩ :: h₃.stepList) = namedSteps
    rw [hs₃]
    rfl

/-! ## Matching readouts do not identify junctions -/

/-- **The unshared-junction witness.**  Dynamics10's attempted named list `witsU` records exactly the readouts of
the true one (`same_readouts`), yet no actual history of the pair has its junction steps as occurrences: its step at
`2` would go from the actual `pC₂ 2` to `zU`, which is no typed step (`no_typed_step`). -/
theorem unshared_no_history :
    keysOf thermalM.conn.key (pA₁ 1) witsU = keysOf thermalM.conn.key (pA₁ 1) wits ∧
      ∀ {a c : ℝ} {x y : JJ} (h : Hist JD JE a c x y),
        h.stepList ≠ schedSteps (pA₁ 1) (jointStages stages) witsU := by
  refine ⟨same_readouts, fun h hs => ?_⟩
  have hm : (⟨2, MOp.shared op2, pC₂ 2, zU⟩ : Step ℝ TOp JJ) ∈ h.stepList := by
    rw [hs]
    exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  exact no_typed_step _ (Hist.stepList_ev h hm)

end

end ASIInterp.Dynamics15.Schedule
