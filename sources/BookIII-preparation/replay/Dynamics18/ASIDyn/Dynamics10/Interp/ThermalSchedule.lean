import ASIDyn.Dynamics06.Interp.ThermalTwoEvent
import ASIDyn.Dynamics10.Math.Assemble

/-!
# ASIDyn.Dynamics10.Interp.ThermalSchedule — three cut blocks, two scheduled times, three typed events

STATUS: Private candidate of the isolated ASI extension (Dynamics10; not accepted, not promoted; Cascade
unchanged).  An interpretation: a test of `ASIDyn.Dynamics10.Math.*` on the declared thermal junction
pair of Dynamics01 with the passive-side edits of Dynamics03 (`thermalM`).  Not a thermal theory.  Every
law used is an inherited example premise (quasi-static balance, installed positive conductances,
reference in the installed range, bearer constant on a segment, no continuity or rate condition; the
re-split guard "positive prescribed branches with the installed total").
Declarations are in the namespace `ASIInterp.Dynamics.Schedule.Thermal`.

## The history

* On `[0, 1]`: Dynamics01's joint segment `pA₁` (initiator branches `(1)`, passive branches `(1, 3)`,
  hot-side reference `6 + 6t`).  Component cuts: initiator `1/3`, passive `1/2`.
* At `t = 1`, two zero-span events in the supplied order: the passive-alone re-split
  `jr = resplit [3, 1]`, then the shared `op = addCold 1`, through the named intermediate `mP`.
* On `[1, 2]` — the intervening block: Dynamics03's joint segment `pC₂` (initiator branches `(1, 1)`,
  passive branches `(3, 1)`, hot-side reference `9 + 3t`).  Component cuts: initiator `3/2`, passive
  `5/4`.  Its retained profile is not constant on the block or on its middle derived cell.
* At `t = 2`, one event: the shared `op2 = addCold 2`.
* On `[2, 3]`: the joint segment `pE₃` (initiator branches `(2, 1, 1)`, passive branches `(3, 1)`,
  hot-side reference `5 + 5t`).  Component cuts: initiator `7/3`, passive `5/2`.

The named presents: start `pA₁ 0`; end of the first block `pA₁ 1`; after the two operations at `1`:
`mP`, `pC₂ 1`; end of the intervening block `pC₂ 2`; after the operation at `2`: `pE₃ 2`; end `pE₃ 3`.

## What is checked

* `sFrame`, `strict`, `times_in_span`, `cuts_differ3`, `ops_differ`, `mid_profile_nonconstant`: the
  schedule's hypotheses and the discriminating features (two distinct times, differently cut components
  on every block, three distinct typed operations, a nonconstant retained profile on the intervening
  block).
* `sData`, `sParts`, `joined`, `recovered`, `joined_iff`: the component data at the named presents, the
  assembled joint history through them, the inverse projection, and the equivalence for ANY presents.
* `word`, `events`, `ops`, `chain`, `run`, `derived_cells`: the labelled word, its three events with
  stamps `1, 1, 2`, the time chain and the run over `[0, 3]`.
* `recut_joint`, `recut_keeps`, `recut_component`: added cuts at `3/4`, `7/4`, `11/4` of the derived
  blocks, and an added cut of one component presentation of the intervening block, keep every named
  junction, including `mP` between the two operations at `1`.
* `split_at_two`, `prefix_is_joinI`, `compose_at_two`, `split_ops_at_one`, `split_ops_at_one_parts`: the
  history split at the named junction at `t = 2` is Dynamics06's two-event history, the named step and
  the third block; composing them gives the same history; the two operations at `1` are two
  single-operation stages around an empty block at `mP`, on a generic schedule, on the derived cells and
  on component data.  `joinI_from_finite`, `word_has_parts`: the two-event instance and the existential
  corollary of the finite theorem, on the model.
* `fits`, `replay_xB`: Dynamics01's replay read on the schedule, from the distinct same-key start `xB`:
  the replay has its own junction presents with the witnessed readouts.
* `stagesE`, `joinedE`, `endpoint_event`: one more event (the re-split back to `(1, 3)`) at the END of the
  overall interval `t = 3`, with an empty final block.
* `sFrameS`, `joinedS`, `start_event`: the same stages after an empty FIRST block: events at the start
  of the overall interval `[1, 3]`.

Scope.  One model, concrete numbers.  One profile function per component and block.  Exchange is not
exercised here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Schedule.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIMath.Dynamics.Schedule
open ASIInterp.Dynamics.Thermal ASIInterp.Dynamics.TwoEvent.Thermal

noncomputable section

/-- The typed operations of the mixed thermal pair. -/
abbrev TOp : Type := MOp JOp JOp PEd

/-- A joint present of the pair. -/
abbrev JJ : Type := Junction × Junction

/-! ## The event at `t = 2` and the third block -/

/-- The second shared operation: one more cold branch, of conductance `2`, on the initiator. -/
def op2 : JOp := JOp.addCold 2

/-- The initiator's bearer after both shared operations: branches `(2, 1, 1)`. -/
def βi3 : Bearer := (βi.add 1).add 2

theorem βi3_inst : βi3.Inst := Bearer.add_inst (by norm_num) βi'_inst

theorem βi3_G : βi3.G = 4 := by
  show ((βi.add 1).add 2).G = 4
  rw [Bearer.add_G, βi'_G]
  norm_num

theorem Ti3 (r : ℝ) : (solve βi3 r).T = r / 5 := by
  rw [solve_T, βi3_G]
  show (1 : ℝ) * r / (1 + 4) = r / 5
  norm_num

/-- The hot-side reference on `[2, 3]`. -/
def h₃ : ℝ → ℝ := fun t => 5 + 5 * t

/-- The joint segment on `[2, 3]`. -/
def pE₃ : ℝ → JJ := pairSeg βi3 βC h₃

theorem pE₃_adm : thermalM.conn.dyn.L.Adm 2 3 pE₃ := by
  show thermal.conn.dyn.L.Adm 2 3 (pairSeg βi3 βC h₃)
  exact pairSeg_adm βi3_inst βC_inst h₃
    (fun t h1 h2 => by
      have e : h₃ t = 5 + 5 * t := rfl
      show (0 : ℝ) ≤ h₃ t ∧ h₃ t ≤ 100
      rw [e]
      constructor <;> linarith)
    (fun t h1 h2 => by
      have e : (solve βi3 (h₃ t)).T = (5 + 5 * t) / 5 := by
        rw [Ti3]
        rfl
      show (0 : ℝ) ≤ (solve βi3 (h₃ t)).T ∧ (solve βi3 (h₃ t)).T ≤ 100
      rw [e]
      constructor <;> linarith)

/-- The actual end of the intervening block. -/
theorem pC₂_two : pC₂ 2 = (solve (βi.add 1) 15, solve βC 5) := by
  have e1 : h₂ 2 = 15 := by norm_num [h₂]
  have e2 : (15 : ℝ) / 3 = 5 := by norm_num
  show (solve (βi.add 1) (h₂ 2), solve βC (solve (βi.add 1) (h₂ 2)).T) =
    (solve (βi.add 1) 15, solve βC 5)
  rw [e1, Ti', e2]

/-- The actual start of the third block. -/
theorem pE₃_two : pE₃ 2 = (solve βi3 15, solve βC 3) := by
  have e1 : h₃ 2 = 15 := by norm_num [h₃]
  have e2 : (15 : ℝ) / 5 = 3 := by norm_num
  show (solve βi3 (h₃ 2), solve βC (solve βi3 (h₃ 2)).T) = (solve βi3 15, solve βC 3)
  rw [e1, Ti3, e2]

/-- The actual end of the history. -/
theorem pE₃_three : pE₃ 3 = (solve βi3 20, solve βC 4) := by
  have e1 : h₃ 3 = 20 := by norm_num [h₃]
  have e2 : (20 : ℝ) / 5 = 4 := by norm_num
  show (solve βi3 (h₃ 3), solve βC (solve βi3 (h₃ 3)).T) = (solve βi3 20, solve βC 4)
  rw [e1, Ti3, e2]

/-- The joint present at the end of the intervening block is formed. -/
theorem y2_formed : thermalM.conn.Φ (solve (βi.add 1) 15, solve βC 5) :=
  pair_formed βi'_inst βC_inst (by show (0 : ℝ) ≤ 15; norm_num) (by show (15 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 5; norm_num) (by show (5 : ℝ) ≤ 100; norm_num)
    (by rw [Ti']; norm_num)

/-- The initiator's temperature after the second shared operation, at reference `15`. -/
theorem T_after_two : (solve βi3 15).T = 3 := by
  rw [Ti3]
  norm_num

/-- **The typed step scheduled at `t = 2`, at the actual presents**: the shared `addCold 2` from the
actual end `pC₂ 2` of the intervening block to the actual start `pE₃ 2` of the third block.  (The step
relation is timeless; the time is carried by the schedule and by `chain`.)  The initiator re-forms
on `(2, 1, 1)` at its kept reference `15` (temperature `5 → 3`); the passive junction re-forms on its own
`(3, 1)` bearer at the new reference `3`. -/
theorem shared_at_two : thermalM.conn.SEv (MOp.shared op2) (pC₂ 2) (pE₃ 2) := by
  rw [pC₂_two, pE₃_two]
  have h : thermal.conn.SEv (JOp.addCold 2) (solve (βi.add 1) 15, solve βC 5)
      (solve βi3 15, solve βC (solve βi3 15).T) :=
    sev_addCold (g := 2) (by norm_num) y2_formed
      (by show (0 : ℝ) ≤ (solve βi3 15).T; rw [T_after_two]; norm_num)
      (by show (solve βi3 15).T ≤ (100 : ℝ); rw [T_after_two]; norm_num)
  rw [T_after_two] at h
  exact h

/-! ## The component presentations of the third block -/

/-- The initiator's behaviour on `[2, 3]`. -/
def gI₃ : ℝ → Junction := fun t => (pE₃ t).1

/-- The passive junction's behaviour on `[2, 3]`. -/
def gP₃ : ℝ → Junction := fun t => (pE₃ t).2

/-- The initiator's word on `[2, 3]`: cuts `7/3`, `3`. -/
def cxI : SegWord JKey := constWord (fun t => (gI₃ t).key) [7 / 3, 3]

/-- The passive word on `[2, 3]`: cuts `5/2`, `3`. -/
def cxP : SegWord JKey := constWord (fun t => (gP₃ t).key) [5 / 2, 3]

theorem asc_cxI : AscL (2 : ℝ) [7 / 3, 3] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_cxP : AscL (2 : ℝ) [5 / 2, 3] := ⟨by norm_num, by norm_num, trivial⟩

theorem gI₃_adm : initDyn.L.Adm 2 3 gI₃ := pE₃_adm.1

theorem gP₃_adm : passEdDyn.L.Adm 2 3 gP₃ := pE₃_adm.2.1

theorem real_I₃ : Realizes initDyn Junction.key (pieces 2 cxI) (pE₃ 2).1 (pE₃ 3).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := gI₃) gI₃_adm asc_cxI rfl).1

theorem real_P₃ : Realizes passEdDyn Junction.key (pieces 2 cxP) (pE₃ 2).2 (pE₃ 3).2 :=
  (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := gP₃) gP₃_adm asc_cxP rfl).1

/-- The connector premise on `[2, 3]`, separately. -/
theorem tCompat_3 : PCompat thermalM.conn.C 2 cxI cxP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passEdDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := gI₃) gI₃_adm (le_refl 2) asc_cxI rfl)
    (segment_carries (D := passEdDyn) (π := Junction.key) (p := gP₃) gP₃_adm (le_refl 2) asc_cxP rfl)
    (fun t h1 h2 => pE₃_adm.2.2 t h1 h2)

/-- The retained joint profile on `[2, 3]`. -/
def qE₃ : ℝ → JKey × JKey := fun t => thermalM.conn.key (pE₃ t)

/-- On `[2, 3]` the derived cells end at `7/3`, `5/2`, `3`. -/
theorem tCommon_3 : cPair (common cxI cxP) = constWord qE₃ [7 / 3, 5 / 2, 3] :=
  ASIInterp.Dynamics.EventAssembly.Thermal.common_lt_cuts _ _ (by norm_num) (by norm_num)

/-! ## The schedule, its named presents and its hypotheses -/

/-- The first stage: at `1`, the re-split and then `addCold 1`; then the intervening block. -/
def st₁ : Stage JKey JKey TOp := ⟨1, [MOp.pass jr, MOp.shared op], cvI, cvP⟩

/-- The second stage: at `2`, `addCold 2`; then the third block. -/
def st₂ : Stage JKey JKey TOp := ⟨2, [MOp.shared op2], cxI, cxP⟩

/-- **The schedule**: two stages after the first block `cwI`, `cwP` on `[0, 1]`. -/
def stages : List (Stage JKey JKey TOp) := [st₁, st₂]

/-- The named presents of the first stage: `mP` between the two operations, `pC₂ 1` after them, and the
end `pC₂ 2` of the intervening block. -/
def wt₁ : StageWit JJ := ⟨[mP, pC₂ 1], pC₂ 2⟩

/-- The named presents of the second stage: `pE₃ 2` after the operation and the end `pE₃ 3`. -/
def wt₂ : StageWit JJ := ⟨[pE₃ 2], pE₃ 3⟩

/-- **The named presents of the history** after the first block. -/
def wits : List (StageWit JJ) := [wt₁, wt₂]

/-- **The cut hypotheses**: the three blocks run over `[0, 1]`, `[1, 2]`, `[2, 3]`; every stage has an
operation. -/
theorem sFrame : SFrame 0 cwI cwP stages :=
  ⟨asc_cwI, asc_cwP, rfl, rfl, List.cons_ne_nil _ _, asc_cvI, asc_cvP, rfl, rfl,
    List.cons_ne_nil _ _, asc_cxI, asc_cxP, rfl⟩

/-- **Two distinct scheduled times**, strictly increasing. -/
theorem strict : Strict stages := ⟨by show (1 : ℝ) < 2; norm_num, trivial⟩

/-- The scheduled times `1`, `2` lie in the overall interval `[0, 3]`, strictly inside it, and the
intervening block has positive span. -/
theorem times_in_span : cEnd 0 cwI stages = 3 ∧ (0 : ℝ) < st₁.time ∧ st₁.time < st₂.time ∧
    st₂.time < 3 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (0 : ℝ) < 1
    norm_num
  · show (1 : ℝ) < 2
    norm_num
  · show (2 : ℝ) < 3
    norm_num

/-- **The component cuts differ on the third block too**: no interior cut is shared.  (The first two
blocks: Dynamics06 `cuts_differ2`.) -/
theorem cuts_differ3 :
    (7 / 3 : ℝ) ∈ cuts cxI ∧ (7 / 3 : ℝ) ∉ cuts cxP ∧ (5 / 2 : ℝ) ∈ cuts cxP ∧
      (5 / 2 : ℝ) ∉ cuts cxI := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [cxI, cxP, cuts, constWord]

/-- **Three distinct typed operations**: a passive-alone edit and two shared operations with different
operands. -/
theorem ops_differ :
    (MOp.pass jr : TOp) ≠ MOp.shared op ∧ (MOp.shared op : TOp) ≠ MOp.shared op2 ∧
      (MOp.pass jr : TOp) ≠ MOp.shared op2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    have h' : JOp.addCold 1 = JOp.addCold 2 := MOp.shared.inj h
    have h'' : (1 : ℝ) = 2 := JOp.addCold.inj h'
    norm_num at h''
  · intro h
    cases h

/-- **The retained profile of the intervening block is not constant**: on the middle derived cell
`[5/4, 3/2]` of `[1, 2]` the initiator temperature at the two ends differs (`17/4` and `9/2`). -/
theorem mid_profile_nonconstant :
    Cell 1 (cPair (common cvI cvP)) (5 / 4) (3 / 2) qC₂ ∧
      (qC₂ (5 / 4)).1.T = 17 / 4 ∧ (qC₂ (3 / 2)).1.T = 9 / 2 ∧ qC₂ (5 / 4) ≠ qC₂ (3 / 2) := by
  have e1 : (qC₂ (5 / 4)).1.T = 17 / 4 := by
    rw [resplit_is_key_stutter, qA₂_T1]
    norm_num
  have e2 : (qC₂ (3 / 2)).1.T = 9 / 2 := by
    rw [resplit_is_key_stutter, qA₂_T1]
    norm_num
  refine ⟨?_, e1, e2, fun h => ?_⟩
  · rw [tCommon_post]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h' : (qC₂ (5 / 4)).1.T = (qC₂ (3 / 2)).1.T := by rw [h]
    rw [e1, e2] at h'
    norm_num at h'

/-! ## The component data, assembly and recovery -/

/-- **The component data at the named presents.**  Each component realizes its own word on each of the
three blocks between its parts of that block's two presents; the connector premise holds on each block
separately; both typed steps at `1` pass through the one `mP`; the typed step at `2` is from the actual
`pC₂ 2` to the actual `pE₃ 2`. -/
theorem sData : SData thermalM.conn 0 cwI cwP stages (pA₁ 0) (pA₁ 1) wits :=
  ⟨⟨real_I₁, real_P₁, tCompat_pre⟩, ⟨posI.ev₁, posI.ev₂, trivial⟩,
    ⟨real_I₂, real_P₂, tCompat_post⟩, ⟨shared_at_two, trivial⟩, real_I₃, real_P₃, tCompat_3⟩

/-- The component data with the connected start. -/
theorem sParts : SParts thermalM.conn 0 cwI cwP stages (pA₁ 0) (pA₁ 1) wits :=
  ⟨pA₁_adm.2.2 0 (le_refl 0) zero_le_one, sData⟩

/-- **The assembled joint history** on the derived common cells, through the named presents. -/
theorem joined :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
      (jointStages stages) (pA₁ 0) (pA₁ 1) wits :=
  sched_assemble thermalM.conn sFrame sParts.1 sParts.2

/-- **The inverse projection** applied to the assembled history gives back the component data at the
same presents. -/
theorem recovered : SParts thermalM.conn 0 cwI cwP stages (pA₁ 0) (pA₁ 1) wits :=
  sched_recover thermalM.conn sFrame joined

/-- **Assembly and recovery for any presents** on this schedule. -/
theorem joined_iff {X Y : JJ} {ws : List (StageWit JJ)} :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages stages) X Y ws ↔ SParts thermalM.conn 0 cwI cwP stages X Y ws :=
  sched_assemble_iff sFrame

/-- The derived cells of the three blocks: `1/3, 1/2, 1`; `5/4, 3/2, 2`; `7/3, 5/2, 3`. -/
theorem derived_cells :
    cPair (common cwI cwP) = constWord qA₁ [1 / 3, 1 / 2, 1] ∧
      jointStages stages =
        [⟨1, [MOp.pass jr, MOp.shared op], constWord qC₂ [5 / 4, 3 / 2, 2]⟩,
          ⟨2, [MOp.shared op2], constWord qE₃ [7 / 3, 5 / 2, 3]⟩] := by
  refine ⟨tCommon_pre, ?_⟩
  show [(⟨1, [MOp.pass jr, MOp.shared op], cPair (common cvI cvP)⟩ : GStage (JKey × JKey) TOp),
      ⟨2, [MOp.shared op2], cPair (common cxI cxP)⟩] = _
  rw [tCommon_post, tCommon_3]

/-! ## The labelled word, the time chain and the run -/

/-- **The labelled word** on the derived cells, with the readouts of the actual junction presents,
between the actual endpoints. -/
theorem word :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) wits)) (pA₁ 0) (pE₃ 3) :=
  sched_word sFrame sParts

/-- **The three events of the word**, in order: stamped `1`, the re-split with the readouts of `pA₁ 1`
and `mP`; stamped `1`, `addCold 1` with the readouts of `mP` and `pC₂ 1`; stamped `2`, `addCold 2` with
the readouts of `pC₂ 2` and `pE₃ 2`.  (Syntax of the word; the time statement is `chain`.) -/
theorem events :
    evtsOf (schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) wits)) =
      [(1, MOp.pass jr, thermalM.conn.key (pA₁ 1), thermalM.conn.key mP),
        (1, MOp.shared op, thermalM.conn.key mP, thermalM.conn.key (pC₂ 1)),
        (2, MOp.shared op2, thermalM.conn.key (pC₂ 2), thermalM.conn.key (pE₃ 2))] := by
  rw [sched_events]
  rfl

/-- The typed operations with their scheduled times, in order. -/
theorem ops :
    opsOf (schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) wits)) =
      [(1, MOp.pass jr), (1, MOp.shared op), (2, MOp.shared op2)] :=
  (sched_ops sFrame sParts).trans rfl

/-- **The time chain** of the word: from `0` to `3`, two event pieces at `1` and one at `2`. -/
theorem chain :
    KChain 0
      ((schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) wits)).map OpPiece.forget) 3 :=
  sched_chain sFrame rfl

/-- **The timed joint run** over `[0, 3]` between the overall endpoint presents. -/
theorem run : Run thermalM.conn.dyn 0 3 (pA₁ 0) (pE₃ 3) :=
  sched_run sFrame sParts

/-! ## Added cuts -/

/-- A further cut at `11/4` of the third derived block (a cut of neither component). -/
theorem cut3 : Refines 2 (constWord qE₃ [7 / 3, 5 / 2, 11 / 4, 3]) (cPair (common cxI cxP)) := by
  rw [tCommon_3]
  show Refines 2 [((7 / 3 : ℝ), qE₃), ((5 / 2 : ℝ), qE₃), ((11 / 4 : ℝ), qE₃), ((3 : ℝ), qE₃)]
    [((7 / 3 : ℝ), qE₃), ((5 / 2 : ℝ), qE₃), ((3 : ℝ), qE₃)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.last (fun _ _ _ => rfl)
    (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
      (Refines.last (fun _ _ _ => rfl) (Refines.nil 3))))

/-- The joint schedule with one added cut in every block: `3/4`, `7/4`, `11/4`. -/
def recutStages : List (GStage (JKey × JKey) TOp) :=
  [⟨1, [MOp.pass jr, MOp.shared op], constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]⟩,
    ⟨2, [MOp.shared op2], constWord qE₃ [7 / 3, 5 / 2, 11 / 4, 3]⟩]

theorem recutStages_refines : SRefines recutStages (jointStages stages) :=
  ⟨rfl, rfl, cutPost, rfl, rfl, cut3, trivial⟩

/-- **The recut joint history passes through the same named presents**: `pA₁ 1`; `mP` between the two
operations at `1`; `pC₂ 1`; `pC₂ 2`; `pE₃ 2`; `pE₃ 3`. -/
theorem recut_joint :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
      (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages (pA₁ 0) (pA₁ 1) wits :=
  (schedJoin_recut cutPre recutStages_refines).2 joined

/-- **What the recut keeps**: the named presents; the three events with the readouts of the actual
presents; the time chain to `3`. -/
theorem recut_keeps :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages (pA₁ 0) (pA₁ 1) wits ∧
      evtsOf (schedWord 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages
          (keysOf thermalM.conn.key (pA₁ 1) wits)) =
        [(1, MOp.pass jr, thermalM.conn.key (pA₁ 1), thermalM.conn.key mP),
          (1, MOp.shared op, thermalM.conn.key mP, thermalM.conn.key (pC₂ 1)),
          (2, MOp.shared op2, thermalM.conn.key (pC₂ 2), thermalM.conn.key (pE₃ 2))] ∧
      KChain 0
        ((schedWord 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages
          (keysOf thermalM.conn.key (pA₁ 1) wits)).map OpPiece.forget) 3 := by
  obtain ⟨hJ, hev, hch, -, -⟩ := sched_recut_keeps sFrame cutPre recutStages_refines joined
  exact ⟨hJ, hev.trans rfl, hch⟩

/-- **A recut history is the original component data, for any presents.** -/
theorem recut_iff {X Y : JJ} {ws : List (StageWit JJ)} :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages X Y ws ↔
      SParts thermalM.conn 0 cwI cwP stages X Y ws :=
  sched_recut_iff_parts sFrame cutPre recutStages_refines

/-- The passive word of the intervening block with one more cut, at `7/4`. -/
def cvP' : SegWord JKey := constWord (fun t => (gP₂ t).key) [5 / 4, 7 / 4, 2]

theorem cvP'_refines : Refines 1 cvP' cvP := by
  show Refines 1 [((5 / 4 : ℝ), fun t => (gP₂ t).key), ((7 / 4 : ℝ), fun t => (gP₂ t).key),
      ((2 : ℝ), fun t => (gP₂ t).key)]
    [((5 / 4 : ℝ), fun t => (gP₂ t).key), ((2 : ℝ), fun t => (gP₂ t).key)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
    (Refines.last (fun _ _ _ => rfl) (Refines.nil 2)))

/-- The schedule with the passive presentation of the intervening block recut. -/
def stages' : List (Stage JKey JKey TOp) :=
  [⟨1, [MOp.pass jr, MOp.shared op], cvI, cvP'⟩, st₂]

theorem sFrame' : SFrame 0 cwI cwP stages' :=
  ⟨asc_cwI, asc_cwP, rfl, rfl, List.cons_ne_nil _ _, asc_cvI,
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩, rfl, rfl,
    List.cons_ne_nil _ _, asc_cxI, asc_cxP, rfl⟩

theorem stages'_refines : CRefines stages' stages :=
  ⟨rfl, rfl, refines_refl _ 1, cvP'_refines, rfl, rfl, refines_refl _ 2, refines_refl _ 2, trivial⟩

/-- **Recutting ONE component presentation of the intervening block keeps every named junction**, for
every joined history on this schedule: the cells are derived again, the presents are the same. -/
theorem recut_component {X Y : JJ} {ws : List (StageWit JJ)} :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages stages') X Y ws ↔
      SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages stages) X Y ws :=
  sched_component_recut_iff sFrame sFrame' (refines_refl _ 0) (refines_refl _ 0) stages'_refines

/-- The witnessed history on the newly derived cells, through the same presents. -/
theorem joined' :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
      (jointStages stages') (pA₁ 0) (pA₁ 1) wits :=
  recut_component.2 joined

/-! ## Splitting at a named junction -/

/-- **The history split at the junction at `t = 2`.**  The part before, with its connected start, is
component data on `[0, 2]` ending at the actual `pC₂ 2`; the named typed step is from that same present
to `pE₃ 2`; the part after is the third block's component data from `pE₃ 2`. -/
theorem split_at_two :
    SParts thermalM.conn 0 cwI cwP [st₁] (pA₁ 0) (pA₁ 1) [wt₁] ∧
      EvPath thermalM.conn.SEv (pC₂ 2) [MOp.shared op2] [pE₃ 2] ∧
      SData thermalM.conn 2 cxI cxP [] (pE₃ 2) (pE₃ 3) [] :=
  (sched_split (sts₁ := [st₁]) (st := st₂) (sts₂ := []) (wts₁ := [wt₁]) (wt := wt₂) (wts₂ := [])
    sFrame rfl).1 joined

/-- **The part before the junction is Dynamics06's two-event history**: the same joint history through
the same five presents as `joinI`. -/
theorem prefix_is_joinI :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages [st₁]) (pA₁ 0) (pA₁ 1) [wt₁] ↔
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) mP (pC₂ 1) (pC₂ 2) :=
  schedJoin_two_iff

/-- **Composition at the named junction.**  Dynamics06's assembled two-event history `joinI`, the named
typed step at `2` and the assembled third block compose to the assembled history of the whole schedule,
through the same presents. -/
theorem compose_at_two :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
      (jointStages stages) (pA₁ 0) (pA₁ 1) wits :=
  (sched_split_assembled (sts₁ := [st₁]) (st := st₂) (sts₂ := []) (wts₁ := [wt₁]) (wt := wt₂)
    (wts₂ := []) rfl).2
    ⟨prefix_is_joinI.2 joinI, ⟨shared_at_two, trivial⟩,
      block_assemble thermalM.conn asc_cxI asc_cxP rfl real_I₃ real_P₃ tCompat_3
        shared_at_two.post.2.2⟩

/-- **The two operations at `t = 1` as two stages around an empty block at `mP`**, on a generic joint
schedule written out by hand.  The first stage of the history is the same as: the re-split alone, an
empty block at the named intermediate `mP`, then `addCold 1` alone. -/
theorem split_ops_at_one :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        [⟨1, [MOp.pass jr], []⟩, ⟨1, [MOp.shared op], cPair (common cvI cvP)⟩,
          ⟨2, [MOp.shared op2], cPair (common cxI cxP)⟩] (pA₁ 0) (pA₁ 1)
        [⟨[mP], mP⟩, ⟨[pC₂ 1], pC₂ 2⟩, wt₂] :=
  (schedJoin_split_ops thermalM.conn.labels (t := 1) (os := [MOp.pass jr]) (os' := [MOp.shared op])
    (ns := [mP]) (ns' := [pC₂ 1]) rfl).1 joined

/-- The component schedule with the two operations at `t = 1` as two stages around the EMPTY pair of
component words. -/
def stagesSplit : List (Stage JKey JKey TOp) :=
  [⟨1, [MOp.pass jr], [], []⟩, ⟨1, [MOp.shared op], cvI, cvP⟩, st₂]

/-- It is framed (both parts of the operation list are nonempty) and has two stages at one time. -/
theorem sFrameSplit : SFrame 0 cwI cwP stagesSplit ∧ ¬ Strict stagesSplit :=
  ⟨sframe_split_ops (os := [MOp.pass jr]) (os' := [MOp.shared op]) (List.cons_ne_nil _ _)
    (List.cons_ne_nil _ _) sFrame, fun h => lt_irrefl (1 : ℝ) h.1⟩

/-- **The same splitting on the derived cells and on component data**: the split component schedule
has an assembled history through `mP` (as a stage end) and component data there, with the one-instant
component realizations at `mP`.  Both are obtained from the one-stage history by `split_ops_joint` and
`split_ops_parts`, which are the equivalences. -/
theorem split_ops_at_one_parts :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages stagesSplit) (pA₁ 0) (pA₁ 1) [⟨[mP], mP⟩, ⟨[pC₂ 1], pC₂ 2⟩, wt₂] ∧
      SParts thermalM.conn 0 cwI cwP stagesSplit (pA₁ 0) (pA₁ 1)
        [⟨[mP], mP⟩, ⟨[pC₂ 1], pC₂ 2⟩, wt₂] :=
  ⟨(split_ops_joint (os := [MOp.pass jr]) (os' := [MOp.shared op]) (ns := [mP]) (ns' := [pC₂ 1])
      rfl).1 joined,
    (split_ops_parts (os := [MOp.pass jr]) (os' := [MOp.shared op]) (ns := [mP]) (ns' := [pC₂ 1])
      rfl sFrame sFrameSplit.1).1 sParts⟩

/-- **Dynamics06's two-event history from the finite theorem**: the two-operation instance of the finite
equivalence, applied to Dynamics06's own frame and component data, gives `joinI`'s statement. -/
theorem joinI_from_finite :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) mP (pC₂ 1) (pC₂ 2) :=
  (two_event_iff tFrame).2 ⟨tParts, posI.ev₁, posI.ev₂⟩

/-- **Existential corollary on the model**: a labelled realization of the schedule word with the
recorded readouts, from `pA₁ 0`, has component data at SOME junction presents with those readouts. -/
theorem word_has_parts {U : JJ}
    (h : OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) wits)) (pA₁ 0) U) :
    ∃ (Y : JJ) (ws : List (StageWit JJ)), SParts thermalM.conn 0 cwI cwP stages (pA₁ 0) Y ws ∧
      keysOf thermalM.conn.key Y ws = keysOf thermalM.conn.key (pA₁ 1) wits ∧ finalP Y ws = U :=
  (sched_word_iff sFrame (sched_shape sFrame joined)).1 h

/-! ## Replay from the distinct same-key start -/

/-- Every scheduled operation replays at the joint key (Dynamics01 / Dynamics03 fitting premises). -/
theorem fits : ∀ g ∈ jointStages stages, ∀ o ∈ g.ops,
    OpFitAt thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key o := by
  intro g hg o ho
  have hg' : g ∈ [st₁.joint, st₂.joint] := hg
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg'
  rcases hg' with rfl | rfl
  · have ho' : o ∈ [(MOp.pass jr : TOp), MOp.shared op] := ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
    rcases ho' with rfl | rfl
    · exact thermalM.opFitAt_pass (pEd_pfit jr)
    · exact thermalM.opFitAt_shared (thermalW_opFitAt op)
  · have ho' : o ∈ [(MOp.shared op2 : TOp)] := ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
    rw [ho']
    exact thermalM.opFitAt_shared (thermalW_opFitAt op2)

/-- **Replay of the scheduled history from `xB`** (Dynamics01's distinct start with the joint key of
`pA₁ 0`: initiator split `(1/2, 1/2)`, passive split `(2, 2)`).  The same schedule is joined through the
replay's OWN junction presents; their retained readouts are those of the witnessed presents; the
original component presentations of all three blocks and the typed chains hold at the replay's
presents; the recut blocks are joined through the same presents.  Nothing relates the replay's
presents to the witnessed ones beyond their keys. -/
theorem replay_xB :
    ∃ (Y' : JJ) (ws' : List (StageWit JJ)),
      SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages stages) xB Y' ws' ∧
      keysOf thermalM.conn.key Y' ws' = keysOf thermalM.conn.key (pA₁ 1) wits ∧
      thermalM.conn.key (finalP Y' ws') = thermalM.conn.key (pE₃ 3) ∧
      SParts thermalM.conn 0 cwI cwP stages xB Y' ws' ∧
      SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) recutStages xB Y' ws' := by
  obtain ⟨Y', ws', hJ, hk, hf⟩ :=
    schedJoin_replay thermalM.conn.labels thermalM_segFit (jointStages_ops_ne sFrame.ops_ne) fits
      joined xB_formed xB_key
  exact ⟨Y', ws', hJ, hk, hf, (sched_assemble_iff sFrame).1 hJ,
    (schedJoin_recut cutPre recutStages_refines).2 hJ⟩

/-- The replay's start is a different present from the witnessed start. -/
theorem replay_start_differs : xB ≠ pA₁ 0 := xB_ne

/-! ## An event at the end of the overall interval -/

/-- The re-split back to branches `(1, 3)`. -/
def jr' : PEd := PEd.resplit [1, 3]

/-- The present after the final event: the passive junction on `(1, 3)` again, at reference `4`. -/
def zE : JJ := (solve βi3 20, solve βA 4)

theorem e3_formed : thermalM.conn.Φ (solve βi3 20, solve βC 4) :=
  pair_formed βi3_inst βC_inst (by show (0 : ℝ) ≤ 20; norm_num) (by show (20 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num)
    (by rw [Ti3]; norm_num)

theorem zE_formed : thermalM.conn.Φ zE :=
  pair_formed βi3_inst βA_inst (by show (0 : ℝ) ≤ 20; norm_num) (by show (20 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num)
    (by rw [Ti3]; norm_num)

/-- The typed step scheduled at `t = 3`: the passive-alone re-split from the actual end `pE₃ 3`. -/
theorem resplit_at_three : thermalM.conn.SEv (MOp.pass jr') (pE₃ 3) zE := by
  rw [pE₃_three]
  have hsum : ([1, 3] : List ℝ).sum = (solve βC 4).b.G := by
    show ([1, 3] : List ℝ).sum = βC.G
    rw [βC_G]
    norm_num
  have hpos : ∀ g ∈ ([1, 3] : List ℝ), 0 < g := by
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · norm_num
    · rcases List.mem_cons.1 hg with rfl | hg
      · norm_num
      · simp at hg
  have hrel : PRel jr' (solve βC 4) (solve βA 4) :=
    resplit_intro (cs := [1, 3]) (x := solve βC 4) hpos hsum
      (solve_formed βC_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num))
  exact (thermalM.sev_pass_iff jr' (solve βi3 20, solve βC 4) zE).2 ⟨⟨hrel, rfl⟩, e3_formed, zE_formed⟩

/-- The schedule with a third stage at `t = 3` followed by an EMPTY final block. -/
def stagesE : List (Stage JKey JKey TOp) := stages ++ [⟨3, [MOp.pass jr'], [], []⟩]

/-- Its named presents: the final event's target is both the start and the end of the empty block. -/
def witsE : List (StageWit JJ) := wits ++ [⟨[zE], zE⟩]

theorem sFrameE : SFrame 0 cwI cwP stagesE :=
  ⟨asc_cwI, asc_cwP, rfl, rfl, List.cons_ne_nil _ _, asc_cvI, asc_cvP, rfl, rfl,
    List.cons_ne_nil _ _, asc_cxI, asc_cxP, rfl, rfl, List.cons_ne_nil _ _, trivial, trivial, rfl⟩

/-- **An event at the outer endpoint, via an empty outer block.**  The history with the re-split at
`t = 3` is assembled through `zE`, from the component data of the three blocks, the named step, and the
one-instant component realizations at `zE`. -/
theorem joinedE :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
      (jointStages stagesE) (pA₁ 0) (pA₁ 1) witsE :=
  sched_split_compose (sts₁ := stages) (st := ⟨3, [MOp.pass jr'], [], []⟩) (sts₂ := [])
    (wts₁ := wits) (wt := ⟨[zE], zE⟩) (wts₂ := []) sFrameE rfl sParts
    ⟨resplit_at_three, trivial⟩
    ⟨⟨rfl, zE_formed.1⟩, ⟨rfl, zE_formed.2.1⟩, fun h _ => False.elim h⟩

/-- The final event stands at the end of the overall interval, and the run still spans `[0, 3]`. -/
theorem endpoint_event :
    cEnd 0 cwI stagesE = 3 ∧ Run thermalM.conn.dyn 0 3 (pA₁ 0) zE :=
  ⟨rfl, sched_run sFrameE ((sched_assemble_iff sFrameE).1 joinedE)⟩

/-! ## Events at the start of the overall interval -/

/-- The same stages read from `t = 1` after an EMPTY first block. -/
theorem sFrameS : SFrame 1 ([] : SegWord JKey) ([] : SegWord JKey) stages :=
  ⟨trivial, trivial, rfl, rfl, List.cons_ne_nil _ _, asc_cvI, asc_cvP, rfl, rfl,
    List.cons_ne_nil _ _, asc_cxI, asc_cxP, rfl⟩

/-- **Events at the START of the overall interval, via an empty first block.**  The history over
`[1, 3]` whose first two events stand at its start `t = 1`: the first block is the one-instant block at
the connected present `pA₁ 1`. -/
theorem joinedS :
    SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 1
      (cPair (common ([] : SegWord JKey) ([] : SegWord JKey))) (jointStages stages) (pA₁ 1) (pA₁ 1)
      wits :=
  sched_assemble thermalM.conn sFrameS posI.ev₁.pre.2.2
    ⟨⟨⟨rfl, posI.ev₁.pre.1⟩, ⟨rfl, posI.ev₁.pre.2.1⟩, fun h _ => False.elim h⟩, sData.2⟩

/-- The first stage stands at the start of the overall interval `[1, 3]`, and the run spans it. -/
theorem start_event :
    st₁.time = 1 ∧ cEnd 1 ([] : SegWord JKey) stages = 3 ∧
      Run thermalM.conn.dyn 1 3 (pA₁ 1) (pE₃ 3) :=
  ⟨rfl, rfl, sched_run sFrameS ((sched_assemble_iff sFrameS).1 joinedS)⟩

end

end ASIInterp.Dynamics.Schedule.Thermal
