import ASIDyn.Dynamics03.Interp.ThermalExchange
import ASIDyn.Dynamics04.Interp.ThermalEvent
import ASIDyn.Dynamics06.Math.Replay

/-!
# ASIDyn.Dynamics06.Interp.ThermalTwoEvent — a re-split and a shared `addCold 1` at one instant, between cut blocks

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  An interpretation: a test of `ASIDyn.Dynamics06.Math.*` on the declared thermal junction pair
of Dynamics01 with the passive-side edits of Dynamics03 (`thermalM`).  Not a thermal theory.  Every law
used is an inherited example premise (quasi-static balance, installed positive conductances, reference in
the installed range, bearer constant on a segment, no continuity or rate condition; the re-split guard
"positive prescribed branches with the installed total").
Declarations are in the namespace `ASIInterp.Dynamics.TwoEvent.Thermal`.

## The history

* Before the instant, on `[0, 1]`: Dynamics01's joint segment `pA₁` (initiator branches `(1)`, passive
  branches `(1, 3)`, hot-side reference `6 + 6t`).
* At `t = 1`, two zero-span events.  Supplied order (edit first): the passive-alone re-split
  `jr = resplit [3, 1]`, then the shared `op = addCold 1`.  Exchanged order: `op`, then `jr`.
* After the instant, on `[1, 2]`: Dynamics03's joint segment `pC₂` (initiator branches `(1, 1)`, passive
  branches `(3, 1)`, hot-side reference `9 + 3t`).

The five actual presents of the supplied order: `pA₁ 0`, `pA₁ 1`, `mP`, `pC₂ 1`, `pC₂ 2`.
The exchanged order passes through `nP` in place of `mP`; the other four are the same.

## What is checked

* `cuts_differ2`: the component presentations are cut differently on each side — initiator `1/3`,
  passive `1/2` before; initiator `3/2`, passive `5/4` after.  `tFrame`, `tParts`, `tCommon_pre`,
  `tCommon_post`: the derived cells are `1/3, 1/2, 1` and `5/4, 3/2, 2`.
* `joinI`, `joinI_of_law`, `joinI_mid`: the supplied order assembled, from Dynamics03's witnessed events
  and independently from the component laws at the NAMED intermediate `((pA₁ 1).1, solve βC 6) = mP`.
* `joinS`: the exchanged order through the same outer and junction presents, by re-packaging
  Dynamics03's witnessed steps.  `exchange_by_law`: the same INDEPENDENTLY of those steps — existence from
  the generic exchange with its premise read at the actual junction presents, and identification of the
  alternate intermediate as `nP` from the facts the exchange returns and determinate formation.
  `exchange_mid_is_nP`: every exchanged history between these presents passes through `nP`.
  `exchange_exact`: the principal exchange theorem with both exact premises.
* `tExchanged`, `mids_differ`, `mid_readout_values`: both orders together; the intermediates and their
  retained readouts differ — initiator temperature `6`, passive reference `6`, passive temperature `6/5`
  at `mP`; `4`, `4`, `4/5` at `nP`.
* `wordI2`, `wordS2`, `words_events`, `word_chain`, `run2`: the labelled words on the derived cells with
  both operations and the before/intermediate/after readouts, both events at `1`, the time chain and the
  timed run.  `recover_both`: the inverse projection for either order.
* `cutPre`, `cutPost`, `recut_both_orders`, `recut_keeps_I`, `component_cut_keeps_five`: an added cut at
  `3/4` before and `7/4` after (cuts of neither component), and an added cut of one component
  presentation, keep each order's own intermediate.
* `replayI_xB`, `replayS_xB`, `replay_own_presents2`, `replay_exchanges_at_own`,
  `replay_then_exchange_xB`: replay of each word from Dynamics01's distinct same-key start `xB`; the
  replay's presents are its own; the exchange of a replay is obtained from the re-split law at the
  replay's actual presents.
* `recut_exchange_exists`, `recut_same_witnesses`, `recover_word_I`, `stamps_forced`: generic statements
  of `Math.*` instantiated on the model (adapted from the separated review, probe P06).

Scope.  One model, one pair of operations, concrete numbers.  At the retained joint key the re-split is a
stutter (Dynamics03 `resplit_key_silent`): the two intermediate readouts differ because the initiating
junction has or has not yet moved.  One profile function per component and side.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.TwoEvent.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## The four component presentations -/

/-- The initiator's behaviour before the instant. -/
def gI₁ : ℝ → Junction := fun t => (pA₁ t).1

/-- The passive junction's behaviour before the instant. -/
def gP₁ : ℝ → Junction := fun t => (pA₁ t).2

/-- The initiator's behaviour after the instant. -/
def gI₂ : ℝ → Junction := fun t => (pC₂ t).1

/-- The passive junction's behaviour after the instant (on the re-split bearer). -/
def gP₂ : ℝ → Junction := fun t => (pC₂ t).2

/-- The initiator's word before the instant: cuts `1/3`, `1`. -/
def cwI : SegWord JKey := constWord (fun t => (gI₁ t).key) [1 / 3, 1]

/-- The passive word before the instant: cuts `1/2`, `1`. -/
def cwP : SegWord JKey := constWord (fun t => (gP₁ t).key) [1 / 2, 1]

/-- The initiator's word after the instant: cuts `3/2`, `2`. -/
def cvI : SegWord JKey := constWord (fun t => (gI₂ t).key) [3 / 2, 2]

/-- The passive word after the instant: cuts `5/4`, `2`. -/
def cvP : SegWord JKey := constWord (fun t => (gP₂ t).key) [5 / 4, 2]

/-- **The component cuts differ on each side**: no interior cut is shared. -/
theorem cuts_differ2 :
    ((1 / 3 : ℝ) ∈ cuts cwI ∧ (1 / 3 : ℝ) ∉ cuts cwP ∧ (1 / 2 : ℝ) ∈ cuts cwP ∧
        (1 / 2 : ℝ) ∉ cuts cwI) ∧
      ((3 / 2 : ℝ) ∈ cuts cvI ∧ (3 / 2 : ℝ) ∉ cuts cvP ∧ (5 / 4 : ℝ) ∈ cuts cvP ∧
        (5 / 4 : ℝ) ∉ cuts cvI) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num [cwI, cwP, cvI, cvP, cuts, constWord]

theorem asc_cwI : AscL (0 : ℝ) [1 / 3, 1] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_cwP : AscL (0 : ℝ) [1 / 2, 1] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_cvI : AscL (1 : ℝ) [3 / 2, 2] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_cvP : AscL (1 : ℝ) [5 / 4, 2] := ⟨by norm_num, by norm_num, trivial⟩

/-- **The cut frame**: both words before the instant run from `0` to `1`, both words after it from `1`
to `2`. -/
theorem tFrame : Frame 0 1 cwI cwP cvI cvP :=
  ⟨asc_cwI, asc_cwP, rfl, rfl, asc_cvI, asc_cvP, rfl⟩

/-- The initiator's segment before the instant, in its own dynamics. -/
theorem gI₁_adm : initDyn.L.Adm 0 1 gI₁ := pA₁_adm.1

/-- The passive junction's segment before the instant, in the passive dynamics with edit events (the
segment law is the junction law, whatever the events). -/
theorem gP₁_adm : passEdDyn.L.Adm 0 1 gP₁ := pA₁_adm.2.1

/-- The initiator's segment after the instant. -/
theorem gI₂_adm : initDyn.L.Adm 1 2 gI₂ := pC₂_adm.1

/-- The passive junction's segment after the instant. -/
theorem gP₂_adm : passEdDyn.L.Adm 1 2 gP₂ := pC₂_adm.2.1

theorem real_I₁ : Realizes initDyn Junction.key (pieces 0 cwI) (pA₁ 0).1 (pA₁ 1).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := gI₁) gI₁_adm asc_cwI rfl).1

theorem real_P₁ : Realizes passEdDyn Junction.key (pieces 0 cwP) (pA₁ 0).2 (pA₁ 1).2 :=
  (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := gP₁) gP₁_adm asc_cwP rfl).1

theorem real_I₂ : Realizes initDyn Junction.key (pieces 1 cvI) (pC₂ 1).1 (pC₂ 2).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := gI₂) gI₂_adm asc_cvI rfl).1

theorem real_P₂ : Realizes passEdDyn Junction.key (pieces 1 cvP) (pC₂ 1).2 (pC₂ 2).2 :=
  (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := gP₂) gP₂_adm asc_cvP rfl).1

/-- **The connector premise before the instant**, from the pointwise connection of the two behaviours
on `[0, 1]`. -/
theorem tCompat_pre : PCompat thermalM.conn.C 0 cwI cwP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passEdDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := gI₁) gI₁_adm (le_refl 0) asc_cwI rfl)
    (segment_carries (D := passEdDyn) (π := Junction.key) (p := gP₁) gP₁_adm (le_refl 0) asc_cwP rfl)
    (fun t h1 h2 => pA₁_adm.2.2 t h1 h2)

/-- **The connector premise after the instant**, separately, on `[1, 2]`. -/
theorem tCompat_post : PCompat thermalM.conn.C 1 cvI cvP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passEdDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := gI₂) gI₂_adm (le_refl 1) asc_cvI rfl)
    (segment_carries (D := passEdDyn) (π := Junction.key) (p := gP₂) gP₂_adm (le_refl 1) asc_cvP rfl)
    (fun t h1 h2 => pC₂_adm.2.2 t h1 h2)

/-- **The component data** at the actual joint presents: start `pA₁ 0`, last present before the first
event `pA₁ 1`, first present after the second event `pC₂ 1`, end `pC₂ 2`.  Nothing here relates `pA₁ 1`
to `pC₂ 1`. -/
theorem tParts : Parts thermalM.conn 0 1 cwI cwP cvI cvP (pA₁ 0) (pA₁ 1) (pC₂ 1) (pC₂ 2) :=
  ⟨real_I₁, real_P₁, real_I₂, real_P₂, tCompat_pre, tCompat_post,
    pA₁_adm.2.2 0 (le_refl 0) zero_le_one⟩

/-- Before the instant the derived cells end at `1/3`, `1/2`, `1` and carry Dynamics01's joint
profile. -/
theorem tCommon_pre : cPair (common cwI cwP) = constWord qA₁ [1 / 3, 1 / 2, 1] :=
  ASIInterp.Dynamics.EventAssembly.Thermal.common_lt_cuts _ _ (by norm_num) (by norm_num)

/-- After the instant the derived cells end at `5/4`, `3/2`, `2` and carry Dynamics03's joint profile on
the re-split bearer. -/
theorem tCommon_post : cPair (common cvI cvP) = constWord qC₂ [5 / 4, 3 / 2, 2] :=
  ASIInterp.Dynamics.EventAssembly.Thermal.common_gt_cuts _ _ (by norm_num) (by norm_num)

/-! ## The supplied order: the re-split, then the shared operation -/

/-- **The assembled history, edit first**, through the five actual presents.  Both event steps share the
one intermediate `mP` (passive branches `(3, 1)` at the ORIGINAL reference `6`, initiator not yet
moved). -/
theorem joinI :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) mP (pC₂ 1) (pC₂ 2) :=
  assemble2 tFrame tParts posI.ev₁ posI.ev₂

/-- The initiator's local operation between ITS actual presents, from its own law. -/
theorem hop_actual2 : thermalM.W.Op op (pA₁ 1).1 (pC₂ 1).1 :=
  ASIInterp.Dynamics.EventAssembly.Thermal.hop_actual

/-- The connector at the actual post-event start. -/
theorem conn_post : thermalM.W.rin (thermalM.W.π₂ (pC₂ 1).2) = thermalM.W.out (thermalM.W.π₁ (pC₂ 1).1) :=
  pC₂_adm.2.2 1 (le_refl 1) one_le_two

/-- The re-split's guard at the actual pre-event passive present. -/
theorem guard_actual : pEdit.guard jr (jReform.bearer (pA₁ 1).2) (jReform.ref (pA₁ 1).2) := by
  show pGuard jr (pA₁ 1).2.b (pA₁ 1).2.ref
  exact ⟨jr_pos, jr_sum⟩

/-- The passive reference at the actual pre-event present is `6`. -/
theorem ref_pre : jReform.ref (pA₁ 1).2 = 6 := by
  rw [pA₁_one]
  rfl

/-- **The same history end-to-end from the component laws, at a NAMED intermediate.**  No joint event
of Dynamics03 is used: the four component realizations, the two connector premises, the initiator's
local operation, the re-split's guard, the named passive completion `solve βC 6` of the re-split bearer
at the original reference, and the re-split bearer after the instant. -/
theorem joinI_of_law :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1)
      ((pA₁ 1).1, solve βC 6) (pC₂ 1) (pC₂ 2) :=
  assemble_idleFirst_of_law thermalM_editLaw tFrame tParts conn_post hop_actual2 guard_actual
    (m₂ := solve βC 6)
    (solve_formed βC_inst (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num))
    rfl ref_pre.symm rfl

/-- The named intermediate is Dynamics03's `mP`. -/
theorem joinI_mid : ((pA₁ 1).1, solve βC 6) = mP := by
  rw [pA₁_one]
  rfl

/-! ## The exchanged order: the shared operation, then the re-split -/

/-- **The assembled history, shared operation first**, through the SAME outer presents `pA₁ 0`, `pC₂ 2`
and the SAME block-junction presents `pA₁ 1`, `pC₂ 1`, and the other intermediate `nP` (passive branches
`(1, 3)` at the NEW reference `4`, initiator already moved). -/
theorem joinS :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) nP (pC₂ 1) (pC₂ 2) :=
  joinI.swap posS.ev₁ posS.ev₂

/-- The value supplied at the actual post-event present is `4`. -/
theorem sup_post : thermalW.sup (pC₂ 1).1 = 4 := by
  rw [pC₂_one]
  exact sup_yP

/-- Dynamics03's completion premise at the ACTUAL junction presents: the original `(1, 3)` bearer has a
completion at the newly supplied reference `4`. -/
theorem solv_actual :
    thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer (pA₁ 1).2) (thermalM.W.sup (pC₂ 1).1) := by
  show jReform.Solv Junction.Formed (pA₁ 1).2.b (thermalW.sup (pC₂ 1).1)
  rw [sup_post]
  exact ⟨solve βA 4,
    solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num), rfl, rfl⟩

/-- **The exchange from the generic theorem, independently of Dynamics03's shared-first steps.**  From
the supplied order, the frame condition on the guard and the ONE completion premise read at the actual
junction presents, the exchanged history is joined through the same `pA₁ 0`, `pA₁ 1`, `pC₂ 1`, `pC₂ 2`.
Its intermediate is identified as `nP` from the facts the exchange returns (initiating present of
`pC₂ 1`, the original bearer, the new reference) and determinate formation.  Neither `joinS` nor `posS`
is used.  (Proof adapted from the separated review, finding F1, probe P03.) -/
theorem exchange_by_law :
    ∃ N', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) N' (pC₂ 1) (pC₂ 2) ∧
      N' = nP := by
  obtain ⟨n, hn, h1, hb, hr⟩ :=
    exchange_join_of_frame thermalM_editLaw (pEdit_guardFrame jr) joinI solv_actual
  refine ⟨n, hn, ?_⟩
  have hf : n.2.Formed := hn.ev₁.post.2.1
  have hb' : n.2.b = βA := by
    have e : n.2.b = (pA₁ 1).2.b := hb
    rw [e, pA₁_one]
    rfl
  have hr' : n.2.ref = 4 := by
    have e : n.2.ref = thermalW.sup (pC₂ 1).1 := hr
    rw [e, sup_post]
  have h2 : n.2 = solve βA 4 :=
    formed_det (solve βA 4) n.2
      (solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num)) hf hb' hr'
  have h1' : n.1 = solve (βi.add 1) 12 := by
    rw [h1, pC₂_one]
    rfl
  exact Prod.ext h1' h2

/-- **The alternate intermediate is `nP` and no other**: every shared-first joined history between these
outer and junction presents passes through `nP` (determinate passive formation). -/
theorem exchange_mid_is_nP {N' : Junction × Junction}
    (h : Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) N' (pC₂ 1) (pC₂ 2)) :
    N' = nP :=
  exchanged_mid_unique thermalW_det joinS h

/-- The re-split's guard at the newly supplied reference (it does not read the reference). -/
theorem guard_new : pEdit.guard jr (thermalM.W.F.bearer (pA₁ 1).2) (thermalM.W.sup (pC₂ 1).1) :=
  pEdit_guardFrame jr _ _ _ guard_actual

/-- **The principal exchange theorem with both exact premises** read at the actual junction presents:
the completion of the original bearer at the new reference and the guard there. -/
theorem exchange_exact :
    ∃ N', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) N' (pC₂ 1) (pC₂ 2) ∧
      N'.1 = (pC₂ 1).1 ∧ thermalM.W.F.bearer N'.2 = thermalM.W.F.bearer (pA₁ 1).2 ∧
      thermalM.W.F.ref N'.2 = thermalM.W.sup (pC₂ 1).1 :=
  exchange_join_to_sharedFirst thermalM_editLaw joinI solv_actual guard_new

/-- **Both orders together**, between the same outer and junction presents. -/
theorem tExchanged :
    Exchanged thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) mP nP (pC₂ 1)
      (pC₂ 2) :=
  ⟨joinI, joinS⟩

/-- **The two actual intermediates differ, and so do their retained readouts.** -/
theorem mids_differ : mP ≠ nP ∧ thermalM.conn.key mP ≠ thermalM.conn.key nP :=
  ⟨fun e => pos_mid_readouts_differ (congrArg thermalM.conn.key e), pos_mid_readouts_differ⟩

/-- **The intermediate readouts of the two orders.**  Edit first: initiator temperature `6`, passive
reference `6`, passive temperature `6/5`.  Shared operation first: `4`, `4`, `4/5`. -/
theorem mid_readout_values :
    ((thermalM.conn.key mP).1.T = 6 ∧ (thermalM.conn.key mP).2.ref = 6 ∧
        (thermalM.conn.key mP).2.T = 6 / 5) ∧
      ((thermalM.conn.key nP).1.T = 4 ∧ (thermalM.conn.key nP).2.ref = 4 ∧
        (thermalM.conn.key nP).2.T = 4 / 5) := by
  refine ⟨⟨?_, rfl, ?_⟩, ⟨?_, rfl, ?_⟩⟩
  · exact event_values.1
  · show (solve βC 6).T = 6 / 5
    rw [TC]
  · exact event_values.2.1
  · exact event_values.2.2.2

/-- The generic intermediates lemma on this pair: each intermediate retains the initiating key of its
side of the instant. -/
theorem mid_sides :
    (thermalM.conn.key mP).1 = (pA₁ 1).1.key ∧ (thermalM.conn.key nP).1 = (pC₂ 1).1.key :=
  ⟨(mid_readouts thermalM_editLaw joinI.idleFirst joinS.sharedFirst).1.1,
    (mid_readouts thermalM_editLaw joinI.idleFirst joinS.sharedFirst).2.1⟩

/-! ## The labelled words, the time chain and the run -/

/-- **The labelled word of the supplied order on the derived cells**: three cells; stamped `1`, the
re-split and then `addCold 1`, with the readouts of the actual `pA₁ 1`, `mP`, `pC₂ 1`; three cells. -/
theorem wordI2 :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (blockWord2 0 (constWord qA₁ [1 / 3, 1 / 2, 1]) 1 (MOp.pass jr) (MOp.shared op) (qA₁ 1)
        (thermalM.conn.key mP) (qC₂ 1) (constWord qC₂ [5 / 4, 3 / 2, 2])) (pA₁ 0) (pC₂ 2) := by
  have h := joinI.realizes
  rw [tCommon_pre, tCommon_post] at h
  exact h

/-- **The labelled word of the exchanged order on the same cells**: `addCold 1` and then the re-split,
with the alternate intermediate readout. -/
theorem wordS2 :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (blockWord2 0 (constWord qA₁ [1 / 3, 1 / 2, 1]) 1 (MOp.shared op) (MOp.pass jr) (qA₁ 1)
        (thermalM.conn.key nP) (qC₂ 1) (constWord qC₂ [5 / 4, 3 / 2, 2])) (pA₁ 0) (pC₂ 2) := by
  have h := joinS.realizes
  rw [tCommon_pre, tCommon_post] at h
  exact h

/-- The events of the two words: both stamped `1`, in the two orders, sharing each word's own
intermediate readout.  (Syntax of the words; the time statement is `word_chain`.) -/
theorem words_events :
    evtsOf (blockWord2 0 (constWord qA₁ [1 / 3, 1 / 2, 1]) 1 (MOp.pass jr : MOp JOp JOp PEd)
        (MOp.shared op) (qA₁ 1) (thermalM.conn.key mP) (qC₂ 1) (constWord qC₂ [5 / 4, 3 / 2, 2])) =
        [(1, MOp.pass jr, qA₁ 1, thermalM.conn.key mP),
          (1, MOp.shared op, thermalM.conn.key mP, qC₂ 1)] ∧
      evtsOf (blockWord2 0 (constWord qA₁ [1 / 3, 1 / 2, 1]) 1 (MOp.shared op : MOp JOp JOp PEd)
        (MOp.pass jr) (qA₁ 1) (thermalM.conn.key nP) (qC₂ 1) (constWord qC₂ [5 / 4, 3 / 2, 2])) =
        [(1, MOp.shared op, qA₁ 1, thermalM.conn.key nP),
          (1, MOp.pass jr, thermalM.conn.key nP, qC₂ 1)] :=
  ⟨evtsOf_blockWord2 _ _ _ _ _ _ _ _ _, evtsOf_blockWord2 _ _ _ _ _ _ _ _ _⟩

/-- **The time chain** of either word on the derived cells: from `0` to `2`, both events at `1`. -/
theorem word_chain (o₁ o₂ : MOp JOp JOp PEd) (k km l : JKey × JKey) :
    KChain 0
      ((blockWord2 0 (cPair (common cwI cwP)) 1 o₁ o₂ k km l (cPair (common cvI cvP))).map
        OpPiece.forget) 2 :=
  assemble2_chain tFrame o₁ o₂ k km l

/-- **The timed joint run** over `[0, 2]`, split at the instant for each order. -/
theorem run2 :
    Run thermalM.conn.dyn 0 2 (pA₁ 0) (pC₂ 2) ∧
      (Run thermalM.conn.dyn 0 1 (pA₁ 0) (pA₁ 1) ∧ Run thermalM.conn.dyn 1 1 (pA₁ 1) mP ∧
        Run thermalM.conn.dyn 1 1 mP (pC₂ 1) ∧ Run thermalM.conn.dyn 1 2 (pC₂ 1) (pC₂ 2)) ∧
      (Run thermalM.conn.dyn 1 1 (pA₁ 1) nP ∧ Run thermalM.conn.dyn 1 1 nP (pC₂ 1)) :=
  ⟨assemble2_run tFrame tParts posI.ev₁ posI.ev₂, assemble2_runs tFrame joinI,
    (assemble2_runs tFrame joinS).2.1, (assemble2_runs tFrame joinS).2.2.1⟩

/-- **The inverse projection, for either order and any five presents**: the four ORIGINAL component
presentations between the components of the history's own presents, and both typed events at its own
intermediate. -/
theorem recover_both {o₁ o₂ : MOp JOp JOp PEd} {X Y N Z U : Junction × Junction}
    (h : Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      o₁ o₂ (cPair (common cvI cvP)) X Y N Z U) :
    Parts thermalM.conn 0 1 cwI cwP cvI cvP X Y Z U ∧ thermalM.conn.SEv o₁ Y N ∧
      thermalM.conn.SEv o₂ N Z :=
  recover2 tFrame h

/-! ## Added cuts -/

/-- A further cut at `3/4` of the first derived block (a cut of neither component). -/
theorem cutPre : Refines 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) (cPair (common cwI cwP)) := by
  rw [tCommon_pre]
  show Refines 0 [((1 / 3 : ℝ), qA₁), ((1 / 2 : ℝ), qA₁), ((3 / 4 : ℝ), qA₁), ((1 : ℝ), qA₁)]
    [((1 / 3 : ℝ), qA₁), ((1 / 2 : ℝ), qA₁), ((1 : ℝ), qA₁)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.last (fun _ _ _ => rfl)
    (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
      (Refines.last (fun _ _ _ => rfl) (Refines.nil 1))))

/-- A further cut at `7/4` of the second derived block (a cut of neither component). -/
theorem cutPost : Refines 1 (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) (cPair (common cvI cvP)) := by
  rw [tCommon_post]
  show Refines 1 [((5 / 4 : ℝ), qC₂), ((3 / 2 : ℝ), qC₂), ((7 / 4 : ℝ), qC₂), ((2 : ℝ), qC₂)]
    [((5 / 4 : ℝ), qC₂), ((3 / 2 : ℝ), qC₂), ((2 : ℝ), qC₂)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.last (fun _ _ _ => rfl)
    (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
      (Refines.last (fun _ _ _ => rfl) (Refines.nil 2))))

/-- **Both orders on the recut blocks, each through its own intermediate.**  With the added cuts at
`3/4` and `7/4` the supplied order is still joined through `mP` and the exchanged order through `nP`,
between the same `pA₁ 0`, `pA₁ 1`, `pC₂ 1`, `pC₂ 2`. -/
theorem recut_both_orders :
    Exchanged thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
      (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jr) (MOp.shared op)
      (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) (pA₁ 0) (pA₁ 1) mP nP (pC₂ 1) (pC₂ 2) :=
  (exchanged_recut_iff cutPre cutPost).2 tExchanged

/-- **What the recut of the supplied order keeps**: the five presents; both events at `1` in the same
order with the readouts of `pA₁ 1`, `mP`, `pC₂ 1`; the time chain to `2`. -/
theorem recut_keeps_I :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jr) (MOp.shared op)
        (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) (pA₁ 0) (pA₁ 1) mP (pC₂ 1) (pC₂ 2) ∧
      evtsOf (blockWord2 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jr : MOp JOp JOp PEd)
          (MOp.shared op) (thermalM.conn.key (pA₁ 1)) (thermalM.conn.key mP)
          (thermalM.conn.key (pC₂ 1)) (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2])) =
        [(1, MOp.pass jr, thermalM.conn.key (pA₁ 1), thermalM.conn.key mP),
          (1, MOp.shared op, thermalM.conn.key mP, thermalM.conn.key (pC₂ 1))] ∧
      KChain 0
        ((blockWord2 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jr : MOp JOp JOp PEd)
          (MOp.shared op) (thermalM.conn.key (pA₁ 1)) (thermalM.conn.key mP)
          (thermalM.conn.key (pC₂ 1)) (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2])).map
            OpPiece.forget) 2 := by
  obtain ⟨hJ, hev, hch, -⟩ := recut2_keeps tFrame cutPre cutPost joinI
  exact ⟨hJ, hev, hch⟩

/-- The passive word before the instant with one more cut, at `3/4`. -/
def cwP' : SegWord JKey := constWord (fun t => (gP₁ t).key) [1 / 2, 3 / 4, 1]

/-- It subdivides the passive word. -/
theorem cwP'_refines : Refines 0 cwP' cwP := by
  show Refines 0 [((1 / 2 : ℝ), fun t => (gP₁ t).key), ((3 / 4 : ℝ), fun t => (gP₁ t).key),
      ((1 : ℝ), fun t => (gP₁ t).key)]
    [((1 / 2 : ℝ), fun t => (gP₁ t).key), ((1 : ℝ), fun t => (gP₁ t).key)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
    (Refines.last (fun _ _ _ => rfl) (Refines.nil 1)))

theorem tFrame' : Frame 0 1 cwI cwP' cvI cvP :=
  ⟨asc_cwI, ⟨by norm_num, by norm_num, by norm_num, trivial⟩, rfl, rfl, asc_cvI, asc_cvP, rfl⟩

/-- **Recutting ONE component presentation keeps all five presents**, for either order and for every
joined history (the witnessed ones and every replay alike). -/
theorem component_cut_keeps_five {o₁ o₂ : MOp JOp JOp PEd} {X Y N Z U : Junction × Junction} :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP')) 1
        o₁ o₂ (cPair (common cvI cvP)) X Y N Z U ↔
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        o₁ o₂ (cPair (common cvI cvP)) X Y N Z U :=
  component_recut2_iff tFrame tFrame' (refines_refl _ 0) cwP'_refines (refines_refl _ 1)
    (refines_refl _ 1)

/-! ## Replay from the distinct same-key start -/

/-- **Replay of the supplied order from `xB`** (initiator split `(1/2, 1/2)`, passive split `(2, 2)`,
the joint key of `pA₁ 0`).  The same derived words with the re-split and then `addCold 1` at time `1`
are joined through the replay's OWN presents; their retained values are the witnessed ones; the four
original component presentations and the idle-first route hold at the replay's presents; its own
intermediate has the initiating present of its own pre-event present; the blocks cut further at `3/4`
and `7/4` are joined through the same five presents; and it is a timed run over `[0, 2]`. -/
theorem replayI_xB :
    ∃ Y' N' Z' U' : Junction × Junction,
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) xB Y' N' Z' U' ∧
      (thermalM.conn.key Y' = thermalM.conn.key (pA₁ 1) ∧ thermalM.conn.key N' = thermalM.conn.key mP ∧
        thermalM.conn.key Z' = thermalM.conn.key (pC₂ 1) ∧
        thermalM.conn.key U' = thermalM.conn.key (pC₂ 2)) ∧
      (Parts thermalM.conn 0 1 cwI cwP cvI cvP xB Y' Z' U' ∧ thermalM.IdleFirst op jr Y' Z' N') ∧
      N'.1 = Y'.1 ∧
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jr) (MOp.shared op)
        (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) xB Y' N' Z' U' ∧
      Run thermalM.conn.dyn 0 2 xB U' := by
  obtain ⟨Y', N', Z', U', hJ, hk, hP, hmid, hrec⟩ :=
    replay_idleFirst thermalM_editLaw tFrame initDyn_segFit passEdDyn_segFit (thermalW_opFitAt op)
      (pEd_pfit jr) joinI xB_formed xB_key
  exact ⟨Y', N', Z', U', hJ, hk, hP, hmid.1, hrec cutPre cutPost, replay2_run tFrame hJ⟩

/-- **Replay of the EXCHANGED word from `xB`**: a replay of its own supplied order (`addCold 1`, then
the re-split) and its own readouts, the intermediate one being that of `nP`.  Its presents are its own;
nothing relates them to the presents of `replayI_xB`. -/
theorem replayS_xB :
    ∃ Y'' N'' Z'' U'' : Junction × Junction,
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) xB Y'' N'' Z'' U'' ∧
      (thermalM.conn.key Y'' = thermalM.conn.key (pA₁ 1) ∧
        thermalM.conn.key N'' = thermalM.conn.key nP ∧
        thermalM.conn.key Z'' = thermalM.conn.key (pC₂ 1) ∧
        thermalM.conn.key U'' = thermalM.conn.key (pC₂ 2)) ∧
      (Parts thermalM.conn 0 1 cwI cwP cvI cvP xB Y'' Z'' U'' ∧
        thermalM.SharedFirst op jr Y'' Z'' N'') ∧
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.shared op) (MOp.pass jr)
        (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) xB Y'' N'' Z'' U'' := by
  obtain ⟨Y'', N'', Z'', U'', hJ, hk, hP, hrec⟩ :=
    replay_exchanged tFrame initDyn_segFit passEdDyn_segFit (thermalW_opFitAt op) (pEd_pfit jr)
      joinS xB_formed xB_key
  exact ⟨Y'', N'', Z'', U'', hJ, hk, hP, hrec cutPre cutPost⟩

/-- The initiator split of the other start is not the witnessed one. -/
theorem βi₂_ne_βi : βi₂ ≠ βi := by
  intro h
  have h1 : ([1 / 2, 1 / 2] : List ℝ) = [1] := congrArg Bearer.cold h
  have h2 : (1 / 2 : ℝ) = 1 := (List.cons.inj h1).1
  norm_num at h2

/-- In the mixed thermal dynamics both bearers are constant on a segment. -/
theorem thermalM_seg_bearers {a b : ℝ} {p : ℝ → Junction × Junction}
    (hp : thermalM.conn.dyn.L.Adm a b p) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) :
    (p t).1.b = (p a).1.b ∧ (p t).2.b = (p a).2.b :=
  ⟨hp.1.2 t h1 h2, hp.2.1.2 t h1 h2⟩

/-- **The replay has its own presents.**  In EVERY joined edit-first history on the derived cells from
`xB`, the initiator's bearer before the instant is the start's own `βi₂` and the intermediate keeps that
initiating present; so neither the pre-event present nor the intermediate is the witnessed one. -/
theorem replay_own_presents2 {Y' N' Z' U' : Junction × Junction}
    (h : Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) xB Y' N' Z' U') :
    (Y'.1.b = βi₂ ∧ N'.1.b = βi₂) ∧ Y' ≠ pA₁ 1 ∧ N' ≠ mP := by
  obtain ⟨i₁, -⟩ := ASIInterp.Dynamics.EventAssembly.Thermal.realizes_bearers (D := thermalM.conn.dyn)
    (fun hp t h1 h2 => thermalM_seg_bearers hp t h1 h2) h.pre
  have hY₁ : Y'.1.b = βi₂ := i₁
  have hN : N'.1 = Y'.1 := thermalM.sev_pass_keeps h.ev₁
  have hN₁ : N'.1.b = βi₂ := by rw [hN, hY₁]
  refine ⟨⟨hY₁, hN₁⟩, ?_, ?_⟩
  · intro e
    have e' : Y'.1.b = (pA₁ 1).1.b := by rw [e]
    rw [hY₁] at e'
    exact βi₂_ne_βi e'
  · intro e
    have e' : N'.1.b = mP.1.b := by rw [e]
    rw [hN₁] at e'
    exact βi₂_ne_βi e'

/-- **Exchanging a replay, at the replay's own presents.**  Every joined edit-first history on the
derived cells — from any start, through any five presents — has an exchanged counterpart through the
same outer and junction presents.  The premise is supplied by the re-split LAW at those actual presents
(Dynamics03 `resplit_always_exchanges`: a re-split does not change the references at which the bearer
can be formed, and its guard does not read the reference), not by equality of retained keys. -/
theorem replay_exchanges_at_own {X' Y' N₀ Z' U' : Junction × Junction}
    (h : Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) X' Y' N₀ Z' U') :
    ∃ N'', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
      (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) X' Y' N'' Z' U' := by
  obtain ⟨n, hn⟩ := resplit_always_exchanges op [3, 1] h.idleFirst
  exact ⟨n, h.swap hn.1 hn.2⟩

/-- **Replay from `xB`, then the exchange criterion at the replay's own junction presents**, with the
witnessed readouts at the replay's presents. -/
theorem replay_then_exchange_xB :
    ∃ Y' N₀ Z' U' : Junction × Junction,
      Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) xB Y' N₀ Z' U' ∧
      (thermalM.conn.key Y' = thermalM.conn.key (pA₁ 1) ∧ thermalM.conn.key N₀ = thermalM.conn.key mP ∧
        thermalM.conn.key Z' = thermalM.conn.key (pC₂ 1) ∧
        thermalM.conn.key U' = thermalM.conn.key (pC₂ 2)) ∧
      ((∃ N'', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
          1 (MOp.shared op) (MOp.pass jr) (cPair (common cvI cvP)) xB Y' N'' Z' U') ↔
        (thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer Y'.2) (thermalM.W.sup Z'.1) ∧
          pEdit.guard jr (thermalM.W.F.bearer Y'.2) (thermalM.W.sup Z'.1))) :=
  replay_then_exchange thermalM_editLaw tFrame initDyn_segFit passEdDyn_segFit (thermalW_opFitAt op)
    (pEd_pfit jr) joinI xB_formed xB_key

/-! ## Generic statements instantiated on the model

Adapted from the separated review (finding F11, probe P06): statements of `Math.*` that the tests above
did not reach, applied to this history. -/

/-- An exchange exists on the blocks recut at `3/4` and `7/4`, from the two premises at the actual
junction presents (`exchanged_recut_exists_iff`). -/
theorem recut_exchange_exists :
    ∃ N', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
      (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.shared op) (MOp.pass jr)
      (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) (pA₁ 0) (pA₁ 1) N' (pC₂ 1) (pC₂ 2) :=
  ((exchanged_recut_exists_iff thermalM_editLaw cutPre cutPost joinI).2).2 ⟨solv_actual, guard_new⟩

/-- The pairs of intermediates of the two orders are the same on the recut blocks as on the derived
ones (`exchange_recut_same_witnesses`). -/
theorem recut_same_witnesses (N N' : Junction × Junction) :
    Exchanged thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jr) (MOp.shared op)
        (constWord qC₂ [5 / 4, 3 / 2, 7 / 4, 2]) (pA₁ 0) (pA₁ 1) N N' (pC₂ 1) (pC₂ 2) ↔
      Exchanged thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP)) 1
        (MOp.pass jr) (MOp.shared op) (cPair (common cvI cvP)) (pA₁ 0) (pA₁ 1) N N' (pC₂ 1) (pC₂ 2) :=
  (exchange_recut_same_witnesses cutPre cutPost).1

/-- Recovery from the labelled realization of the supplied order: SOME event presents with the recorded
readouts, the component data and both typed events there (`recover2_word`; existential intermediate). -/
theorem recover_word_I :
    ∃ Y N Z : Junction × Junction, Parts thermalM.conn 0 1 cwI cwP cvI cvP (pA₁ 0) Y Z (pC₂ 2) ∧
      thermalM.conn.SEv (MOp.pass jr) Y N ∧ thermalM.conn.SEv (MOp.shared op) N Z ∧
      thermalM.conn.key Y = thermalM.conn.key (pA₁ 1) ∧ thermalM.conn.key N = thermalM.conn.key mP ∧
      thermalM.conn.key Z = thermalM.conn.key (pC₂ 1) :=
  recover2_word tFrame joinI.realizes

/-- **Time.**  If the erased pieces of the supplied word with ARBITRARY stamps `t₁`, `t₂` on its two
event pieces are chained in time, both stamps are `1` (`chain_stamps_start`). -/
theorem stamps_forced {t₁ t₂ c : ℝ} (k km l : JKey × JKey)
    (h : KChain 0 ((blockWord2At 0 (constWord qA₁ [1 / 3, 1 / 2, 1]) t₁ t₂
      (MOp.pass jr : MOp JOp JOp PEd) (MOp.shared op) k km l 1
      (constWord qC₂ [5 / 4, 3 / 2, 2])).map OpPiece.forget) c) :
    t₁ = 1 ∧ t₂ = 1 := by
  obtain ⟨h1, h2, -⟩ := chain_stamps_start (w := constWord qA₁ [1 / 3, 1 / 2, 1])
    (v := [(3 / 2, qC₂), (2, qC₂)]) (e := 5 / 4) (q := qC₂) h
  exact ⟨h1, h2⟩

end

end ASIInterp.Dynamics.TwoEvent.Thermal
