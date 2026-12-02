import ASIDyn.Dynamics03.Interp.ThermalExchange
import ASIDyn.Dynamics04.Interp.ThermalEvent
import ASIDyn.Dynamics06.Math.Replay

/-!
# ASIDyn.Dynamics06.Interp.ThermalBlocked — the widening obstruction inside an assembled history

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  An interpretation: the adverse test for `ASIDyn.Dynamics06.Math.Exchange` on the declared
thermal pair of Dynamics03 (`thermalM`).  The widening law is an inherited example premise.
Declarations are in the namespace `ASIInterp.Dynamics.TwoEvent.ThermalBlocked`.

## The history

* Before the instant, on `[0, 1]`: Dynamics03's joint segment `pX₁`, the passive junction installed with
  the allowed reference range `[5, 100]`; the initiator's temperature runs from `5` to `6`.
* At `t = 1`: the passive-alone widening `jw = widen 0 100`, then the shared `op = addCold 1`
  (the initiator `6 → 4`; the passive junction re-forms at the new reference `4`).
* After the instant, on `[1, 2]`: Dynamics01's joint segment `pA₂`.

The five actual presents: `pX₁ 0`, `pX₁ 1` (= Dynamics01's `xX`), `pA₁ 1`, `pA₂ 1`, `pA₂ 2`.

## What is checked

* `bCuts_differ`, `bFrame`, `bParts`, `bCommon_pre`, `bCommon_post`: differently cut component
  presentations on each side (initiator `1/3`, passive `1/2`; initiator `3/2`, passive `5/4`).
* `bJoin`, `bWord`, `bRun`: the LAWFUL order assembled through the five actual presents, as a labelled
  word and a timed run.  `bJoin_recut`: it survives an added cut through the same five presents.
* `blocked_cause_actual`: at the ACTUAL junction presents the widening's guard HOLDS at the newly
  supplied reference `4`; the ORIGINAL bearer (range `[5, 100]`) has NO completion there; the WIDENED
  bearer has one.  The local cause is the passive formation law (reference in the installed range).
* **The commissioned adverse claim** is present-level: `no_recut_enables` — for every subdivision of
  either derived block there is no shared-first joined history through the actual junction presents
  `pX₁ 1`, `pA₂ 1` (the cut is irrelevant: the generic statement holds for all blocks) — and
  `blocked_through_junction`, `blocked_from_laws` — no shared-first joined history has `pX₁ 1` as its
  pre-event present, for any blocks, outer presents, intermediate and post-event present; the second
  derives it from the constituent laws through the generic `no_sharedFirst_join_from`.
* `order_sensitive_assembled`: the three facts together, from the generic `order_sensitive_join`.
* `blocked_word`, `assembled_word_contrast`: a MODEL-SPECIFIC word-level corollary, wider than the
  commissioned claim and not obtained from Dynamics06's generic theorems: no labelled word whose first
  event is the shared `addCold 1` with recorded pre-event readout the key of `pX₁ 1` is realized, from
  any start.  It rests on Dynamics03's `blocked_at_key` (in this model the key retains the installed
  range and the shared operation replays at the key).  The second operation plays no part.
* `exchange_premises_key_decided`: in THIS model both premises of the exchange to the shared-first
  order at given junction presents are decided by the retained keys of those presents.  So these tests contain no discriminator between
  key-equal presents at the model's own key.

* `coarse_reading_does_not_decide_exchange`: an ILLUSTRATION at a coarser description (range dropped):
  two joint presents with the same coarse reading and the same edit-first route, one with and one
  without the shared-first route.  Its limits are stated in its docstring; it is not a replay and not a
  same-key discriminator.

Scope of the adverse claim.  It concerns the typed order "shared `addCold 1`, then `widen 0 100`"
through the specified junction present (respectively a word recording that present's key).  It is not a
reachability statement about all histories: Dynamics03's `other_shared_from_xX` shows that a smaller
shared operation does have an event from the same present.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.TwoEvent.ThermalBlocked

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## The four component presentations -/

/-- The initiator's behaviour before the instant. -/
def hI₁ : ℝ → Junction := fun t => (pX₁ t).1

/-- The passive junction's behaviour before the instant (range `[5, 100]`). -/
def hP₁ : ℝ → Junction := fun t => (pX₁ t).2

/-- The initiator's behaviour after the instant. -/
def hI₂ : ℝ → Junction := fun t => (pA₂ t).1

/-- The passive junction's behaviour after the instant (range `[0, 100]`). -/
def hP₂ : ℝ → Junction := fun t => (pA₂ t).2

/-- The initiator's word before the instant: cuts `1/3`, `1`. -/
def bwI : SegWord JKey := constWord (fun t => (hI₁ t).key) [1 / 3, 1]

/-- The passive word before the instant: cuts `1/2`, `1`. -/
def bwP : SegWord JKey := constWord (fun t => (hP₁ t).key) [1 / 2, 1]

/-- The initiator's word after the instant: cuts `3/2`, `2`. -/
def bvI : SegWord JKey := constWord (fun t => (hI₂ t).key) [3 / 2, 2]

/-- The passive word after the instant: cuts `5/4`, `2`. -/
def bvP : SegWord JKey := constWord (fun t => (hP₂ t).key) [5 / 4, 2]

/-- The component cuts differ on each side. -/
theorem bCuts_differ :
    ((1 / 3 : ℝ) ∈ cuts bwI ∧ (1 / 3 : ℝ) ∉ cuts bwP ∧ (1 / 2 : ℝ) ∈ cuts bwP ∧
        (1 / 2 : ℝ) ∉ cuts bwI) ∧
      ((3 / 2 : ℝ) ∈ cuts bvI ∧ (3 / 2 : ℝ) ∉ cuts bvP ∧ (5 / 4 : ℝ) ∈ cuts bvP ∧
        (5 / 4 : ℝ) ∉ cuts bvI) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num [bwI, bwP, bvI, bvP, cuts, constWord]

theorem asc_bwI : AscL (0 : ℝ) [1 / 3, 1] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_bwP : AscL (0 : ℝ) [1 / 2, 1] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_bvI : AscL (1 : ℝ) [3 / 2, 2] := ⟨by norm_num, by norm_num, trivial⟩

theorem asc_bvP : AscL (1 : ℝ) [5 / 4, 2] := ⟨by norm_num, by norm_num, trivial⟩

theorem bFrame : Frame 0 1 bwI bwP bvI bvP :=
  ⟨asc_bwI, asc_bwP, rfl, rfl, asc_bvI, asc_bvP, rfl⟩

theorem hI₁_adm : initDyn.L.Adm 0 1 hI₁ := pX₁_adm.1

theorem hP₁_adm : passEdDyn.L.Adm 0 1 hP₁ := pX₁_adm.2.1

theorem hI₂_adm : initDyn.L.Adm 1 2 hI₂ := pA₂_adm.1

theorem hP₂_adm : passEdDyn.L.Adm 1 2 hP₂ := pA₂_adm.2.1

theorem bReal_I₁ : Realizes initDyn Junction.key (pieces 0 bwI) (pX₁ 0).1 (pX₁ 1).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := hI₁) hI₁_adm asc_bwI rfl).1

theorem bReal_P₁ : Realizes passEdDyn Junction.key (pieces 0 bwP) (pX₁ 0).2 (pX₁ 1).2 :=
  (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := hP₁) hP₁_adm asc_bwP rfl).1

theorem bReal_I₂ : Realizes initDyn Junction.key (pieces 1 bvI) (pA₂ 1).1 (pA₂ 2).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := hI₂) hI₂_adm asc_bvI rfl).1

theorem bReal_P₂ : Realizes passEdDyn Junction.key (pieces 1 bvP) (pA₂ 1).2 (pA₂ 2).2 :=
  (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := hP₂) hP₂_adm asc_bvP rfl).1

theorem bCompat_pre : PCompat thermalM.conn.C 0 bwI bwP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passEdDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := hI₁) hI₁_adm (le_refl 0) asc_bwI rfl)
    (segment_carries (D := passEdDyn) (π := Junction.key) (p := hP₁) hP₁_adm (le_refl 0) asc_bwP rfl)
    (fun t h1 h2 => pX₁_adm.2.2 t h1 h2)

theorem bCompat_post : PCompat thermalM.conn.C 1 bvI bvP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passEdDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := hI₂) hI₂_adm (le_refl 1) asc_bvI rfl)
    (segment_carries (D := passEdDyn) (π := Junction.key) (p := hP₂) hP₂_adm (le_refl 1) asc_bvP rfl)
    (fun t h1 h2 => pA₂_adm.2.2 t h1 h2)

/-- **The component data** at the actual joint presents `pX₁ 0`, `pX₁ 1`, `pA₂ 1`, `pA₂ 2`. -/
theorem bParts : Parts thermalM.conn 0 1 bwI bwP bvI bvP (pX₁ 0) (pX₁ 1) (pA₂ 1) (pA₂ 2) :=
  ⟨bReal_I₁, bReal_P₁, bReal_I₂, bReal_P₂, bCompat_pre, bCompat_post,
    pX₁_adm.2.2 0 (le_refl 0) zero_le_one⟩

/-- The derived cells before the instant: `1/3`, `1/2`, `1`, with Dynamics03's joint profile `qX₁`. -/
theorem bCommon_pre : cPair (common bwI bwP) = constWord qX₁ [1 / 3, 1 / 2, 1] :=
  ASIInterp.Dynamics.EventAssembly.Thermal.common_lt_cuts _ _ (by norm_num) (by norm_num)

/-- The derived cells after the instant: `5/4`, `3/2`, `2`, with Dynamics01's joint profile `qA₂`. -/
theorem bCommon_post : cPair (common bvI bvP) = constWord qA₂ [5 / 4, 3 / 2, 2] :=
  ASIInterp.Dynamics.EventAssembly.Thermal.common_gt_cuts _ _ (by norm_num) (by norm_num)

/-! ## The lawful order -/

/-- **The assembled history in the lawful order**: the widening, then the shared operation, through the
five actual presents.  The intermediate `pA₁ 1` has the widened range and the initiator not yet moved. -/
theorem bJoin :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common bwI bwP)) 1
      (MOp.pass jw) (MOp.shared op) (cPair (common bvI bvP)) (pX₁ 0) (pX₁ 1) (pA₁ 1) (pA₂ 1)
      (pA₂ 2) :=
  assemble2 bFrame bParts mixA.ev₁ mixA.ev₂

/-- Its labelled word on the derived cells. -/
theorem bWord :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (blockWord2 0 (constWord qX₁ [1 / 3, 1 / 2, 1]) 1 (MOp.pass jw) (MOp.shared op) (qX₁ 1)
        (thermalM.conn.key (pA₁ 1)) (qA₂ 1) (constWord qA₂ [5 / 4, 3 / 2, 2])) (pX₁ 0) (pA₂ 2) := by
  have h := bJoin.realizes
  rw [bCommon_pre, bCommon_post] at h
  exact h

/-- Its timed joint run over `[0, 2]`. -/
theorem bRun : Run thermalM.conn.dyn 0 2 (pX₁ 0) (pA₂ 2) :=
  assemble2_run bFrame bParts mixA.ev₁ mixA.ev₂

/-- A further cut at `3/4` of the first derived block. -/
theorem bCutPre : Refines 0 (constWord qX₁ [1 / 3, 1 / 2, 3 / 4, 1]) (cPair (common bwI bwP)) := by
  rw [bCommon_pre]
  show Refines 0 [((1 / 3 : ℝ), qX₁), ((1 / 2 : ℝ), qX₁), ((3 / 4 : ℝ), qX₁), ((1 : ℝ), qX₁)]
    [((1 / 3 : ℝ), qX₁), ((1 / 2 : ℝ), qX₁), ((1 : ℝ), qX₁)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.last (fun _ _ _ => rfl)
    (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
      (Refines.last (fun _ _ _ => rfl) (Refines.nil 1))))

/-- The lawful order survives the added cut through the SAME five presents, its intermediate included. -/
theorem bJoin_recut :
    Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0
      (constWord qX₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 (MOp.pass jw) (MOp.shared op)
      (cPair (common bvI bvP)) (pX₁ 0) (pX₁ 1) (pA₁ 1) (pA₂ 1) (pA₂ 2) :=
  (ev2Join_recut bCutPre (refines_refl _ 1)).2 bJoin

/-! ## The blocked order -/

/-- **The local cause, at the actual junction presents.**  Of the two exchange premises read at
`pX₁ 1` and `pA₂ 1`: the widening's guard HOLDS at the newly supplied reference; the ORIGINAL bearer has
NO completion there (`4` is outside the installed range `[5, 100]`); and the WIDENED bearer has one.
What blocks the shared-first order is the passive formation law. -/
theorem blocked_cause_actual :
    pEdit.guard jw (thermalM.W.F.bearer (pX₁ 1).2) (thermalM.W.sup (pA₂ 1).1) ∧
      ¬ thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer (pX₁ 1).2) (thermalM.W.sup (pA₂ 1).1) ∧
      thermalM.W.F.Solv thermalM.W.D₂.Φ (pEdit.upd jw (thermalM.W.F.bearer (pX₁ 1).2))
        (thermalM.W.sup (pA₂ 1).1) := by
  rw [pX₁_one, pA₂_one]
  exact blocked_cause

/-- **Recutting cannot enable the blocked order.**  For every subdivision of either derived block there
is no joined history with the shared operation first through the actual junction presents. -/
theorem no_recut_enables :
    ∀ {J₁' J₂' : SegWord (JKey × JKey)}, Refines 0 J₁' (cPair (common bwI bwP)) →
      Refines 1 J₂' (cPair (common bvI bvP)) →
        ¬ ∃ N', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 J₁' 1 (MOp.shared op)
          (MOp.pass jw) J₂' (pX₁ 0) (pX₁ 1) N' (pA₂ 1) (pA₂ 2) :=
  fun hr₁ hr₂ => recut_cannot_enable thermalM_editLaw blocked_cause_actual.2.1 hr₁ hr₂

/-- **No shared-first joined history passes through the junction present at all**: whatever the two
blocks, the outer presents, the intermediate and the post-event present, the shared `addCold 1` has no
event from `pX₁ 1`. -/
theorem blocked_through_junction {a b : ℝ} {L₁ L₂ : SegWord (JKey × JKey)}
    {X' U' : Junction × Junction} :
    ¬ ∃ N' Z', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key a L₁ b (MOp.shared op)
      (MOp.pass jw) L₂ X' (pX₁ 1) N' Z' U' := by
  rintro ⟨n, z, hn⟩
  have hS : thermalM.SharedFirst op jw (pX₁ 1) z n := hn.sharedFirst
  rw [pX₁_one] at hS
  exact sharedFirst_blocked_widen ⟨n, z, hS⟩

/-- **The same from the constituent laws**, through the generic `no_sharedFirst_join_from`: every local
`addCold 1` step of the initiating junction from its present at `pX₁ 1` supplies the reference `4`, and
the passive law has no completion of the installed `[5, 100]` bearer there.  (Adapted from the separated
review, probe P06.) -/
theorem blocked_from_laws {a b : ℝ} {L₁ L₂ : SegWord (JKey × JKey)} {X' U' : Junction × Junction} :
    ¬ ∃ N' Z', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key a L₁ b (MOp.shared op)
      (MOp.pass jw) L₂ X' (pX₁ 1) N' Z' U' := by
  refine no_sharedFirst_join_from (M := thermalM) ?_
  intro y₁ hop hsolv
  rw [pX₁_one] at hop hsolv
  have hy : y₁ = solve (βi.add 1) 12 := op_det hop
  rw [hy] at hsolv
  have h4 : thermalW.sup (solve (βi.add 1) 12) = 4 := event_values.2.1
  have hsolv' : jReform.Solv Junction.Formed βX (thermalW.sup (solve (βi.add 1) 12)) := hsolv
  rw [h4] at hsolv'
  exact not_solv_X4 hsolv'

/-- **Order sensitivity of the assembled history.**  The lawful order survives every recut through the
same five presents; no recut has a shared-first counterpart through the same junction presents; and the
WIDENED bearer is solvable at the new reference — the widening is what enabled the shared operation. -/
theorem order_sensitive_assembled :
    (∀ {J₁' J₂' : SegWord (JKey × JKey)}, Refines 0 J₁' (cPair (common bwI bwP)) →
        Refines 1 J₂' (cPair (common bvI bvP)) →
          Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 J₁' 1 (MOp.pass jw)
            (MOp.shared op) J₂' (pX₁ 0) (pX₁ 1) (pA₁ 1) (pA₂ 1) (pA₂ 2)) ∧
      (∀ {J₁' J₂' : SegWord (JKey × JKey)}, Refines 0 J₁' (cPair (common bwI bwP)) →
        Refines 1 J₂' (cPair (common bvI bvP)) →
          ¬ ∃ N', Ev2Join thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 J₁' 1
            (MOp.shared op) (MOp.pass jw) J₂' (pX₁ 0) (pX₁ 1) N' (pA₂ 1) (pA₂ 2)) ∧
      thermalM.W.F.Solv thermalM.W.D₂.Φ (pEdit.upd jw (thermalM.W.F.bearer (pX₁ 1).2))
        (thermalM.W.sup (pA₂ 1).1) :=
  order_sensitive_join thermalM_editLaw bJoin blocked_cause_actual.2.1

/-- **A model-specific word-level corollary** (wider than the commissioned present-level claim; see the
module header).  A labelled word whose FIRST event is the shared `addCold 1` with recorded pre-event
readout the key of the junction present `pX₁ 1` has no realization — for any two blocks, ANY second
operation, any recorded intermediate and post-event readouts, from any start, to any end.  This is
Dynamics03's `blocked_at_key` carried to cut blocks: in this model the key retains the installed range
and the shared operation replays at the key, so the obstruction travels with the recorded readout.  The
widening plays no part.  It is a statement about words recording that readout, not about other
histories.  (Generalized to any second operation after the separated review, finding F4.) -/
theorem blocked_word (a b : ℝ) (L₁ L₂ : SegWord (JKey × JKey)) (o₂ : MOp JOp JOp PEd)
    (km l : JKey × JKey) (x u : Junction × Junction) :
    ¬ OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (blockWord2 a L₁ b (MOp.shared op) o₂ (thermalM.conn.key (pX₁ 1)) km l L₂) x u := by
  intro h
  obtain ⟨y, m, z, hJ, hk, -, -⟩ := ev2Join_of_realizes thermalM.conn.labels h
  rw [pX₁_one] at hk
  exact blocked_at_key hk ⟨m, hJ.ev₁⟩

/-- The two orders on the same derived cells, side by side: one is realized between the actual outer
presents, the other from no start to no end.  Model-specific, as `blocked_word`. -/
theorem assembled_word_contrast :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
        (blockWord2 0 (constWord qX₁ [1 / 3, 1 / 2, 1]) 1 (MOp.pass jw) (MOp.shared op) (qX₁ 1)
          (thermalM.conn.key (pA₁ 1)) (qA₂ 1) (constWord qA₂ [5 / 4, 3 / 2, 2])) (pX₁ 0) (pA₂ 2) ∧
      ∀ (km l : JKey × JKey) (x u : Junction × Junction),
        ¬ OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
          (blockWord2 0 (constWord qX₁ [1 / 3, 1 / 2, 1]) 1 (MOp.shared op) (MOp.pass jw) (qX₁ 1)
            km l (constWord qA₂ [5 / 4, 3 / 2, 2])) x u :=
  ⟨bWord, fun km l x u => blocked_word 0 1 _ _ _ km l x u⟩

/-! ## A retained description that does not decide the exchange -/

/-- **An illustration: a coarser reading does not decide the exchange.**  Dynamics01's coarse
description `ckey` (hot conductance, total cold conductance, reference, temperature — the installed
range dropped) is the same at the two joint presents `x₀` (range `[0, 100]`) and `xX` (range
`[5, 100]`).  From BOTH the edit-first route "widen, then `addCold 1`" reaches `nP`.  From `x₀` the
shared-first route to `nP` exists; from `xX` it does not.  So availability of the exchange is a fact
about the actual junction presents (here the installed range, through the formation law), which is
where `exchanged_join_exists_iff` reads it.

Limits of this illustration, stated plainly.  (a) It is not a replay: at `ckey` the shared operation
does not replay at all (Dynamics01 `coarse_key_hidden_guard`).  (b) At `x₀` the "widening" `widen 0 100`
does not change the bearer, and the edit-first route there passes through `x₀` itself.  (c) At the
model's OWN key the two presents are told apart, and both exchange premises are decided by the retained
keys (`exchange_premises_key_decided`).  The candidate therefore has no same-key discriminator for the
exchange; the generic theorems simply do not take key equality as a premise.  Limit (b) and the first
half of (c) are prose here: they are checked in the separated review's probe `D02_checks`, not by a
declaration of this candidate. -/
theorem coarse_reading_does_not_decide_exchange :
    (ckey x₀.1, ckey x₀.2) = (ckey xX.1, ckey xX.2) ∧
      (∃ m, thermalM.IdleFirst op jw x₀ nP m) ∧ (∃ m, thermalM.IdleFirst op jw xX nP m) ∧
      (∃ n, thermalM.SharedFirst op jw x₀ nP n) ∧ ¬ ∃ n, thermalM.SharedFirst op jw xX nP n := by
  have hsup : thermalW.sup nP.1 = 4 := event_values.2.1
  have hop : OpRel op x₀.1 nP.1 := shared_first.1
  have hg6 : pEdit.guard jw (jReform.bearer x₀.2) (jReform.ref x₀.2) := by
    show (0 : ℝ) ≤ 0 ∧ (100 : ℝ) ≤ 100
    constructor <;> norm_num
  have hg4 : pEdit.guard jw (jReform.bearer x₀.2) (thermalW.sup nP.1) := by
    show (0 : ℝ) ≤ 0 ∧ (100 : ℝ) ≤ 100
    constructor <;> norm_num
  have hs6 : jReform.Solv Junction.Formed (pEdit.upd jw (jReform.bearer x₀.2)) (jReform.ref x₀.2) :=
    ⟨solve βA 6,
      solve_formed βA_inst (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num), rfl, rfl⟩
  have hs4 : jReform.Solv Junction.Formed (jReform.bearer x₀.2) (thermalW.sup nP.1) := by
    rw [hsup]
    exact ⟨solve βA 4,
      solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num), rfl, rfl⟩
  exact ⟨rfl,
    (Mixed.idleFirst_iff thermalM_editLaw op jw x₀ nP).2 ⟨hop, x₀_formed, nP_formed, hg6, hs6, rfl⟩,
    ⟨x₀, idleFirst_widen⟩,
    (Mixed.sharedFirst_iff thermalM_editLaw op jw x₀ nP).2 ⟨hop, x₀_formed, nP_formed, hs4, hg4, rfl⟩,
    Mixed.sharedFirst_blocked thermalM_editLaw blocked_cause.2.1⟩

/-- Solvability of the passive junction law, unfolded: installed data and the reference in the installed
range.  (Adapted from the separated review, probe P03.) -/
theorem solv_iff (β : Bearer) (r : ℝ) :
    jReform.Solv Junction.Formed β r ↔ β.Inst ∧ β.lo ≤ r ∧ r ≤ β.hi := by
  constructor
  · rintro ⟨y, hy, hb, hr⟩
    have hb' : y.b = β := hb
    have hr' : y.ref = r := hr
    subst hb' hr'
    exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨solve β r, solve_formed h h1 h2, rfl, rfl⟩

/-- The declared guards are decided by the total cold conductance and the range of the bearer. -/
theorem guard_key_decided (j : PEd) {β β' : Bearer} (hG : β'.G = β.G) (hlo : β'.lo = β.lo)
    (hhi : β'.hi = β.hi) (r : ℝ) : pGuard j β' r ↔ pGuard j β r := by
  cases j with
  | resplit cs =>
      show ((∀ g ∈ cs, 0 < g) ∧ cs.sum = β'.G) ↔ ((∀ g ∈ cs, 0 < g) ∧ cs.sum = β.G)
      rw [hG]
  | widen lo hi =>
      show (lo ≤ β'.lo ∧ β'.hi ≤ hi) ↔ (lo ≤ β.lo ∧ β.hi ≤ hi)
      rw [hlo, hhi]

/-- **In `thermalM` both premises of the exchange to the shared-first order are decided by the retained
keys** of the junction presents (given formation): the key keeps the total cold conductance, the
installed range and the temperature.  So at the model's own key, key-equal junction presents of two
edit-first histories have the same availability of that exchange, and these tests cannot separate "read
at the presents" from "read at the keys".  (The premises of the reverse exchange are not treated here.)
This is a fact about the model, not a premise of the generic criterion.  (Adapted from the separated
review, finding F3, probe P03.) -/
theorem exchange_premises_key_decided (j : PEd) {Y Y' Z Z' : Junction × Junction}
    (hY : thermalM.conn.Φ Y) (hY' : thermalM.conn.Φ Y')
    (kY : thermalM.conn.key Y' = thermalM.conn.key Y) (kZ : thermalM.conn.key Z' = thermalM.conn.key Z) :
    (thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer Y'.2) (thermalM.W.sup Z'.1) ∧
        pEdit.guard j (thermalM.W.F.bearer Y'.2) (thermalM.W.sup Z'.1)) ↔
      (thermalM.W.F.Solv thermalM.W.D₂.Φ (thermalM.W.F.bearer Y.2) (thermalM.W.sup Z.1) ∧
        pEdit.guard j (thermalM.W.F.bearer Y.2) (thermalM.W.sup Z.1)) := by
  have k2 : Y'.2.key = Y.2.key := congrArg Prod.snd kY
  have k1 : Z'.1.key = Z.1.key := congrArg Prod.fst kZ
  obtain ⟨⟨-, hG, hlo, hhi⟩, -, -⟩ := (key_eq_iff _ _).1 k2
  have hT : Z'.1.T = Z.1.T := ((key_eq_iff _ _).1 k1).2.2
  have fY : Y.2.Formed := hY.2.1
  have fY' : Y'.2.Formed := hY'.2.1
  show (jReform.Solv Junction.Formed Y'.2.b Z'.1.T ∧ pGuard j Y'.2.b Z'.1.T) ↔
    (jReform.Solv Junction.Formed Y.2.b Z.1.T ∧ pGuard j Y.2.b Z.1.T)
  rw [solv_iff, solv_iff, hT, hlo, hhi]
  have hg := guard_key_decided j hG hlo hhi Z.1.T
  constructor
  · rintro ⟨⟨-, h1, h2⟩, h3⟩
    exact ⟨⟨fY.1, h1, h2⟩, hg.1 h3⟩
  · rintro ⟨⟨-, h1, h2⟩, h3⟩
    exact ⟨⟨fY'.1, h1, h2⟩, hg.2 h3⟩

end

end ASIInterp.Dynamics.TwoEvent.ThermalBlocked
