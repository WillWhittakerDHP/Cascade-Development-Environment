import ASIDyn.Dynamics10.Interp.ThermalSchedule

/-!
# ASIDyn.Dynamics10.Interp.ThermalUnshared — local witnesses with one junction present not shared

STATUS: Private candidate of the isolated ASI extension (Dynamics10; not accepted, not promoted; Cascade
unchanged).  An interpretation: the adverse test of `ASIDyn.Dynamics10.Math.Assemble` on the schedule of
`ASIDyn.Dynamics10.Interp.ThermalSchedule`.  Not a thermal theory; every law used is an inherited example
premise.  Declarations are in the namespace `ASIInterp.Dynamics.Schedule.ThermalUnshared`.

## The situation

The schedule, the component words, the operations and the times are those of `ThermalSchedule`.  The
retained key of a junction keeps the TOTAL cold conductance, not how it is split among branches
(Dynamics01).  At the second junction (`t = 2`) the supplied local witnesses are:

* the intervening block, realized up to its actual end `pC₂ 2` (passive branches `(3, 1)`);
* the typed step `addCold 2` of the stage at `t = 2`, witnessed from `yU` — the same initiating present,
  the passive junction with branches `(2, 2)` — to `zU`;
* the third block, realized from `zU` with the SAME two component words `cxI`, `cxP`.

`yU` and `pC₂ 2` have the same retained key and are different presents.  Every interval piece and every
event has a witness, the recorded readouts are exactly those of the true history, and concatenating at
the second junction would identify `pC₂ 2` with `yU`.

## What is checked

* `unshared_boundary`: the named unshared boundary — the present BEFORE the step scheduled at `t = 2`.
  Same key, same initiating present, different passive branch split, different branch flows.
* `local_witnesses`: every local piece of the attempted history has a witness.
* `same_readouts`, `word_still_realized`, `word_not_to_attempt_end`: the attempt's recorded readouts are
  those of the true history; its labelled word is the true history's word, which is realized by the true
  history between the true endpoints — and is not realized from the actual start to the attempt's own
  end `pF₃ 3`.
* `no_typed_step`, `no_step_from_actual`, `attempt_fails`, `attempt_fails_joint`: the attempted
  fixed-witness assembly — the block ending at `pC₂ 2` and the step leaving for `zU` — fails: no typed
  step of ANY operation relates the actual end `pC₂ 2` to `zU`; in particular not the scheduled one.
* `block_not_to_yU`, `attempt_fails'`: the other identification — the intervening block ending at `yU` —
  fails as well: no realization of the passive word from the actual `(pC₂ 1).2` ends at `yU.2`.
* `no_history_through_zU`, `no_history_ending_at_yU`: on THIS schedule, from ANY start and through ANY
  earlier junction presents, no component data have `zU` as the present after the step scheduled at `2`,
  and none has `yU` as the end of the intervening block.  A proof by the passive branch list: the
  re-split at `1` installs `(3, 1)` whatever the start, a shared operation keeps it, a block keeps it.
* `intermediate_not_rechoosable`: likewise for the junction BETWEEN the two operations at `t = 1`, at
  the actual presents: the same-key present `mP'` in place of `mP` gives the same readouts and no joined
  history through the named presents.

Scope of the inference.  The commissioned claim is the failure of the fixed-witness assembly through the
named presents (`attempt_fails`, `attempt_fails_joint`, `attempt_fails'`).  The wider statements
(`no_history_through_zU`, `no_history_ending_at_yU`) are proved, are specific to this schedule and
model, and say that `yU` and `zU` are LOCAL witnesses only: formed presents with a lawful step between
them and a lawful third block after it which, IN THE ROLES THE ATTEMPT GIVES THEM (`yU` as the end of
the intervening block, `zU` as the present after the step scheduled at `2`), belong to no history of
this schedule from any start.  In those roles they are not witnesses taken from another start's history.
No statement is made here about other junction positions.  Nothing is claimed impossible at the level of
the labelled word between the true endpoints: it is realized.  The steps are timeless relations; "at
`t = 2`" means the stage of the schedule.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Schedule.ThermalUnshared

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent ASIMath.Dynamics.Schedule
open ASIInterp.Dynamics.Thermal ASIInterp.Dynamics.TwoEvent.Thermal
open ASIInterp.Dynamics.Schedule.Thermal

noncomputable section

/-! ## The other witnesses at the second junction -/

/-- The present the event at `t = 2` is witnessed from: the initiating present of `pC₂ 2`, the passive
junction on branches `(2, 2)` at reference `5`. -/
def yU : JJ := (solve (βi.add 1) 15, solve βB 5)

/-- The present after that event: the passive junction still on `(2, 2)`, at the new reference `3`. -/
def zU : JJ := (solve βi3 15, solve βB 3)

/-- The joint segment on `[2, 3]` from `zU`. -/
def pF₃ : ℝ → JJ := pairSeg βi3 βB h₃

theorem βB_ne_βC : βB ≠ βC := by
  intro h
  have h' : ([2, 2] : List ℝ) = [3, 1] := congrArg Bearer.cold h
  have h'' : (2 : ℝ) = 3 := (List.cons.inj h').1
  norm_num at h''

/-- The two passive bearers have the same retained summary: the keys of their completions agree. -/
theorem key_BC (r : ℝ) : (solve βB r).key = (solve βC r).key :=
  (key_eq_iff _ _).2
    ⟨⟨rfl, by show βB.G = βC.G; rw [βB_G, βC_G], rfl, rfl⟩, rfl, by rw [TB, TC]⟩

theorem yU_formed : thermalM.conn.Φ yU :=
  pair_formed βi'_inst βB_inst (by show (0 : ℝ) ≤ 15; norm_num) (by show (15 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 5; norm_num) (by show (5 : ℝ) ≤ 100; norm_num)
    (by rw [Ti']; norm_num)

/-- **The unshared boundary.**  The present before the event at `t = 2` is not shared: the block ends at
`pC₂ 2`, the step is witnessed from `yU`.  They have the same retained joint key and the same initiating
present; they differ in the passive branch split, hence in the branch heat flows. -/
theorem unshared_boundary :
    thermalM.conn.key yU = thermalM.conn.key (pC₂ 2) ∧ yU ≠ pC₂ 2 ∧ yU.1 = (pC₂ 2).1 ∧
      yU.2.b.cold = [2, 2] ∧ (pC₂ 2).2.b.cold = [3, 1] ∧
      yU.2.flows = [2, 2] ∧ (pC₂ 2).2.flows = [3, 1] := by
  have hT5B : (solve βB 5).T = 1 := by
    rw [TB]
    norm_num
  have hT5C : (solve βC 5).T = 1 := by
    rw [TC]
    norm_num
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [pC₂_two]
    exact Prod.ext rfl (key_BC 5)
  · intro h
    rw [pC₂_two] at h
    exact βB_ne_βC (congrArg (fun x : JJ => x.2.b) h)
  · rw [pC₂_two]
    rfl
  · rw [pC₂_two]
    rfl
  · show [2 * (solve βB 5).T, 2 * (solve βB 5).T] = [2, 2]
    rw [hT5B]
    norm_num
  · rw [pC₂_two]
    show [3 * (solve βC 5).T, 1 * (solve βC 5).T] = [3, 1]
    rw [hT5C]
    norm_num

/-- **The typed step scheduled at `t = 2` has a witness**: the shared `addCold 2` from `yU` to `zU`.
(A timeless step between two formed presents; nothing in the statement refers to the time.) -/
theorem shared_from_yU : thermalM.conn.SEv (MOp.shared op2) yU zU := by
  have h : thermal.conn.SEv (JOp.addCold 2) (solve (βi.add 1) 15, solve βB 5)
      (solve βi3 15, solve βB (solve βi3 15).T) :=
    sev_addCold (g := 2) (by norm_num) yU_formed
      (by show (0 : ℝ) ≤ (solve βi3 15).T; rw [T_after_two]; norm_num)
      (by show (solve βi3 15).T ≤ (100 : ℝ); rw [T_after_two]; norm_num)
  rw [T_after_two] at h
  exact h

theorem pF₃_adm : thermalM.conn.dyn.L.Adm 2 3 pF₃ := by
  show thermal.conn.dyn.L.Adm 2 3 (pairSeg βi3 βB h₃)
  exact pairSeg_adm βi3_inst βB_inst h₃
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

theorem pF₃_two : pF₃ 2 = zU := by
  have e1 : h₃ 2 = 15 := by norm_num [h₃]
  have e2 : (15 : ℝ) / 5 = 3 := by norm_num
  show (solve βi3 (h₃ 2), solve βB (solve βi3 (h₃ 2)).T) = (solve βi3 15, solve βB 3)
  rw [e1, Ti3, e2]

/-- The passive junction's behaviour on `[2, 3]` from `zU`. -/
def fP₃ : ℝ → Junction := fun t => (pF₃ t).2

theorem fP₃_adm : passEdDyn.L.Adm 2 3 fP₃ := pF₃_adm.2.1

/-- On `[2, 3]` the passive retained profile from `zU` is the profile of the true history: the key does
not keep the branch split. -/
theorem passive_profile_same : (fun t => (fP₃ t).key) = fun t => (gP₃ t).key := by
  funext t
  show (solve βB (solve βi3 (h₃ t)).T).key = (solve βC (solve βi3 (h₃ t)).T).key
  exact key_BC _

/-- The passive component realizes the SAME word `cxP` from `zU`. -/
theorem real_P₃U : Realizes passEdDyn Junction.key (pieces 2 cxP) (pF₃ 2).2 (pF₃ 3).2 := by
  have h := (segment_partition_run (D := passEdDyn) (π := Junction.key) (p := fP₃) fP₃_adm
    asc_cxP rfl).1
  rw [passive_profile_same] at h
  exact h

/-- The initiator realizes the same word `cxI`: its behaviour is the true history's. -/
theorem real_I₃U : Realizes initDyn Junction.key (pieces 2 cxI) (pF₃ 2).1 (pF₃ 3).1 := real_I₃

/-- **The third block has a witness from `zU`**, with the same component words and connector premise. -/
theorem block3_from_zU : BlockData thermalM.conn 2 cxI cxP zU (pF₃ 3) := by
  have h : BlockData thermalM.conn 2 cxI cxP (pF₃ 2) (pF₃ 3) := ⟨real_I₃U, real_P₃U, tCompat_3⟩
  rw [pF₃_two] at h
  exact h

/-- The readout after the event is the true history's. -/
theorem zU_key : thermalM.conn.key zU = thermalM.conn.key (pE₃ 2) := by
  rw [pE₃_two]
  exact Prod.ext rfl (key_BC 3)

/-! ## Every local piece has a witness -/

/-- **All local interval pieces and events have witnesses.**  The first block; both typed steps at `1`
through `mP`; the intervening block up to its actual end `pC₂ 2`; the typed step at `2` — from `yU`;
the third block from that step's target `zU`.  The only junction not shared is the one before the event
at `2`: `pC₂ 2` and `yU`, with one retained key. -/
theorem local_witnesses :
    BlockData thermalM.conn 0 cwI cwP (pA₁ 0) (pA₁ 1) ∧
      EvPath thermalM.conn.SEv (pA₁ 1) [MOp.pass jr, MOp.shared op] [mP, pC₂ 1] ∧
      BlockData thermalM.conn 1 cvI cvP (pC₂ 1) (pC₂ 2) ∧
      EvPath thermalM.conn.SEv yU [MOp.shared op2] [zU] ∧
      BlockData thermalM.conn 2 cxI cxP zU (pF₃ 3) ∧
      thermalM.conn.key yU = thermalM.conn.key (pC₂ 2) ∧ yU ≠ pC₂ 2 :=
  ⟨sData.1, sData.2.1, sData.2.2.1, ⟨shared_from_yU, trivial⟩, block3_from_zU,
    unshared_boundary.1, unshared_boundary.2.1⟩

/-- **The attempted named presents**: those of the true history up to the end `pC₂ 2` of the intervening
block, then the witnesses `zU`, `pF₃ 3` of the step and block found at `yU`.  Using them identifies
`pC₂ 2` with `yU`. -/
def witsU : List (StageWit JJ) := [wt₁, ⟨[zU], pF₃ 3⟩]

/-- **The attempt records exactly the readouts of the true history.** -/
theorem same_readouts :
    keysOf thermalM.conn.key (pA₁ 1) witsU = keysOf thermalM.conn.key (pA₁ 1) wits := by
  show [(thermalM.conn.key (pA₁ 1), [thermalM.conn.key mP, thermalM.conn.key (pC₂ 1)]),
      (thermalM.conn.key (pC₂ 2), [thermalM.conn.key zU])] =
    [(thermalM.conn.key (pA₁ 1), [thermalM.conn.key mP, thermalM.conn.key (pC₂ 1)]),
      (thermalM.conn.key (pC₂ 2), [thermalM.conn.key (pE₃ 2)])]
  rw [zU_key]

/-- **The labelled word of the attempt is realized** — by the true history, between the true endpoints.
The failure below is not a failure of the word. -/
theorem word_still_realized :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) witsU)) (pA₁ 0) (pE₃ 3) := by
  rw [same_readouts]
  exact word

/-! ## The attempted fixed-witness assembly fails -/

/-- A shared operation keeps the passive bearer. -/
theorem shared_bearer {o : JOp} {x y : JJ} (h : thermalM.conn.SEv (MOp.shared o) x y) :
    y.2.b = x.2.b :=
  thermalW.sev_bearer ((thermalM.sev_shared o x y).1 h)

/-- A passive-alone edit installs the updated bearer. -/
theorem pass_bearer {j : PEd} {x y : JJ} (h : thermalM.conn.SEv (MOp.pass j) x y) :
    y.2.b = pUpd j x.2.b :=
  ((pRel_iff j x.2 y.2).1 ((thermalM.sev_pass_iff j x y).1 h).1.1).2.2.2.1

/-- The bearer is the same at the end of a carried word of the passive junction as at its start. -/
theorem carries_bearer {g : ℝ → Junction} : ∀ {w : SegWord JKey} {a : ℝ},
    Carries passEdDyn Junction.key g a w → (g (endT a w)).b = (g a).b
  | [], _, _ => rfl
  | (b, _) :: w, a, h => by
      obtain ⟨hab, hp, -, hR⟩ := h
      have i := carries_bearer (w := w) hR
      have j : (g b).b = (g a).b := ((jLaw_adm_iff a b g).1 hp).2 b hab (le_refl b)
      exact i.trans j

/-- **A realized passive word keeps the bearer** between its two presents. -/
theorem realizes_bearer {w : SegWord JKey} {a : ℝ} {x y : Junction}
    (h : Realizes passEdDyn Junction.key (pieces a w) x y) : y.b = x.b := by
  obtain ⟨g, hc, rfl, rfl⟩ := realizes_carrier h
  exact carries_bearer hc

/-- **No typed step of any operation relates the actual end of the intervening block to `zU`.**  A
shared operation keeps the passive bearer (`(3, 1)` at `pC₂ 2`, `(2, 2)` at `zU`); an initiator-alone
operation keeps the passive present; a passive-alone edit keeps the initiating present, and the
initiator's branches differ (`(1, 1)` and `(2, 1, 1)`).  (Adapted from the separated review, probe
P04.) -/
theorem no_typed_step (o : TOp) : ¬ thermalM.conn.SEv o (pC₂ 2) zU := by
  intro h
  cases o with
  | shared o' =>
      have hb : zU.2.b = (pC₂ 2).2.b := shared_bearer h
      rw [pC₂_two] at hb
      exact βB_ne_βC hb
  | init i =>
      have h2 : zU.2 = (pC₂ 2).2 := ((thermalM.sev_init_iff i (pC₂ 2) zU).1 h).1.2
      rw [pC₂_two] at h2
      exact βB_ne_βC (congrArg Junction.b h2)
  | pass j =>
      have h1 : zU.1 = (pC₂ 2).1 := ((thermalM.sev_pass_iff j (pC₂ 2) zU).1 h).1.2
      rw [pC₂_two] at h1
      have hc : ([2, 1, 1] : List ℝ) = [1, 1] := congrArg (fun x : Junction => x.b.cold) h1
      simp at hc

/-- **The scheduled step does not relate the actual end of the intervening block to `zU`.** -/
theorem no_step_from_actual : ¬ thermalM.conn.SEv (MOp.shared op2) (pC₂ 2) zU :=
  no_typed_step (MOp.shared op2)

/-- **The attempted fixed-witness assembly fails at the component level.**  With the block ending at the
actual `pC₂ 2` and the step leaving for `zU`, the component data do not hold. -/
theorem attempt_fails : ¬ SData thermalM.conn 0 cwI cwP stages (pA₁ 0) (pA₁ 1) witsU := by
  intro h
  have h' : BlockData thermalM.conn 0 cwI cwP (pA₁ 0) (pA₁ 1) ∧
      EvPath thermalM.conn.SEv (pA₁ 1) [MOp.pass jr, MOp.shared op] [mP, pC₂ 1] ∧
      BlockData thermalM.conn 1 cvI cvP (pC₂ 1) (pC₂ 2) ∧
      EvPath thermalM.conn.SEv (pC₂ 2) [MOp.shared op2] [zU] ∧
      BlockData thermalM.conn 2 cxI cxP zU (pF₃ 3) := h
  exact no_step_from_actual h'.2.2.2.1.1

/-- **It fails on the derived cells**: there is no joint scheduled history through these presents. -/
theorem attempt_fails_joint :
    ¬ SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
      (jointStages stages) (pA₁ 0) (pA₁ 1) witsU :=
  fun h => attempt_fails ((sched_assemble_iff sFrame).1 h).2

/-- **The intervening block does not end at `yU`.**  From the actual `(pC₂ 1).2` (branches `(3, 1)`) no
realization of the passive word reaches `yU.2` (branches `(2, 2)`): a block keeps the bearer. -/
theorem block_not_to_yU :
    ¬ Realizes passEdDyn Junction.key (pieces 1 cvP) (pC₂ 1).2 yU.2 := by
  intro h
  have hb : yU.2.b = (pC₂ 1).2.b := realizes_bearer h
  exact βB_ne_βC hb

/-- **The other identification fails too**: with the intervening block declared to end at `yU`. -/
theorem attempt_fails' :
    ¬ SData thermalM.conn 0 cwI cwP stages (pA₁ 0) (pA₁ 1)
      [⟨[mP, pC₂ 1], yU⟩, ⟨[zU], pF₃ 3⟩] := by
  intro h
  have h' : BlockData thermalM.conn 0 cwI cwP (pA₁ 0) (pA₁ 1) ∧
      EvPath thermalM.conn.SEv (pA₁ 1) [MOp.pass jr, MOp.shared op] [mP, pC₂ 1] ∧
      BlockData thermalM.conn 1 cvI cvP (pC₂ 1) yU ∧
      EvPath thermalM.conn.SEv yU [MOp.shared op2] [zU] ∧
      BlockData thermalM.conn 2 cxI cxP zU (pF₃ 3) := h
  exact block_not_to_yU h'.2.2.1.2.1

/-- After the two steps scheduled at `t = 1`, the passive branches are `(3, 1)`, whatever the present
before them: the re-split installs them and the shared operation keeps the passive bearer. -/
theorem cold_after_one {Y : JJ} {after₁ : List JJ}
    (hp : EvPath thermalM.conn.SEv Y [MOp.pass jr, MOp.shared op] after₁) :
    (lastP Y after₁).2.b.cold = [3, 1] := by
  cases after₁ with
  | nil => exact False.elim hp
  | cons n rest =>
    cases rest with
    | nil => exact False.elim hp.2
    | cons z rest' =>
      cases rest' with
      | cons _ _ => exact False.elim hp.2.2
      | nil =>
        obtain ⟨e₁, e₂, -⟩ := hp
        have b₁ : n.2.b.cold = [3, 1] := by
          rw [pass_bearer e₁]
          rfl
        show z.2.b.cold = [3, 1]
        rw [shared_bearer e₂]
        exact b₁

theorem cold_ne : ([2, 2] : List ℝ) ≠ [3, 1] := by
  intro h
  have h' : (2 : ℝ) = 3 := (List.cons.inj h).1
  norm_num at h'

/-- **On this schedule no history uses the third-block witness `zU`**, from ANY start, whatever the
earlier junction presents and whatever the end.  After the steps at `1` the passive branches are
`(3, 1)`; they are kept on the intervening block and by `addCold 2`; `zU` has `(2, 2)`.  The start is
not used: the re-split installs `(3, 1)` whatever came before.  (Any-start form adapted from the
separated review, finding A-01, probe P04.) -/
theorem no_history_through_zU (X Y : JJ) (after₁ : List JJ) (stop₁ U : JJ) :
    ¬ SData thermalM.conn 0 cwI cwP stages X Y [⟨after₁, stop₁⟩, ⟨[zU], U⟩] := by
  intro h
  have h' : BlockData thermalM.conn 0 cwI cwP X Y ∧
      EvPath thermalM.conn.SEv Y [MOp.pass jr, MOp.shared op] after₁ ∧
      BlockData thermalM.conn 1 cvI cvP (lastP Y after₁) stop₁ ∧
      EvPath thermalM.conn.SEv stop₁ [MOp.shared op2] [zU] ∧
      BlockData thermalM.conn 2 cxI cxP zU U := h
  obtain ⟨-, hp₁, B₁, hp₂, -⟩ := h'
  have b₂ := cold_after_one hp₁
  have b₃ : stop₁.2.b.cold = [3, 1] := by
    rw [realizes_bearer B₁.2.1]
    exact b₂
  have b₄ : zU.2.b.cold = [3, 1] := by
    rw [shared_bearer hp₂.1]
    exact b₃
  exact cold_ne b₄

/-- The same on the derived cells: no joint scheduled history, from any start, has `zU` as the present
after the step scheduled at `t = 2`. -/
theorem no_joint_history_through_zU (X Y : JJ) (after₁ : List JJ) (stop₁ U : JJ) :
    ¬ SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
      (jointStages stages) X Y [⟨after₁, stop₁⟩, ⟨[zU], U⟩] :=
  fun h => no_history_through_zU X Y after₁ stop₁ U ((sched_assemble_iff sFrame).1 h).2

/-- **On this schedule the intervening block never ends at `yU`**, from any start and with any later
presents.  (Adapted from the separated review, probe P04.) -/
theorem no_history_ending_at_yU (X Y : JJ) (after₁ : List JJ) (wts : List (StageWit JJ)) :
    ¬ SData thermalM.conn 0 cwI cwP stages X Y (⟨after₁, yU⟩ :: wts) := by
  intro h
  cases wts with
  | nil => exact h.2.2
  | cons wt wts =>
    have h' : BlockData thermalM.conn 0 cwI cwP X Y ∧
        EvPath thermalM.conn.SEv Y [MOp.pass jr, MOp.shared op] after₁ ∧
        SData thermalM.conn 1 cvI cvP [st₂] (lastP Y after₁) yU (wt :: wts) := h
    obtain ⟨-, hp₁, hrest⟩ := h'
    have B₁ : BlockData thermalM.conn 1 cvI cvP (lastP Y after₁) yU := hrest.1
    have b₃ : yU.2.b.cold = [3, 1] := by
      rw [realizes_bearer B₁.2.1]
      exact cold_after_one hp₁
    exact cold_ne b₃

/-- **The attempt's labelled word is not realized to the attempt's own end.**  From the actual start the
word (the true history's word) is realized to the true end `pE₃ 3` (`word_still_realized`) and not to
`pF₃ 3`: every realization has component data at some junction presents, and the passive branches at
its end are `(3, 1)`.  (Adapted from the separated review, probe P04.) -/
theorem word_not_to_attempt_end :
    ¬ OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (schedWord 0 (cPair (common cwI cwP)) (jointStages stages)
        (keysOf thermalM.conn.key (pA₁ 1) witsU)) (pA₁ 0) (pF₃ 3) := by
  intro h
  have hk : KShape (jointStages stages) (keysOf thermalM.conn.key (pA₁ 1) witsU) := by
    rw [same_readouts]
    exact sched_shape sFrame joined
  obtain ⟨Y, wts, P, -, hU⟩ := (sched_word_iff sFrame hk).1 h
  have hlen := sdata_length P.2
  match wts, hlen, P, hU with
  | [⟨after₁, stop₁⟩, ⟨after₂, U⟩], _, P, hU =>
    have hU' : U = pF₃ 3 := hU
    have h' : BlockData thermalM.conn 0 cwI cwP (pA₁ 0) Y ∧
        EvPath thermalM.conn.SEv Y [MOp.pass jr, MOp.shared op] after₁ ∧
        BlockData thermalM.conn 1 cvI cvP (lastP Y after₁) stop₁ ∧
        EvPath thermalM.conn.SEv stop₁ [MOp.shared op2] after₂ ∧
        BlockData thermalM.conn 2 cxI cxP (lastP stop₁ after₂) U := P.2
    obtain ⟨-, hp₁, B₁, hp₂, B₂⟩ := h'
    have b₃ : stop₁.2.b.cold = [3, 1] := by
      rw [realizes_bearer B₁.2.1]
      exact cold_after_one hp₁
    cases after₂ with
    | nil => exact hp₂
    | cons z₂ r₂ =>
      cases r₂ with
      | cons _ _ => exact hp₂.2
      | nil =>
        have b₄ : z₂.2.b.cold = [3, 1] := by
          rw [shared_bearer hp₂.1]
          exact b₃
        have b₅ : U.2.b.cold = [3, 1] := by
          rw [realizes_bearer B₂.2.1]
          exact b₄
        rw [hU'] at b₅
        exact cold_ne b₅

/-! ## The junction between two operations at one instant -/

/-- A same-key re-choice of the intermediate between the two operations at `t = 1`: the passive junction
on branches `(2, 2)` at the original reference `6`. -/
def mP' : JJ := (solve βi 12, solve βB 6)

/-- **The junction between two operations at one instant is fixed as well.**  Re-choosing `mP` by the
same-key present `mP'` gives the same recorded readouts and no joined history: the re-split's target has
branches `(3, 1)`.  (Adapted from the separated review, finding A-14, probe P04.) -/
theorem intermediate_not_rechoosable :
    thermalM.conn.key mP' = thermalM.conn.key mP ∧ mP' ≠ mP ∧
      keysOf thermalM.conn.key (pA₁ 1) [⟨[mP', pC₂ 1], pC₂ 2⟩, wt₂] =
        keysOf thermalM.conn.key (pA₁ 1) wits ∧
      ¬ SchedJoin thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 (cPair (common cwI cwP))
        (jointStages stages) (pA₁ 0) (pA₁ 1) [⟨[mP', pC₂ 1], pC₂ 2⟩, wt₂] := by
  have hk : thermalM.conn.key mP' = thermalM.conn.key mP := Prod.ext rfl (key_BC 6)
  refine ⟨hk, ?_, ?_, ?_⟩
  · intro h
    exact βB_ne_βC (congrArg (fun x : JJ => x.2.b) h)
  · show [(thermalM.conn.key (pA₁ 1), [thermalM.conn.key mP', thermalM.conn.key (pC₂ 1)]),
        (thermalM.conn.key (pC₂ 2), [thermalM.conn.key (pE₃ 2)])] =
      [(thermalM.conn.key (pA₁ 1), [thermalM.conn.key mP, thermalM.conn.key (pC₂ 1)]),
        (thermalM.conn.key (pC₂ 2), [thermalM.conn.key (pE₃ 2)])]
    rw [hk]
  · intro h
    have e₁ : thermalM.conn.SEv (MOp.pass jr) (pA₁ 1) mP' := h.2.1.1
    have hb : mP'.2.b = pUpd jr (pA₁ 1).2.b := pass_bearer e₁
    exact cold_ne (congrArg Bearer.cold hb)

end

end ASIInterp.Dynamics.Schedule.ThermalUnshared
