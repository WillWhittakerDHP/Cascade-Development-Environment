import ASIDyn.Dynamics03.Interp.ThermalMixed

/-!
# ASIDyn.Dynamics03.Interp.ThermalExchange — a lawful order swap, and an order that cannot be swapped

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 interpretation: the two discriminating witnesses for `ASIDyn.Dynamics03.Math.Exchange`.

## 1. A lawful order swap (`resplit` against the shared `addCold 1`)

Start `x₀ = pA₁ 1`: initiator at reference `12` (temperature `6`), passive junction with branches `(1, 3)` at
reference `6`.  Edit `jr = resplit [3, 1]` (the same total `4`).  Shared operation `op = addCold 1` (`6 → 4`).
Final present `yP`: initiator with two branches at `12`, passive junction with branches `(3, 1)` at reference `4`.

* `idleFirst_pos` : `x₀ —resplit→ mP —addCold→ yP` with `mP` = branches `(3, 1)` at reference `6`;
* `sharedFirst_pos` : `x₀ —addCold→ nP —resplit→ yP` with `nP = pA₂ 1` = branches `(1, 3)` at reference `4`.

Both are established on the actual presents.  `sharedFirst_by_exchange` and `idleFirst_by_exchange` obtain each from
the other through the generic exchange theorems, supplying only the alternate intermediate completion (the guard is
stable because it does not read the reference); `pos_mid_unique` pins the intermediates.
`resplit_operative`: the edit changes the branch heat flows (`(12/5, 4/5)` against `(4/5, 12/5)`) and leaves the
passive key, hence the connector value, unchanged.  So at the retained joint key the re-split's event piece is a
STUTTER (`resplit_key_silent`) and the after-profile is literally Dynamics01's (`resplit_is_key_stutter`); the two
orders have different intermediate readouts (`pos_mid_readouts_differ`) only because the initiator moved.
`resplit_always_exchanges`, `resplit_always_exchanges'`: in this model the re-split exchanges with EVERY shared
operation from EVERY start, both ways (it does not change the references at which the bearer can be formed).
`posI`, `posS`, `wordI`, `wordS`, `pos_runs`: the two orders of the re-split swap as realized two-event histories
with the same segments on `[0, 1]` and `[1, 2]`, the same instant `1` and the same actual endpoints, and as timed
runs.  `exchanged_replay_instance`: the exchanged history replayed from Dynamics01's other start `xB`.

### 1b. A key-visible lawful swap (`widen (-1) 200` against the shared `addCold 1`)

`visible_exchange`: from `x₀`, widening `[0, 100]` to `[-1, 200]` and the shared `addCold 1` reach the same final
present in both orders, and here the edit's event piece is NOT a stutter: the joint key changes across it on both
routes.  This swap is proved at route level only; it has no timed-history form here.

## 2. An order that cannot be swapped (`widen` must precede the shared `addCold 1`)

Start `xX`: passive range `[5, 100]` at reference `6`.  Edit `jw = widen 0 100`.  The shared operation would supply
the new reference `4`.

* `idleFirst_widen` : `xX —widen→ pA₁ 1 —addCold→ pA₂ 1` (the second step is Dynamics01's witnessed event);
* `sharedFirst_blocked_widen` : NO shared-first route leaves `xX`, to any endpoint, through Dynamics01's
  `blocked_reformation`;
* `blocked_cause` : of the shared-first premises, the edit's guard HOLDS at the new reference, the completion of
  the ORIGINAL bearer at `4` does NOT exist (`4 ∉ [5, 100]`), and the completion of the WIDENED bearer at `4` does.
  The failure is the passive formation guard.
* `widen_order_sensitive` : the generic `order_sensitive` instantiated.
* `blocked_at_key`, `shared_after_keyX_unrealizable`, `exchanged_word_unrealizable` : ANY word that begins with a
  segment ending at the key of `xX` followed by the shared `addCold 1` has no realization, from any start, to any
  end, whatever its interval, the event's time and readouts and the WHOLE tail.  The range is retained by the key,
  so the obstruction travels with the supplied profile; the widening plays no part in this proof.  The exchanged
  word is the special case.  The supplied order is realized (`ThermalMixed.mixA`).
* `other_shared_from_xX`, `no_init_from_xX`, `completion_alone_blocks` : the start is not dead (the smaller shared
  operation `addCold (2/5)`, which supplies exactly `5`, has an event from `xX`); the initiator-alone `addCold 1` is
  no way round; and the block restated through the generic theorem.

Scope.  Quasi-static witnesses under the declared laws of `ThermalJunction` and `ThermalMixed`.  The widening law,
including what it carries (hot conductance, every cold branch, the reference, and with them the temperature), is an
example premise.  No claim about physical installation, general reachability or continuity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics

noncomputable section

/-! ## 1. A lawful order swap -/

/-- The re-split operation: prescribed branches `(3, 1)`. -/
def jr : PEd := PEd.resplit [3, 1]

/-- The start: Dynamics01's joint present just before its event. -/
def x₀ : Junction × Junction := (solve βi 12, solve βA 6)

/-- Idle-first intermediate: the passive junction re-split at the original reference `6`. -/
def mP : Junction × Junction := (solve βi 12, solve βC 6)

/-- Shared-first intermediate: Dynamics01's joint present just after its event. -/
def nP : Junction × Junction := (solve (βi.add 1) 12, solve βA 4)

/-- The common final present: initiator with two cold branches, passive junction re-split, at reference `4`. -/
def yP : Junction × Junction := (solve (βi.add 1) 12, solve βC 4)

theorem jr_pos : ∀ g ∈ ([3, 1] : List ℝ), 0 < g := by
  intro g hg
  rcases List.mem_cons.1 hg with e | hg
  · rw [e]
    norm_num
  rcases List.mem_cons.1 hg with e | hg
  · rw [e]
    norm_num
  · cases hg

theorem jr_sum : ([3, 1] : List ℝ).sum = βA.G := by
  rw [βA_G]
  norm_num

/-- The re-split bearer. -/
theorem βA_resplit : βA.resplit [3, 1] = βC := rfl

theorem x₀_formed : thermalM.conn.Φ x₀ := x1_formed

theorem nP_formed : thermalM.conn.Φ nP := y1_formed

theorem mP_formed : thermalM.conn.Φ mP :=
  pair_formed βi_inst βC_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num) event_values.1.symm

theorem yP_formed : thermalM.conn.Φ yP :=
  pair_formed βi'_inst βC_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num) event_values.2.1.symm

/-- The re-split of the `(1, 3)` junction at any reference in its range. -/
theorem resplit_AC {r : ℝ} (h1 : 0 ≤ r) (h2 : r ≤ 100) : PRel jr (solve βA r) (solve βC r) :=
  resplit_intro (cs := [3, 1]) (x := solve βA r) jr_pos jr_sum (solve_formed βA_inst h1 h2)

/-- The passive-alone re-split at the original reference `6`. -/
theorem resplit_first : thermalM.conn.SEv (MOp.pass jr) x₀ mP :=
  (thermalM.sev_pass_iff jr x₀ mP).2
    ⟨⟨resplit_AC (by norm_num) (by norm_num), rfl⟩, x₀_formed, mP_formed⟩

/-- The passive-alone re-split at the new reference `4`. -/
theorem resplit_second : thermalM.conn.SEv (MOp.pass jr) nP yP :=
  (thermalM.sev_pass_iff jr nP yP).2
    ⟨⟨resplit_AC (by norm_num) (by norm_num), rfl⟩, nP_formed, yP_formed⟩

/-- The shared operation from the re-split intermediate: the passive junction re-forms on its `(3, 1)` bearer. -/
theorem shared_second : thermalM.conn.SEv (MOp.shared op) mP yP := by
  have hT : (solve (βi.add 1) 12).T = 4 := event_values.2.1
  have h : thermal.conn.SEv op (solve βi 12, solve βC 6)
      (solve (βi.add 1) 12, solve βC (solve (βi.add 1) 12).T) :=
    sev_addCold (g := 1) one_pos mP_formed
      (by show (0 : ℝ) ≤ (solve (βi.add 1) 12).T; rw [hT]; norm_num)
      (by show (solve (βi.add 1) 12).T ≤ (100 : ℝ); rw [hT]; norm_num)
  rw [hT] at h
  exact h

/-- The shared operation from the original start: Dynamics01's witnessed event. -/
theorem shared_first : thermalM.conn.SEv (MOp.shared op) x₀ nP := ev_lit

/-- **Idle first, on the actual presents**: re-split at reference `6`, then the shared operation. -/
theorem idleFirst_pos : thermalM.IdleFirst op jr x₀ yP mP := ⟨resplit_first, shared_second⟩

/-- **Shared first, on the actual presents**: the shared operation, then the re-split at reference `4`. -/
theorem sharedFirst_pos : thermalM.SharedFirst op jr x₀ yP nP := ⟨shared_first, resplit_second⟩

/-- The value supplied at the final present is `4`. -/
theorem sup_yP : thermalW.sup yP.1 = 4 := event_values.2.1

/-- **The shared-first route by the generic exchange.**  From the idle-first route, the frame condition on the guard
and ONE constituent premise — the original `(1, 3)` bearer has a completion at the new reference `4` — the generic
theorem gives a shared-first route to the same final present. -/
theorem sharedFirst_by_exchange :
    ∃ n, thermalM.SharedFirst op jr x₀ yP n ∧ n.1 = yP.1 ∧ n.2.b = βA ∧ n.2.ref = 4 := by
  have hsolv : jReform.Solv Junction.Formed βA (thermalW.sup yP.1) := by
    rw [sup_yP]
    exact ⟨solve βA 4, solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩
  obtain ⟨n, hn, h1, h2, h3⟩ :=
    Mixed.exchange_to_sharedFirst_of_frame thermalM_editLaw (pEdit_guardFrame jr) idleFirst_pos hsolv
  exact ⟨n, hn, h1, h2, h3.trans sup_yP⟩

/-- **The idle-first route by the generic exchange**, from the shared-first route and ONE constituent premise: the
re-split `(3, 1)` bearer has a completion at the original reference `6`. -/
theorem idleFirst_by_exchange :
    ∃ m, thermalM.IdleFirst op jr x₀ yP m ∧ m.1 = x₀.1 ∧ m.2.b = βC ∧ m.2.ref = 6 := by
  have hsolv : jReform.Solv Junction.Formed (pEdit.upd jr βA) (6 : ℝ) :=
    ⟨solve βC 6, solve_formed βC_inst (by show (0 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩
  exact Mixed.exchange_to_idleFirst_of_frame thermalM_editLaw (pEdit_guardFrame jr) sharedFirst_pos hsolv

/-- The intermediates of the two orders are the named presents, and no others (determinate passive formation). -/
theorem pos_mid_unique {m n : Junction × Junction} (hm : thermalM.IdleFirst op jr x₀ yP m)
    (hn : thermalM.SharedFirst op jr x₀ yP n) : m = mP ∧ n = nP :=
  ⟨Mixed.IdleFirst.mid_unique thermalM_editLaw thermalW_det idleFirst_pos hm,
    Mixed.SharedFirst.mid_unique thermalW_det sharedFirst_pos hn⟩

/-- **The edit has an operative effect and leaves the connector value alone.**  After both events the branch heat
flows are `(12/5, 4/5)`; without the edit they are `(4/5, 12/5)`.  The passive presents differ, their keys do not,
and the passive reference is the supplied `4` in both. -/
theorem resplit_operative :
    yP.2.flows = [12 / 5, 4 / 5] ∧ nP.2.flows = [4 / 5, 12 / 5] ∧ yP.2 ≠ nP.2 ∧ yP.2.key = nP.2.key ∧
      yP.2.ref = 4 ∧ nP.2.ref = 4 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · show [3 * (solve βC 4).T, 1 * (solve βC 4).T] = [12 / 5, 4 / 5]
    rw [TC]
    norm_num
  · show [1 * (solve βA 4).T, 3 * (solve βA 4).T] = [4 / 5, 12 / 5]
    rw [TA]
    norm_num
  · intro h
    have h1 : ([3, 1] : List ℝ) = [1, 3] := congrArg (fun x : Junction => x.b.cold) h
    have h2 : (3 : ℝ) = 1 := (List.cons.inj h1).1
    norm_num at h2
  · exact (key_eq_iff _ _).2
      ⟨⟨rfl, by show βC.G = βA.G; rw [βC_G, βA_G], rfl, rfl⟩, rfl,
        by show (solve βC 4).T = (solve βA 4).T; rw [TC, TA]⟩

/-- The re-split is invisible at the joint key: an event piece whose two readouts are equal. -/
theorem resplit_key_silent : thermalM.conn.key mP = thermalM.conn.key x₀ ∧ thermalM.conn.key yP = thermalM.conn.key nP := by
  have k6 : (solve βC 6).key = (solve βA 6).key :=
    (key_eq_iff _ _).2 ⟨⟨rfl, by show βC.G = βA.G; rw [βC_G, βA_G], rfl, rfl⟩, rfl, by rw [TC, TA]⟩
  exact ⟨Prod.ext rfl k6, Prod.ext rfl resplit_operative.2.2.2.1⟩

/-- **The two orders have different intermediate readouts**: the initiator's temperature is `6` at the idle-first
intermediate and `4` at the shared-first one. -/
theorem pos_mid_readouts_differ : thermalM.conn.key mP ≠ thermalM.conn.key nP := by
  intro h
  have h1 : (solve βi 12).T = (solve (βi.add 1) 12).T := congrArg (fun k : JKey × JKey => k.1.T) h
  rw [event_values.1, event_values.2.1] at h1
  norm_num at h1

/-! ### The swap in a timed history -/

/-- The joint segment after the events, on the re-split passive bearer. -/
def pC₂ : ℝ → Junction × Junction := pairSeg (βi.add 1) βC h₂

theorem pC₂_adm : thermalM.conn.dyn.L.Adm 1 2 pC₂ := by
  show thermal.conn.dyn.L.Adm 1 2 (pairSeg (βi.add 1) βC h₂)
  exact pairSeg_adm βi'_inst βC_inst h₂
    (fun t h1 h2 => by
      have e : h₂ t = 9 + 3 * t := rfl
      show (0 : ℝ) ≤ h₂ t ∧ h₂ t ≤ 100
      rw [e]
      constructor <;> linarith)
    (fun t h1 h2 => by
      have e : (solve (βi.add 1) (h₂ t)).T = (9 + 3 * t) / 3 := by
        rw [Ti']
        rfl
      show (0 : ℝ) ≤ (solve (βi.add 1) (h₂ t)).T ∧ (solve (βi.add 1) (h₂ t)).T ≤ 100
      rw [e]
      constructor <;> linarith)

theorem pC₂_one : pC₂ 1 = yP := by
  have e1 : h₂ 1 = 12 := by norm_num [h₂]
  have e2 : (12 : ℝ) / 3 = 4 := by norm_num
  show (solve (βi.add 1) (h₂ 1), solve βC (solve (βi.add 1) (h₂ 1)).T) = (solve (βi.add 1) 12, solve βC 4)
  rw [e1, Ti', e2]

/-- The retained profile after the events. -/
def qC₂ : ℝ → JKey × JKey := fun t => thermalM.conn.key (pC₂ t)

/-- **At the retained key the re-split is a stutter**: the after-profile on the re-split bearer is literally
Dynamics01's after-profile `qA₂`.  (Adopted from the separated review, probe P6.) -/
theorem resplit_is_key_stutter : qC₂ = qA₂ := by
  funext t
  show thermalM.conn.key (pC₂ t) = thermal.conn.key (pA₂ t)
  refine Prod.ext rfl ?_
  show (solve βC (solve (βi.add 1) (h₂ t)).T).key = (solve βA (solve (βi.add 1) (h₂ t)).T).key
  exact (key_eq_iff _ _).2 ⟨⟨rfl, by show βC.G = βA.G; rw [βC_G, βA_G], rfl, rfl⟩, rfl, by rw [TC, TA]⟩

/-- **Idle first, as a timed history**: Dynamics01's first segment on `[0, 1]`; at `t = 1` the re-split and then the
shared operation; the segment on `[1, 2]`. -/
theorem posI :
    SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qA₁ qC₂ (MOp.pass jr)
      (MOp.shared op) (pA₁ 0) pA₁ pC₂ mP := by
  have e1 : thermalM.conn.SEv (MOp.pass jr) (pA₁ 1) mP := by
    rw [pA₁_one]
    exact resplit_first
  have e2 : thermalM.conn.SEv (MOp.shared op) mP (pC₂ 1) := by
    rw [pC₂_one]
    exact shared_second
  exact ⟨zero_le_one, one_le_two, pA₁_adm, rfl, fun _ _ _ => rfl, e1, e2, pC₂_adm, fun _ _ _ => rfl⟩

/-- **Shared first, as a timed history**: the SAME two segments, the same instant, the same actual endpoints; the
two events in the other order through the other intermediate. -/
theorem posS :
    SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qA₁ qC₂ (MOp.shared op)
      (MOp.pass jr) (pA₁ 0) pA₁ pC₂ nP := by
  have e1 : thermalM.conn.SEv (MOp.shared op) (pA₁ 1) nP := by
    rw [pA₁_one]
    exact shared_first
  have e2 : thermalM.conn.SEv (MOp.pass jr) nP (pC₂ 1) := by
    rw [pC₂_one]
    exact resplit_second
  exact posI.swap e1 e2

/-- The same swap obtained from the generic word-level exchange, with its two constituent premises read at the
actual event endpoints. -/
theorem posS_by_exchange :
    ∃ n, SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qA₁ qC₂ (MOp.shared op)
        (MOp.pass jr) (pA₁ 0) pA₁ pC₂ n ∧ n.1 = (pC₂ 1).1 := by
  have hb : (pA₁ 1).2.b = βA := by
    rw [pA₁_one]
    rfl
  have hsup : thermalW.sup (pC₂ 1).1 = 4 := by
    rw [pC₂_one]
    exact sup_yP
  have hsolv : jReform.Solv Junction.Formed (jReform.bearer (pA₁ 1).2) (thermalW.sup (pC₂ 1).1) := by
    show jReform.Solv Junction.Formed (pA₁ 1).2.b (thermalW.sup (pC₂ 1).1)
    rw [hb, hsup]
    exact ⟨solve βA 4, solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩
  have hg : pEdit.guard jr (jReform.bearer (pA₁ 1).2) (thermalW.sup (pC₂ 1).1) := by
    show pGuard jr (pA₁ 1).2.b (thermalW.sup (pC₂ 1).1)
    rw [hb]
    exact ⟨jr_pos, jr_sum⟩
  obtain ⟨n, hn, h1, -, -⟩ := Mixed.sees_exchange_to_sharedFirst thermalM_editLaw posI hsolv hg
  exact ⟨n, hn, h1⟩

/-- The supplied word of the idle-first order. -/
def wordI : List (OpPiece ℝ (JKey × JKey) (MOp JOp JOp PEd)) :=
  seesWord 0 1 2 qA₁ qC₂ (MOp.pass jr) (MOp.shared op) (thermalM.conn.key mP)

/-- The supplied word of the shared-first order: the same segment pieces and event time, the two event pieces in
the other order, the other intermediate readout. -/
def wordS : List (OpPiece ℝ (JKey × JKey) (MOp JOp JOp PEd)) :=
  seesWord 0 1 2 qA₁ qC₂ (MOp.shared op) (MOp.pass jr) (thermalM.conn.key nP)

/-- Both words are realized from the same start to the same end; that start and end are joined by a timed run of
the mixed dynamics over `[0, 2]` (a `Run` records endpoints only, so it is ONE statement for both orders); and the
words differ in the order of the events and in the intermediate readout. -/
theorem pos_runs :
    OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key wordI (pA₁ 0) (pC₂ 2) ∧
      OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key wordS (pA₁ 0) (pC₂ 2) ∧
      Run thermalM.conn.dyn 0 2 (pA₁ 0) (pC₂ 2) ∧
      opsOf wordI = [(1, MOp.pass jr), (1, MOp.shared op)] ∧
      opsOf wordS = [(1, MOp.shared op), (1, MOp.pass jr)] ∧
      thermalM.conn.key mP ≠ thermalM.conn.key nP :=
  ⟨posI.realizes, posS.realizes, posI.run thermalM.conn.labels, rfl, rfl, pos_mid_readouts_differ⟩

/-- **The exchanged history replayed from another start** (`Mixed.exchanged_replay` in the thermal model): from
Dynamics01's other start `xB` — initiator split `(1/2, 1/2)`, passive split `(2, 2)` — the shared-first history is
realized with the same profiles, the same instant, the exchanged order and the alternate intermediate readout.
(Adopted from the separated review, probe P6.) -/
theorem exchanged_replay_instance :
    ∃ (n : Junction × Junction) (p₁' p₂' : ℝ → Junction × Junction) (n' : Junction × Junction),
      SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qA₁ qC₂ (MOp.shared op)
          (MOp.pass jr) (pA₁ 0) pA₁ pC₂ n ∧
        SEESReal thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key 0 1 2 qA₁ qC₂ (MOp.shared op)
          (MOp.pass jr) xB p₁' p₂' n' ∧
        thermalM.conn.key n' = thermalM.conn.key n ∧
        thermalM.conn.key (p₂' 2) = thermalM.conn.key (pC₂ 2) ∧ Run thermalM.conn.dyn 0 2 xB (p₂' 2) := by
  have hb : (pA₁ 1).2.b = βA := by
    rw [pA₁_one]
    rfl
  have hsup : thermalW.sup (pC₂ 1).1 = 4 := by
    rw [pC₂_one]
    exact sup_yP
  have hsolv : jReform.Solv Junction.Formed (jReform.bearer (pA₁ 1).2) (thermalW.sup (pC₂ 1).1) := by
    show jReform.Solv Junction.Formed (pA₁ 1).2.b (thermalW.sup (pC₂ 1).1)
    rw [hb, hsup]
    exact ⟨solve βA 4, solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩
  have hg : pEdit.guard jr (jReform.bearer (pA₁ 1).2) (thermalW.sup (pC₂ 1).1) := by
    show pGuard jr (pA₁ 1).2.b (thermalW.sup (pC₂ 1).1)
    rw [hb]
    exact ⟨jr_pos, jr_sum⟩
  exact Mixed.exchanged_replay thermalM_editLaw initDyn_segFit passEdDyn_segFit posI hsolv hg
    (thermalW_opFitAt op) (pEd_pfit jr) xB xB_formed xB_key

/-! ### The re-split exchanges with every shared operation, from every start -/

/-- **A law-level statement for the re-split.**  In the declared thermal model EVERY idle-first route "re-split,
then any shared operation", from any start, with any prescribed branches, has a shared-first counterpart to the same
final present: the re-split does not change the references at which the bearer can be formed, and its guard does not
read the reference.  (Adopted from the separated review, probe P6.) -/
theorem resplit_always_exchanges (o : JOp) (cs : List ℝ) {x y m : Junction × Junction}
    (h : thermalM.IdleFirst o (PEd.resplit cs) x y m) : ∃ n, thermalM.SharedFirst o (PEd.resplit cs) x y n := by
  have hx2 : x.2.Formed := ((thermalM_Φ_iff x).1 h.1.pre).2.1
  obtain ⟨z, hz, hb, hr⟩ := h.enables thermalM_editLaw
  have hb' : z.b = x.2.b.resplit cs := hb
  have hrng := hz.range
  rw [hb'] at hrng
  have hsolv : jReform.Solv Junction.Formed (jReform.bearer x.2) (thermalW.sup y.1) :=
    ⟨solve x.2.b z.ref, solve_formed hx2.1 hrng.1 hrng.2, rfl, hr⟩
  obtain ⟨n, hn, -⟩ :=
    Mixed.exchange_to_sharedFirst_of_frame thermalM_editLaw (pEdit_guardFrame (PEd.resplit cs)) h hsolv
  exact ⟨n, hn⟩

/-- And the converse direction, likewise for every start, operation and prescribed branches. -/
theorem resplit_always_exchanges' (o : JOp) (cs : List ℝ) {x y n : Junction × Junction}
    (h : thermalM.SharedFirst o (PEd.resplit cs) x y n) : ∃ m, thermalM.IdleFirst o (PEd.resplit cs) x y m := by
  have hx2 : x.2.Formed := ((thermalM_Φ_iff x).1 h.1.pre).2.1
  obtain ⟨-, -, -, -, hg, -⟩ := (Mixed.sharedFirst_iff thermalM_editLaw o (PEd.resplit cs) x y).1 ⟨n, h⟩
  have hg' : (∀ g ∈ cs, 0 < g) ∧ cs.sum = x.2.b.G := hg
  have hsolv :
      jReform.Solv Junction.Formed (pEdit.upd (PEd.resplit cs) (jReform.bearer x.2)) (jReform.ref x.2) :=
    ⟨solve (x.2.b.resplit cs) x.2.ref,
      solve_formed (β := x.2.b.resplit cs) ⟨hx2.1.1, hg'.1⟩ hx2.2.1 hx2.2.2.1, rfl, rfl⟩
  obtain ⟨m, hm, -⟩ :=
    Mixed.exchange_to_idleFirst_of_frame thermalM_editLaw (pEdit_guardFrame (PEd.resplit cs)) h hsolv
  exact ⟨m, hm⟩

/-! ## 1b. A key-visible lawful swap -/

/-- A widening that keeps reference `4` and reference `6` inside the range: `[0, 100]` to `[-1, 200]`. -/
def jv : PEd := PEd.widen (-1) 200

/-- The common final present of the key-visible swap. -/
def yV : Junction × Junction := (solve (βi.add 1) 12, solve (βA.rerange (-1) 200) 4)

theorem βV_inst : (βA.rerange (-1) 200).Inst := βA_inst

theorem yV_formed : thermalM.conn.Φ yV :=
  pair_formed βi'_inst βV_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num)
    (by show (-1 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 200; norm_num) event_values.2.1.symm

/-- **A lawful swap whose edit is visible at the joint key.**  From `x₀`, the widening to `[-1, 200]` and the shared
`addCold 1` reach `yV` in both orders (the idle-first route from the characterization, the shared-first route from
the generic exchange).  The widening's event piece changes the joint key on both routes, and the two intermediate
readouts differ.  (Adopted from the separated review, probe P6.) -/
theorem visible_exchange :
    ∃ m n, thermalM.IdleFirst op jv x₀ yV m ∧ thermalM.SharedFirst op jv x₀ yV n ∧
      thermalM.conn.key m ≠ thermalM.conn.key x₀ ∧ thermalM.conn.key yV ≠ thermalM.conn.key n ∧
      thermalM.conn.key m ≠ thermalM.conn.key n := by
  have hop : OpRel op x₀.1 yV.1 := shared_first.1
  have hsolvI : jReform.Solv Junction.Formed (pEdit.upd jv (jReform.bearer x₀.2)) (jReform.ref x₀.2) :=
    ⟨solve (βA.rerange (-1) 200) 6,
      solve_formed βV_inst (by show (-1 : ℝ) ≤ 6; norm_num) (by show (6 : ℝ) ≤ 200; norm_num), rfl, rfl⟩
  have hgI : pEdit.guard jv (jReform.bearer x₀.2) (jReform.ref x₀.2) := by
    show (-1 : ℝ) ≤ 0 ∧ (100 : ℝ) ≤ 200
    constructor <;> norm_num
  obtain ⟨m, hm⟩ := (Mixed.idleFirst_iff thermalM_editLaw op jv x₀ yV).2
    ⟨hop, x₀_formed, yV_formed, hgI, hsolvI, rfl⟩
  have hsup : thermalW.sup yV.1 = 4 := event_values.2.1
  have hsolvS : jReform.Solv Junction.Formed (jReform.bearer x₀.2) (thermalW.sup yV.1) := by
    rw [hsup]
    exact ⟨solve βA 4, solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩
  obtain ⟨n, hn, hn1, hnb, -⟩ :=
    Mixed.exchange_to_sharedFirst_of_frame thermalM_editLaw (pEdit_guardFrame jv) hm hsolvS
  obtain ⟨-, hmb, -⟩ := hm.mid thermalM_editLaw
  refine ⟨m, n, hm, hn, ?_, ?_, ?_⟩
  · intro e
    have h1 : m.2.b.lo = x₀.2.b.lo := congrArg (fun k : JKey × JKey => k.2.lo) e
    have hmb' : m.2.b = βA.rerange (-1) 200 := hmb
    rw [hmb'] at h1
    have h2 : (-1 : ℝ) = 0 := h1
    norm_num at h2
  · intro e
    have h1 : yV.2.b.lo = n.2.b.lo := congrArg (fun k : JKey × JKey => k.2.lo) e
    have hnb' : n.2.b = βA := hnb
    rw [hnb'] at h1
    have h2 : (-1 : ℝ) = 0 := h1
    norm_num at h2
  · refine Mixed.mid_key_ne thermalM_editLaw hm hn ?_
    intro e
    have h1 : (solve (βi.add 1) 12).T = (solve βi 12).T := congrArg JKey.T e
    rw [event_values.1, event_values.2.1] at h1
    norm_num at h1

/-! ## 2. An order that cannot be swapped -/

/-- **Idle first**: the widening at reference `6`, then Dynamics01's witnessed shared event. -/
theorem idleFirst_widen : thermalM.IdleFirst op jw xX nP x₀ := ⟨widen_lit, shared_first⟩

/-- **The shared-first order is blocked at the original formed start**: no shared-first route leaves `xX`, to any
endpoint.  The shared operation has no event there (Dynamics01's `blocked_reformation`). -/
theorem sharedFirst_blocked_widen : ¬ ∃ n y, thermalM.SharedFirst op jw xX y n := by
  rintro ⟨n, y, hs, -⟩
  exact blocked_reformation.2.2 ⟨n, hs⟩

/-- The initiating junction's operation IS locally available at `xX`: the block is not the initiator's guard. -/
theorem blocked_op_available : ∃ y₁, OpRel op xX.1 y₁ := blocked_reformation.2.1

/-- The original `(1, 3)` bearer with range `[5, 100]` has no completion at reference `4`. -/
theorem not_solv_X4 : ¬ jReform.Solv Junction.Formed βX (4 : ℝ) := by
  rintro ⟨y, hy, hb, hr⟩
  have hb' : y.b = βX := hb
  have hr' : y.ref = 4 := hr
  have h := hy.range.1
  rw [hb', hr'] at h
  have h' : (5 : ℝ) ≤ 4 := h
  norm_num at h'

/-- **The cause of the block is the passive formation guard.**  Of the constituent premises of a shared-first route
from `xX` to `nP`: the edit's guard HOLDS at the newly supplied reference; the original bearer has NO completion
there; the widened bearer has one. -/
theorem blocked_cause :
    pEdit.guard jw (jReform.bearer xX.2) (thermalW.sup nP.1) ∧
      ¬ jReform.Solv Junction.Formed (jReform.bearer xX.2) (thermalW.sup nP.1) ∧
      jReform.Solv Junction.Formed (pEdit.upd jw (jReform.bearer xX.2)) (thermalW.sup nP.1) := by
  have hsup : thermalW.sup nP.1 = 4 := event_values.2.1
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ 5 ∧ (100 : ℝ) ≤ 100
    constructor <;> norm_num
  · rw [hsup]
    exact not_solv_X4
  · rw [hsup]
    exact ⟨solve βA 4, solve_formed βA_inst (by show (0 : ℝ) ≤ 4; norm_num) (by show (4 : ℝ) ≤ 100; norm_num),
      rfl, rfl⟩

/-- **Order sensitivity**, through the generic theorem: the idle-first route exists, the shared-first route to the
same present does not, and the widened bearer is solvable at the new reference. -/
theorem widen_order_sensitive :
    (∃ m, thermalM.IdleFirst op jw xX nP m) ∧ (¬ ∃ n, thermalM.SharedFirst op jw xX nP n) ∧
      jReform.Solv Junction.Formed (pEdit.upd jw (jReform.bearer xX.2)) (thermalW.sup nP.1) :=
  Mixed.order_sensitive thermalM_editLaw idleFirst_widen blocked_cause.2.1

/-- **The obstruction is carried by the key.**  At every joint present with the key of `xX` the shared
operation has no event: the range `[5, 100]` is retained, and replay at the key (`thermal_opFitAt`) would transport
an event back to `xX`. -/
theorem blocked_at_key {x' : Junction × Junction} (hk : thermal.conn.key x' = thermal.conn.key xX) :
    ¬ ∃ y, thermal.conn.SEv op x' y := by
  rintro ⟨y, hy⟩
  obtain ⟨y', hy', -⟩ := thermal_opFitAt op x' y xX hy xX_formed hk.symm
  exact blocked_reformation.2.2 ⟨y', hy'⟩

/-- **Nothing can follow that profile with the shared operation.**  Any word that begins with a segment ending at
the key of `xX` followed by the shared `addCold 1` — whatever its interval, its profile elsewhere, the event's time
and readouts and the WHOLE tail — is realized from no start, to no end.  The widening plays no part.  (Adopted from
the separated review, probe P5.) -/
theorem shared_after_keyX_unrealizable (a b t : ℝ) (q : ℝ → JKey × JKey)
    (hq : q b = thermalM.conn.key xX) (k l : JKey × JKey)
    (ms : List (OpPiece ℝ (JKey × JKey) (MOp JOp JOp PEd))) (x y : Junction × Junction) :
    ¬ OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (OpPiece.seg a b q :: OpPiece.evt t (MOp.shared op) k l :: ms) x y := by
  rintro ⟨p, hab, -, -, hag, z, hE, -, -, -⟩
  have hk : thermal.conn.key (p b) = thermal.conn.key xX := (hag b hab (le_refl b)).trans hq
  have hev : thermal.conn.SEv op (p b) z := hE
  exact blocked_at_key hk ⟨z, hev⟩

/-- **The exchanged word has no realization.**  After the supplied first profile `qX₁`, the word with the shared
operation BEFORE the widening is realized from no start, to no end, whatever the second profile and the
intermediate readout.  It is the special case of `shared_after_keyX_unrealizable`.  (The supplied order is
realized: `mixA`.) -/
theorem exchanged_word_unrealizable (q₂ : ℝ → JKey × JKey) (km : JKey × JKey) (x y : Junction × Junction) :
    ¬ OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
      (seesWord 0 1 2 qX₁ q₂ (MOp.shared op) (MOp.pass jw) km) x y :=
  shared_after_keyX_unrealizable 0 1 1 qX₁
    (by show thermalM.conn.key (pX₁ 1) = thermalM.conn.key xX; rw [pX₁_one]) _ _ _ x y

/-- The supplied order and its exchange, side by side: the same first profile, the same instant, the same two
operations; one order is realized, the other is not. -/
theorem widen_word_contrast :
    (∃ x y, OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
        (seesWord 0 1 2 qX₁ qA₂ (MOp.pass jw) (MOp.shared op) (thermalM.conn.key (pA₁ 1))) x y) ∧
      ∀ (q₂ : ℝ → JKey × JKey) (km : JKey × JKey) (x y : Junction × Junction),
        ¬ OpRealizes thermalM.conn.dyn thermalM.conn.SEv thermalM.conn.key
          (seesWord 0 1 2 qX₁ q₂ (MOp.shared op) (MOp.pass jw) km) x y :=
  ⟨⟨pX₁ 0, pA₂ 2, mixA.realizes⟩, exchanged_word_unrealizable⟩

/-- **The start is not dead.**  A smaller shared operation — `addCold (2/5)`, after which the initiator supplies
exactly `5` — does have a shared event from `xX`.  What blocks `addCold 1` is where it would send the passive
reference.  (Adopted from the separated review, probe P5.) -/
theorem other_shared_from_xX : ∃ n, thermalM.conn.SEv (MOp.shared (JOp.addCold (2 / 5))) xX n := by
  have hT : (solve (xX.1.b.add (2 / 5)) xX.1.ref).T = 5 := by
    norm_num [solve, Bearer.add, Bearer.G, xX, βi]
  have h := sev_addCold (g := 2 / 5) (by norm_num) xX_formed
    (by show (5 : ℝ) ≤ (solve (xX.1.b.add (2 / 5)) xX.1.ref).T; rw [hT])
    (by show (solve (xX.1.b.add (2 / 5)) xX.1.ref).T ≤ (100 : ℝ); rw [hT]; norm_num)
  exact ⟨_, h⟩

/-- **The initiator-alone `addCold 1` is no way round**: it has no event from `xX` either (the passive reference
would stay `6` while the supplied temperature became `4`).  (Adopted from the separated review, probe P5.) -/
theorem no_init_from_xX (n : Junction × Junction) : ¬ thermalM.conn.SEv (MOp.init op) xX n := by
  intro h
  have hop : OpRel (JOp.addCold 1) xX.1 n.1 := h.1
  have e : n.1 = solve (βi.add 1) 12 := op_det hop
  have hk : n.2 = xX.2 := h.2.1
  have hc : n.2.ref = n.1.T := ((thermalM_Φ_iff n).1 h.post).2.2
  rw [hk, e, event_values.2.1] at hc
  have h64 : (6 : ℝ) = 4 := hc
  norm_num at h64

/-- **The completion premise alone blocks the exchange**, through the generic theorem: the idle-first route exists,
the edit's guard holds at the new reference, the original bearer has no completion there, and there is no
shared-first route to the same final present. -/
theorem completion_alone_blocks :
    (∃ m, thermalM.IdleFirst op jw xX nP m) ∧
      pEdit.guard jw (jReform.bearer xX.2) (thermalW.sup nP.1) ∧
      ¬ jReform.Solv Junction.Formed (jReform.bearer xX.2) (thermalW.sup nP.1) ∧
      ¬ ∃ n, thermalM.SharedFirst op jw xX nP n :=
  ⟨⟨x₀, idleFirst_widen⟩, blocked_cause.1, blocked_cause.2.1,
    Mixed.sharedFirst_blocked thermalM_editLaw blocked_cause.2.1⟩

end

end ASIInterp.Dynamics.Thermal
