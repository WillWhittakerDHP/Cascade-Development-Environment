import ASIDyn.Dynamics15.Math.Attach
import ASIDyn.Dynamics14.Interp.Basin
import ASIDyn.Dynamics11.Interp.IdealReceiver

/-!
# ASIDyn.Dynamics15.Interp.Basin — the declared basin as the initiator of an ideal level receiver

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
An interpretation: a test of `ASIDyn.Dynamics15.Math.*` on the provisional Dynamics13 basin, read through the
Dynamics14 selectors, with the Dynamics11 ideal receiver attached.  Nothing here is a claim about a physical basin
or instrument; every statement is about the declared family.

## 1. The basin as a connected initiator (`basinConn`)

The basin present `{cap, mode, level}` is split into a level-bearing part `Tank = {cap, level}` and the outlet part
`Mode`.  `tankDyn ρ`: formed when `0 ≤ level ≤ cap`; segments formed throughout, capacity fixed, the SUPPLIED rate
bound `ρ` on the level (the inherited `ConstOn`, `RBoundLaw`); no events of its own.  `modeDyn`: every mode formed,
segments keep the mode.  Connector: none (`True`).  Participations: in `openOutlet` / `closeOutlet` the tank keeps
its present (formed before and after) and the outlet goes closed→opened / opened→closed; in `dump` (only when
`allowDump`) the tank level is set to `0` and the outlet is kept.  `basinConn ρ d : Conn Tank Mode ℝ Mode BOp`.

`fromBasin`, `toBasin` are `HistMap`s in both directions through `ofPres`, `toPres`, and `basin_roundtrip`,
`conn_roundtrip` show they are inverse on histories.  So the split recovers the declared basin exactly: formation,
the segment law and the typed switches (and `dump`) of `basin ρ d` (`ASIDyn.Dynamics13.Interp.Basin`), with the same
actual level and the same named event sides.  No basin bound is re-proved: every finding below is pulled back to an
inherited Dynamics13/14 finding along these maps.

## 2. The receiver

The Dynamics11 ideal receiver (`ASIDyn.Dynamics11.Interp.IdealReceiver`): installed offset `off` (its bearer),
reference `ref`, indication `ind`, formation `ind = ref + off`, segments keep the offset, completion law
`recvTotal`, determinate formation `recv_Det`.  The connector sets its reference to the tank level
(`outL k := k.1` on the native key `(level, mode)`).  `outer ρ d := recvNest (basinConn ρ d) _ outL recv`.

Outer channels `ochan`: `level` (tank level), `outlet` (mode), `ind` (receiver indication).

## 3. Results

| result | declaration |
|---|---|
| the indication follows the varying level during the opened interval: `ind = 10 − 2(t − 1) + β` for `1 < t < 3` | `attached_ind_interior` |
| level, outlet and indication on both sides of the opening (occurrence `0`) | `attached_open_sides` |
| **floor**: on every outer history of `outer 2 false` whose first level is `10`, the span `[0, 4]` is occupied and every indication read there is at least `2 +` the start offset | `attached_floor` (pulled back to Dynamics14 `floorTwo_determined`) |
| with `dump` allowed the floor is lost: the lifted Dynamics13 `dumped` case reads indication `β` at time `1` | `attached_dump_loses_floor`, `attached_floor_mixed` |
| a complete dump-free log restores it | `attached_floor_of_complete_log` (pulled back to `floor_restored_by_complete_log`) |
| **observational limit**: two permitted offsets give the same inner history and different indications | `two_offsets` |
| **completion limit**: a receiver whose law has no completion below reference `7` accepts the initial level `10` and admits no outer history over the inner witness, which reaches level `6` | `narrow_accepts_start`, `narrow_no_lift` |
| **adverse: pointwise readings vs one connected history** — on the model restricted by `logComplete witnessLog` (every operation that occurred is one of the witness's two; COMPLETENESS only, so the held case with no operation qualifies), at time `2` indication `10 + β` and indication `8 + β` are each read by an actual outer history; no actual outer history of that model reads both | `pointwise_two_at_two`, `no_history_reads_both`, `pointwise_not_history` |

What recovers each limit: an IDENTIFIED offset (the start bearer) recovers the indications exactly
(`ind_recovered`, an instance of `recover_reading`); a completion at every reference (`Recv.Total`) recovers
existence; the complete log supplies the event premise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics15.Basin

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Inquiry ASIMath.TimedInput
open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics14.Basin ASIInterp.Dynamics.Thermal.Downstream

noncomputable section

/-! ## 1. The split -/

/-- The level-bearing part: installed capacity and level. -/
structure Tank : Type where
  cap : ℝ
  level : ℝ

/-- Tank formation: the level is between `0` and the capacity. -/
def TFormed (x : Tank) : Prop := 0 ≤ x.level ∧ x.level ≤ x.cap

/-- The tank's segment law beyond formation: capacity fixed, the supplied rate bound on the level. -/
def tankLaw (ρ : ℝ) : ILaw ℝ Tank := ILaw.inf (ConstOn fun x : Tank => x.cap) (RBoundLaw (fun x : Tank => x.level) ρ)

theorem tankLaw_unit (ρ a : ℝ) (x : Tank) : (tankLaw ρ).Adm a a (fun _ => x) :=
  ⟨constOn_unit _ a x, rbound_unit _ ρ a x⟩

theorem noEv_formed {X : Type} {P : X → Prop} {x y : X} (h : False) : P x ∧ P y := h.elim

/-- The tank's dynamics; no events of its own. -/
def tankDyn (ρ : ℝ) : Dyn ℝ Tank :=
  Dyn.ofFormation TFormed (tankLaw ρ) (fun _ _ => False) (fun a x _ => tankLaw_unit ρ a x) noEv_formed

/-- The outlet's dynamics: every mode formed, segments keep the mode; no events of its own. -/
def modeDyn : Dyn ℝ Mode :=
  Dyn.ofFormation (fun _ => True) (ConstOn fun m : Mode => m) (fun _ _ => False) (fun a x _ => constOn_unit _ a x)
    (fun h => False.elim h)

/-- The tank's participation. -/
def tankPart (d : Bool) : BOp → Tank → Tank → Prop
  | BOp.openOutlet, x, y => TFormed x ∧ TFormed y ∧ y = x
  | BOp.closeOutlet, x, y => TFormed x ∧ TFormed y ∧ y = x
  | BOp.dump, x, y => d = true ∧ TFormed x ∧ y = ⟨x.cap, 0⟩

/-- The outlet's participation. -/
def modePart : BOp → Mode → Mode → Prop
  | BOp.openOutlet, x, y => x = Mode.closed ∧ y = Mode.opened
  | BOp.closeOutlet, x, y => x = Mode.opened ∧ y = Mode.closed
  | BOp.dump, x, y => y = x

/-- **The basin as a connected pair**: tank and outlet, no connector, typed operations by participation. -/
def basinConn (ρ : ℝ) (d : Bool) : Conn Tank Mode ℝ Mode BOp where
  D₁ := tankDyn ρ
  D₂ := modeDyn
  π₁ := Tank.level
  π₂ := id
  C := fun _ _ => True
  A₁ := tankPart d
  A₂ := modePart

/-- Split a basin present. -/
def ofPres (x : Pres) : Tank × Mode := (⟨x.cap, x.level⟩, x.mode)

/-- Join a split present. -/
def toPres (x : Tank × Mode) : Pres := ⟨x.1.cap, x.2, x.1.level⟩

theorem sev_of_bEv {ρ : ℝ} {d : Bool} {o : BOp} {x y : Pres} (h : BEv d o x y) :
    (basinConn ρ d).SEv o (ofPres x) (ofPres y) := by
  have hf := bEv_formed h
  refine ⟨?_, ?_, ⟨hf.1, trivial, trivial⟩, ⟨hf.2, trivial, trivial⟩⟩
  · cases o with
    | openOutlet =>
      have hs := bEv_open.1 h
      refine ⟨hf.1, hf.2, ?_⟩
      show (⟨y.cap, y.level⟩ : Tank) = ⟨x.cap, x.level⟩
      rw [hs.cap_eq, hs.level_eq]
    | closeOutlet =>
      have hs := bEv_close.1 h
      refine ⟨hf.1, hf.2, ?_⟩
      show (⟨y.cap, y.level⟩ : Tank) = ⟨x.cap, x.level⟩
      rw [hs.cap_eq, hs.level_eq]
    | dump =>
      obtain ⟨hd, hx, rfl⟩ := bEv_dump.1 h
      exact ⟨hd, hx, rfl⟩
  · cases o with
    | openOutlet => exact ⟨(bEv_open.1 h).mode_in, (bEv_open.1 h).mode_out⟩
    | closeOutlet => exact ⟨(bEv_close.1 h).mode_in, (bEv_close.1 h).mode_out⟩
    | dump =>
      obtain ⟨-, -, rfl⟩ := bEv_dump.1 h
      rfl

theorem bEv_of_sev {ρ : ℝ} {d : Bool} {o : BOp} {x y : Tank × Mode} (h : (basinConn ρ d).SEv o x y) :
    BEv d o (toPres x) (toPres y) := by
  obtain ⟨h1, h2, ⟨hx, -, -⟩, ⟨hy, -, -⟩⟩ := h
  obtain ⟨⟨xc, xl⟩, xm⟩ := x
  obtain ⟨⟨yc, yl⟩, ym⟩ := y
  cases o with
  | openOutlet =>
    obtain ⟨-, -, e⟩ := (h1 : TFormed _ ∧ TFormed _ ∧ _)
    obtain ⟨e1, e2⟩ := (h2 : _ ∧ _)
    simp only [Tank.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact bEv_open.2 ⟨hx, hy, e1, e2, rfl, rfl⟩
  | closeOutlet =>
    obtain ⟨-, -, e⟩ := (h1 : TFormed _ ∧ TFormed _ ∧ _)
    obtain ⟨e1, e2⟩ := (h2 : _ ∧ _)
    simp only [Tank.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact bEv_close.2 ⟨hx, hy, e1, e2, rfl, rfl⟩
  | dump =>
    obtain ⟨hd, hx', e⟩ := (h1 : _ ∧ TFormed _ ∧ _)
    have e2 : ym = xm := h2
    simp only [Tank.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    subst e2
    exact bEv_dump.2 ⟨hd, hx', rfl⟩

/-- **Basin to connected pair.** -/
def fromBasin (ρ : ℝ) (d : Bool) : HistMap (basin ρ d) (BEv d) (basinConn ρ d).dyn (basinConn ρ d).SEv where
  f := ofPres
  formed := fun _ hx => ⟨hx, trivial, trivial⟩
  seg := fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.2⟩, ⟨fun _ _ _ => trivial, hp.2.2.1⟩, fun _ _ _ => trivial⟩
  step := fun _ _ _ h => sev_of_bEv h

/-- **Connected pair to basin.** -/
def toBasin (ρ : ℝ) (d : Bool) : HistMap (basinConn ρ d).dyn (basinConn ρ d).SEv (basin ρ d) (BEv d) where
  f := toPres
  formed := fun _ hx => hx.1
  seg := fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.2.1.2, hp.1.2.2⟩
  step := fun _ _ _ h => bEv_of_sev h

/-- The split and the join are inverse on actual histories, from the basin side. -/
theorem basin_roundtrip {ρ : ℝ} {d : Bool} : ∀ {a c : ℝ} {x y : Pres} (h : Hist (basin ρ d) (BEv d) a c x y),
    (toBasin ρ d).hist ((fromBasin ρ d).hist h) = h
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := basin_roundtrip rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := basin_roundtrip rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl

/-- … and from the connected side. -/
theorem conn_roundtrip {ρ : ℝ} {d : Bool} :
    ∀ {a c : ℝ} {x y : Tank × Mode} (h : Hist (basinConn ρ d).dyn (basinConn ρ d).SEv a c x y),
      (fromBasin ρ d).hist ((toBasin ρ d).hist h) = h
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := conn_roundtrip rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := conn_roundtrip rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl

/-! ## 2. The attached receiver -/

/-- The output: the tank level, read on the native key `(level, mode)`. -/
def outL : ℝ × Mode → ℝ := fun k => k.1

/-- The outer pair: the basin as initiator, the ideal receiver attached at the level. -/
abbrev outer (ρ : ℝ) (d : Bool) := recvNest (basinConn ρ d) (basinConn ρ d).key outL recv

/-- An outer present. -/
abbrev OPres : Type := (Tank × Mode) × Receiver

/-- Outer cases over `[0, 4]`. -/
abbrev OCase (ρ : ℝ) (d : Bool) : Type := HistCase (outer ρ d).conn.dyn (outer ρ d).conn.SEv (0 : ℝ) 4

/-- Outer subjects. -/
inductive OSub : Type
  | level
  | outlet
  | ind

abbrev OVal : OSub → Type
  | OSub.level => ℝ
  | OSub.outlet => Mode
  | OSub.ind => ℝ

abbrev oread : (s : OSub) → OPres → OVal s
  | OSub.level, X => X.1.1.level
  | OSub.outlet, X => X.1.2
  | OSub.ind, X => X.2.ind

/-- **The outer channels.** -/
abbrev ochan : Channels OSub OPres := ⟨OVal, oread⟩

/-- Basin history to outer history, the receiver on offset `β`. -/
def attach (ρ : ℝ) (d : Bool) (β : ℝ) :
    HistMap (basin ρ d) (BEv d) (outer ρ d).conn.dyn (outer ρ d).conn.SEv :=
  (fromBasin ρ d).comp (recvLift (basinConn ρ d).key outL recvTotal β)

/-- Outer history to basin history: project, then join. -/
def detach (ρ : ℝ) (d : Bool) : HistMap (outer ρ d).conn.dyn (outer ρ d).conn.SEv (basin ρ d) (BEv d) :=
  (recvProj _ _ _ _).comp (toBasin ρ d)

theorem detach_attach {ρ : ℝ} {d : Bool} (β : ℝ) : ∀ {a c : ℝ} {x y : Pres} (h : Hist (basin ρ d) (BEv d) a c x y),
    (detach ρ d).hist ((attach ρ d β).hist h) = h
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := detach_attach β rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := detach_attach β rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl

/-- The receiver segment law keeps the offset. -/
theorem recv_bearerKept : BearerKept recv := fun _ hp t h1 h2 => hp.2 t h1 h2

/-- Every visited outer present: the receiver is formed at the level with the start's offset. -/
theorem visit_ind {ρ : ℝ} {d : Bool} {a c : ℝ} {X Y : OPres}
    (H : Hist (outer ρ d).conn.dyn (outer ρ d).conn.SEv a c X Y) {t : ℝ} {V : OPres} (hV : H.Visits t V) :
    V.2.ind = V.1.1.level + X.2.off := by
  have e := visit_eq_completion recvTotal recv_Det recv_bearerKept H hV
  rw [← e]
  rfl

/-! ## 3a. The varying level and the two sides of the opening -/

variable (β : ℝ)

/-- The attached witness on offset `β`. -/
def attachedWitness (d : Bool) : OCase 2 d := (attach 2 d β).case (witness d)

/-- Channel agreement: the outer level reads the basin level. -/
theorem level_agree {ρ : ℝ} {d : Bool} (v : Pres) :
    ochan.read OSub.level ((attach ρ d β).f v) = id (chan.read Subject.level v) := rfl

theorem outlet_agree {ρ : ℝ} {d : Bool} (v : Pres) :
    ochan.read OSub.outlet ((attach ρ d β).f v) = id (chan.read Subject.outlet v) := rfl

/-- Channel agreement with an explicit value map: the indication reads the basin level plus the offset. -/
theorem ind_agree {ρ : ℝ} {d : Bool} (v : Pres) :
    ochan.read OSub.ind ((attach ρ d β).f v) = (fun l : ℝ => l + β) (chan.read Subject.level v) := rfl

/-- **The indication follows the varying level** inside the opened interval. -/
theorem attached_ind_interior (d : Bool) {t : ℝ} (h1 : 1 < t) (h3 : t < 3) (r : ℝ) :
    (attachedWitness β d).Reading ochan ⟨OSub.ind, Window.at t⟩ r ↔ r = 10 - 2 * (t - 1) + β := by
  show ((attach 2 d β).case (witness d)).Reading ochan ⟨OSub.ind, Window.at t⟩ r ↔ _
  rw [(attach 2 d β).reading_case chan ochan Subject.level OSub.ind (fun l : ℝ => l + β) (ind_agree β)]
  constructor
  · rintro ⟨l, ⟨v, hv, rfl⟩, rfl⟩
    rcases (witness_visits_iff d t v).1 hv with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
    · show (openRamp t).level + β = _
      rw [openRamp_level]
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
    · exact absurd h (by linarith)
  · rintro rfl
    refine ⟨(openRamp t).level, ⟨openRamp t, (witness_visits_iff d t (openRamp t)).2
      (Or.inr (Or.inr (Or.inl ⟨h1.le, h3.le, rfl⟩))), rfl⟩, ?_⟩
    show (openRamp t).level + β = _
    rw [openRamp_level]

/-- **Both sides of the lawful opening (occurrence `0`, time `1`)**: outlet closed before and opened after; level
`10` and indication `10 + β` on both sides. -/
theorem attached_open_sides (d : Bool) :
    (attachedWitness β d).Reading ochan ⟨OSub.outlet, Window.before 0⟩ Mode.closed ∧
      (attachedWitness β d).Reading ochan ⟨OSub.outlet, Window.after 0⟩ Mode.opened ∧
      (attachedWitness β d).Reading ochan ⟨OSub.level, Window.before 0⟩ (10 : ℝ) ∧
      (attachedWitness β d).Reading ochan ⟨OSub.level, Window.after 0⟩ (10 : ℝ) ∧
      (attachedWitness β d).Reading ochan ⟨OSub.ind, Window.before 0⟩ (10 + β) ∧
      (attachedWitness β d).Reading ochan ⟨OSub.ind, Window.after 0⟩ (10 + β) := by
  obtain ⟨o1, o2, l1, l2⟩ := witness_open_sides d
  have Rl := fun w v => (attach 2 d β).reading_case chan ochan Subject.level OSub.level id (level_agree β)
    (witness d) w v
  have Ro := fun w v => (attach 2 d β).reading_case chan ochan Subject.outlet OSub.outlet id (outlet_agree β)
    (witness d) w v
  have Ri := fun w v => (attach 2 d β).reading_case chan ochan Subject.level OSub.ind (fun l : ℝ => l + β)
    (ind_agree β) (witness d) w v
  exact ⟨(Ro _ _).2 ⟨_, o1, rfl⟩, (Ro _ _).2 ⟨_, o2, rfl⟩, (Rl _ _).2 ⟨_, l1, rfl⟩, (Rl _ _).2 ⟨_, l2, rfl⟩,
    (Ri _ _).2 ⟨_, l1, rfl⟩, (Ri _ _).2 ⟨_, l2, rfl⟩⟩

/-! ## 3b. The floor, pulled back -/

/-- The outer record: the first level is `10`. -/
def oFirstTen {ρ : ℝ} {d : Bool} : Obs (OCase ρ d) := HistCase.reports ochan ⟨OSub.level, Window.first⟩ (10 : ℝ)

/-- The outer question: every indication read during `[0, 4]` is at least `2` plus the start offset. -/
def oFloor {ρ : ℝ} {d : Bool} (H : OCase ρ d) : Prop :=
  HistCase.readsOnly ochan ⟨OSub.ind, Window.span 0 4⟩ (fun r : ℝ => 2 + H.start.2.off ≤ r) H

/-- The basin case under an outer case. -/
def under {ρ : ℝ} {d : Bool} (H : OCase ρ d) : Case ρ d := (detach ρ d).case H

theorem under_firstTen {ρ : ℝ} {d : Bool} {H : OCase ρ d} (h : oFirstTen H) : firstTen (under H) := by
  obtain ⟨V, hV, e⟩ := h
  have hV' : V = H.start := hV
  subst hV'
  exact ⟨_, rfl, e⟩

theorem under_ops {ρ : ℝ} {d : Bool} (H : OCase ρ d) : (under H).ops = H.ops :=
  (detach ρ d).ops_hist H.hist

/-- **The transfer step.**  If the basin case under an outer case keeps the floor, the outer case's indications
in `[0, 4]` are at least `2` plus its start offset. -/
theorem oFloor_of_floorTwo {ρ : ℝ} {d : Bool} (H : OCase ρ d) (hf : floorTwo (under H)) : oFloor H := by
  rintro r ⟨V, ⟨τ, h0, h4, hV⟩, rfl⟩
  have hl : 2 ≤ V.1.1.level := hf V.1.1.level
    ⟨toPres V.1, ⟨τ, h0, h4, ((detach ρ d).visits_hist H.hist τ _).2 ⟨V, hV, rfl⟩⟩, rfl⟩
  show 2 + H.start.2.off ≤ V.2.ind
  rw [visit_ind H.hist hV]
  linarith

/-- **The floor of `2` from level `10` at rate bound `2`, through the receiver**, with occupancy: on every outer
history of `outer 2 false` whose first level is `10`, the span `[0, 4]` is occupied and every indication read there
is at least `2 +` the start offset.  Pulled back to Dynamics14 `floorTwo_determined`. -/
theorem attached_floor (H : OCase 2 false) (h10 : oFirstTen H) :
    HistCase.occupies (Window.span 0 4) H ∧ oFloor H :=
  ⟨HistCase.occupies_span_whole H,
    oFloor_of_floorTwo H (floorTwo_determined.2 (under H) ⟨trivial, under_firstTen h10⟩)⟩

/-- The attached witness has first level `10` and keeps the floor, for both values of `allowDump`. -/
theorem attachedWitness_facts (d : Bool) : oFirstTen (attachedWitness β d) ∧ oFloor (attachedWitness β d) := by
  refine ⟨⟨_, rfl, rfl⟩, oFloor_of_floorTwo _ ?_⟩
  have e : under (attachedWitness β d) = witness d := by
    show (detach 2 d).case ((attach 2 d β).case (witness d)) = witness d
    show (⟨_, _, (detach 2 d).hist ((attach 2 d β).hist (witnessHist d))⟩ : Case 2 d) = ⟨c10, c6, witnessHist d⟩
    rw [detach_attach]
    rfl
  rw [e]
  exact witness_floorTwo d

/-- **With `dump` allowed the floor is lost**: the lifted `dumped` case starts at level `10` and reads indication
`0 + β` at time `1`. -/
theorem attached_dump_loses_floor :
    oFirstTen ((attach 2 true β).case dumped) ∧ ¬ oFloor ((attach 2 true β).case dumped) := by
  refine ⟨⟨_, rfl, rfl⟩, fun hf => ?_⟩
  have hv : ((attach 2 true β).case dumped).hist.Visits 1 ((attach 2 true β).f c0) :=
    ((attach 2 true β).visits_hist dumped.hist 1 _).2 ⟨c0, dumped_visits_empty, rfl⟩
  have h := hf _ ⟨_, ⟨1, by norm_num, by norm_num, hv⟩, rfl⟩
  have h' : 2 + β ≤ 0 + β := h
  linarith

/-- The mixed finding on the outer model with `dump`. -/
theorem attached_floor_mixed :
    Mixed (histModel (outer 2 true).conn.dyn (outer 2 true).conn.SEv 0 4) oFirstTen oFloor :=
  Mixed.intro (attachedWitness 0 true) ((attach 2 true 0).case dumped) trivial (attachedWitness_facts 0 true).1
    (attachedWitness_facts 0 true).2 trivial (attached_dump_loses_floor 0).1 (attached_dump_loses_floor 0).2

/-- **A complete dump-free log restores the floor**: pulled back to Dynamics14 `floor_restored_by_complete_log`
through the log carried by the projection. -/
theorem attached_floor_of_complete_log (H : OCase 2 true) (h10 : oFirstTen H)
    (hc : HistCase.logComplete witnessLog H) : oFloor H := by
  refine oFloor_of_floorTwo H (floor_restored_by_complete_log.2 (under H) ⟨trivial, under_firstTen h10, ?_⟩)
  intro e he
  exact hc e (by rw [← under_ops H]; exact he)

/-! ## 3c. Limits at the attachment -/

/-- **Two permitted offsets, the same inner history, different indications.** -/
theorem two_offsets :
    under (attachedWitness 0 false) = under (attachedWitness 1 false) ∧
      (attachedWitness 0 false).Reading ochan ⟨OSub.ind, Window.first⟩ (10 : ℝ) ∧
      ¬ (attachedWitness 1 false).Reading ochan ⟨OSub.ind, Window.first⟩ (10 : ℝ) := by
  refine ⟨?_, ⟨_, rfl, by show (10 : ℝ) + 0 = 10; norm_num⟩, ?_⟩
  · show (⟨_, _, (detach 2 false).hist ((attach 2 false 0).hist (witnessHist false))⟩ : Case 2 false) =
      ⟨_, _, (detach 2 false).hist ((attach 2 false 1).hist (witnessHist false))⟩
    rw [detach_attach, detach_attach]
    rfl
  · rintro ⟨V, hV, e⟩
    have hV' : V = (attach 2 false 1).f c10 := hV
    rw [hV'] at e
    have e' : (10 : ℝ) + 1 = 10 := e
    norm_num at e'

/-- **With the offset identified, the indications are recovered exactly** from the projected inner history's
retained record at the native key: an instance of `recover_reading` (`Reform.Det`, offset kept on segments). -/
theorem ind_recovered {ρ : ℝ} {d : Bool} (H : OCase ρ d) (win : Window ℝ) (r : ℝ) :
    H.Reading ochan ⟨OSub.ind, win⟩ r ↔
      ∃ k, (((recvProj _ _ _ _).hist H.hist).retained (basinConn ρ d).key).Sees win k ∧ k.1 + H.start.2.off = r :=
  recover_reading recvTotal recv_Det recv_bearerKept ochan OSub.ind (fun β r => r + β) (fun _ _ _ => rfl) H win r

/-! ### A receiver without completions below reference `7` -/

/-- Narrow-range formation: the ideal law and a reference of at least `7`. -/
def NFormed (x : Receiver) : Prop := x.Formed ∧ 7 ≤ x.ref

/-- The narrow receiver's dynamics. -/
def narrowDyn : Dyn ℝ Receiver :=
  Dyn.ofFormation NFormed (ConstOn Receiver.off) (fun _ _ => False) (fun a x _ => constOn_unit Receiver.off a x)
    noEv_formed

/-- **The narrow receiver.** -/
def narrow : Recv Receiver Receiver ℝ ℝ where
  D := narrowDyn
  π := id
  F := rReform
  rin := Receiver.ref
  rin_ref := fun _ => rfl

/-- The outer pair with the narrow receiver. -/
abbrev outerN := recvNest (basinConn 2 false) (basinConn 2 false).key outL narrow

/-- **The narrow receiver accepts the initial level**: the lifted start is a formed outer present. -/
theorem narrow_accepts_start : outerN.conn.Φ (ofPres c10, rcv 0 10) :=
  (outerN.Φ_iff _).2 ⟨⟨c10_formed, trivial, trivial⟩, ⟨rcv_formed 0 10, by norm_num [rcv]⟩, rfl⟩

/-- No completion of the narrow law at reference `6`: it is not total. -/
theorem narrow_not_total : ¬ ∃ x : Receiver, NFormed x ∧ x.ref = 6 := by
  rintro ⟨x, ⟨-, h⟩, e⟩
  rw [e] at h
  norm_num at h

/-- **No outer history projects onto the inner witness**: the witness visits a level-`6` present, and an outer
present over it would need a narrow-formed receiver at reference `6`. -/
theorem narrow_no_lift {a c : ℝ} {X Y : (Tank × Mode) × Receiver}
    (H : Hist outerN.conn.dyn outerN.conn.SEv a c X Y)
    (hsame : ∀ t v, ((recvProj _ _ _ _).hist H).Visits t v ↔ ((fromBasin 2 false).hist (witnessHist false)).Visits t v) :
    False := by
  have hw : ((fromBasin 2 false).hist (witnessHist false)).Visits 4 (ofPres c6) :=
    ((fromBasin 2 false).visits_hist _ 4 _).2 ⟨c6, (witness_visits_iff false 4 c6).2 (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨rfl, rfl⟩))))), rfl⟩
  obtain ⟨V, hV, e⟩ := ((recvProj _ _ _ _).visits_hist H 4 _).1 ((hsame 4 _).2 hw)
  have hΦ : outerN.conn.Φ V := Hist.visits_formed (fun _ _ _ h => ⟨h.2.2.1, h.2.2.2⟩) H hV
  obtain ⟨-, ⟨-, h7⟩, hr⟩ := (outerN.Φ_iff V).1 hΦ
  have : V.2.ref = 6 := by
    have hr' : V.2.ref = outL ((basinConn 2 false).key V.1) := hr
    have e' : V.1 = ofPres c6 := e
    rw [hr', e']
    rfl
  rw [this] at h7
  norm_num at h7

/-! ## 3d. Adverse: pointwise readings against one connected history -/

/-- The attached held case on offset `β`. -/
def attachedHeld : OCase 2 false := (attach 2 false β).case (heldClosed false)

/-- **Pointwise**: at time `2` the indication `10 + β` is read by one actual outer history and `8 + β` by another,
both satisfying `logComplete witnessLog` (completeness only: the held case has no operation at all). -/
theorem pointwise_two_at_two :
    (attachedHeld β).Reading ochan ⟨OSub.ind, Window.at 2⟩ (10 + β) ∧
      HistCase.logComplete witnessLog (attachedHeld β) ∧
      (attachedWitness β false).Reading ochan ⟨OSub.ind, Window.at 2⟩ (8 + β) ∧
      HistCase.logComplete witnessLog (attachedWitness β false) := by
  have e₀ : (attachedHeld β).ops = [] := (attach 2 false β).ops_hist _
  have e' : (attachedWitness β false).ops = witnessLog := (attach 2 false β).ops_hist (witnessHist false)
  refine ⟨⟨(attach 2 false β).f c10, ((attach 2 false β).visits_hist _ 2 _).2
      ⟨c10, Or.inl ⟨by norm_num, by norm_num, rfl⟩, rfl⟩, rfl⟩, fun e he => ?_, ?_, fun e he => ?_⟩
  · rw [e₀] at he
    cases he
  · exact ((attach 2 false β).reading_case chan ochan Subject.level OSub.ind (fun l : ℝ => l + β) (ind_agree β)
      (witness false) (Window.at 2) _).2 ⟨8, (witness_level_at_two false 8).2 rfl, rfl⟩
  · rw [e'] at he
    exact he

/-- **No actual outer history satisfying `logComplete witnessLog` reads two indications at time `2`.**  Pulled back to
Dynamics14 `one_reading_off_stamps` on the basin case under it; the offset is the same at every visit. -/
theorem no_history_reads_both (H : OCase 2 false) (hc : HistCase.logComplete witnessLog H) {r r' : ℝ}
    (hr : H.Reading ochan ⟨OSub.ind, Window.at 2⟩ r) (hr' : H.Reading ochan ⟨OSub.ind, Window.at 2⟩ r') : r = r' := by
  obtain ⟨V, hV, rfl⟩ := hr
  obtain ⟨V', hV', rfl⟩ := hr'
  have hc' : HistCase.logComplete witnessLog (under H) := fun e he => hc e (by rw [← under_ops H]; exact he)
  have hl : V.1.1.level = V'.1.1.level :=
    one_reading_off_stamps (under H) hc' (by norm_num) (by norm_num) Subject.level
      ⟨toPres V.1, ((detach 2 false).visits_hist H.hist 2 _).2 ⟨V, hV, rfl⟩, rfl⟩
      ⟨toPres V'.1, ((detach 2 false).visits_hist H.hist 2 _).2 ⟨V', hV', rfl⟩, rfl⟩
  show V.2.ind = V'.2.ind
  rw [visit_ind H.hist hV, visit_ind H.hist hV', hl]

/-- **The separation**: the pointwise claim "each of `10 + β`, `8 + β` is read at time `2` by an actual outer history
whose operations are among the witness log's" holds, and the claim "one such actual outer history reads both" is
false. -/
theorem pointwise_not_history :
    (∃ H : OCase 2 false, HistCase.logComplete witnessLog H ∧ H.Reading ochan ⟨OSub.ind, Window.at 2⟩ (10 + β)) ∧
      (∃ H : OCase 2 false, HistCase.logComplete witnessLog H ∧ H.Reading ochan ⟨OSub.ind, Window.at 2⟩ (8 + β)) ∧
      ¬ ∃ H : OCase 2 false, HistCase.logComplete witnessLog H ∧
        H.Reading ochan ⟨OSub.ind, Window.at 2⟩ (10 + β) ∧ H.Reading ochan ⟨OSub.ind, Window.at 2⟩ (8 + β) := by
  obtain ⟨a1, a2, a3, a4⟩ := pointwise_two_at_two β
  refine ⟨⟨_, a2, a1⟩, ⟨_, a4, a3⟩, ?_⟩
  rintro ⟨H, hc, h1, h2⟩
  have := no_history_reads_both H hc h1 h2
  linarith

end

end ASIInterp.Dynamics15.Basin
