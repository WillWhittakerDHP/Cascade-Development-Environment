import ASIDyn.Dynamics15.Interp.Basin

/-!
# ASIDyn.Dynamics15.Interp.Premises — each recovery premise of `Attach` does work

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
Adopted from the separated review (`REVIEW_DYN15_A`, probe `P2`), on the basin initiator of `Interp/Basin`, with two
declared loose receivers.  Declared models only.

* **(A) No `Reform.Det`** (`loose`: every receiver present formed, offset kept on segments, total): at the formed
  start `X` the indication `999` is not `ref + off`.  `not_compat`: `StartCompat` fails at `X`; `from_X`: yet an
  outer history from `X` projects onto the inner (empty) history — `StartCompat` is sufficient for `lift_from`, not
  necessary for an outer history from a specified start.  `det_needed`: `recover_eligible` fails already on the
  empty history.
* **(B) No `BearerKept`** (`free`: the ideal formation `ind = ref + off`, determinate and total, but segments
  unconstrained): `jump` holds the tank at level `10` while the offset jumps from `0` to `1` after time `2`.
  `kept_needed`: recovery on the start's bearer fails at the `last` window.
* `loose_not_det`, `free_not_kept`: the two labels as theorems.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics15.Premises

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Inquiry ASIMath.TimedInput
open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics14.Basin ASIInterp.Dynamics15.Basin
open ASIInterp.Dynamics.Thermal.Downstream

noncomputable section

/-! ### (A) No `Reform.Det`: formation is `True`, segments keep the offset. -/
abbrev looseDyn : Dyn ℝ Receiver :=
  Dyn.ofFormation (fun _ => True) (ConstOn Receiver.off) (fun _ _ => False)
    (fun a x _ => constOn_unit Receiver.off a x) (fun h => h.elim)
abbrev loose : Recv Receiver Receiver ℝ ℝ := ⟨looseDyn, id, rReform, Receiver.ref, fun _ => rfl⟩
def looseTotal : loose.Total where
  cmp := rcv
  formed := fun _ _ => trivial
  bearer := fun _ _ => rfl
  ref := fun _ _ => rfl
  adm := fun _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩
theorem loose_kept : BearerKept loose := fun _ hp t h1 h2 => hp.2 t h1 h2
abbrev outerL := recvNest (basinConn 2 false) (basinConn 2 false).key outL loose
def X : (Tank × Mode) × Receiver := (ofPres c10, ⟨0, 10, 999⟩)
theorem hX : outerL.conn.Φ X := (outerL.Φ_iff _).2 ⟨⟨c10_formed, trivial, trivial⟩, trivial, rfl⟩

/-- `StartCompat` fails at the formed start `X` ... -/
theorem not_compat : ¬ StartCompat (κ := (basinConn 2 false).key) (out := outL) looseTotal X := by
  intro h
  have : (999 : ℝ) = 10 + 0 := congrArg Receiver.ind h
  norm_num at this
/-- ... yet an outer history from `X` projecting to the (empty) inner history exists: StartCompat is
sufficient for `lift_from`, not necessary for an outer history from a specified start. -/
theorem from_X : ∃ H : Hist outerL.conn.dyn outerL.conn.SEv 0 0 X X,
    (recvProj _ _ _ _).hist H = Hist.done 0 X.1 (hX.1) := ⟨Hist.done 0 X hX, rfl⟩
/-- Without `Det`, `recover_eligible` fails already on the EMPTY history (Total and BearerKept hold). -/
theorem det_needed :
    ¬ ∀ V, ((recvRecover looseTotal (loose.F.bearer X.2)).hist (Hist.done (D := outerL.conn.dyn) (Ev := outerL.conn.SEv) 0 X hX)).Eligible
        Window.first V ↔ (Hist.done (D := outerL.conn.dyn) (Ev := outerL.conn.SEv) 0 X hX).Eligible Window.first V := by
  intro h
  have h1 := (h X).2 rfl
  have e : X = (X.1, rcv 0 10) := h1
  have : (999 : ℝ) = 10 + 0 := congrArg (fun z => z.2.ind) e
  norm_num at this

/-! ### (B) `Det` but no `BearerKept`: formation `ind = ref + off`, segments unconstrained. -/
abbrev freeDyn : Dyn ℝ Receiver :=
  Dyn.ofFormation Receiver.Formed (ILaw.top ℝ Receiver) (fun _ _ => False) (fun _ _ _ => trivial)
    recvNoEv_formed
abbrev free : Recv Receiver Receiver ℝ ℝ := ⟨freeDyn, id, rReform, Receiver.ref, fun _ => rfl⟩
def freeTotal : free.Total where
  cmp := rcv
  formed := fun δ r => rcv_formed δ r
  bearer := fun _ _ => rfl
  ref := fun _ _ => rfl
  adm := fun _ _ _ _ _ => ⟨fun _ _ _ => rcv_formed _ _, trivial⟩
theorem free_det : free.F.Det free.D.Φ := rcv_det
abbrev outerF := recvNest (basinConn 2 false) (basinConn 2 false).key outL free
/-- The offset jumps from 0 to 1 at time 2 while the tank is held at level 10. -/
def jump : ℝ → (Tank × Mode) × Receiver := fun t => (ofPres c10, if t ≤ 2 then rcv 0 10 else rcv 1 10)
theorem jump_adm : outerF.conn.dyn.L.Adm 0 4 jump := by
  refine ⟨(fromBasin 2 false).seg (by norm_num) (hold_adm (by norm_num) false c10_formed 0 4), ⟨?_, trivial⟩, ?_⟩
  · intro t _ _
    show (if t ≤ 2 then rcv 0 10 else rcv 1 10).Formed
    split_ifs <;> exact rcv_formed _ _
  · intro t _ _
    show _ = _
    simp only [jump]
    split_ifs <;> rfl
def jumpHist : Hist outerF.conn.dyn outerF.conn.SEv 0 4 (jump 0) (jump 4) :=
  Hist.seg jump (by norm_num) jump_adm rfl (Hist.done 4 (jump 4) (outerF.conn.dyn.formed jump_adm 4 (by norm_num) le_rfl))
/-- Without `BearerKept`, recovery on the start's bearer fails at the `last` window (Total, Det hold). -/
theorem kept_needed :
    ¬ ∀ V, ((recvRecover freeTotal (free.F.bearer (jump 0).2)).hist jumpHist).Eligible Window.last V ↔
        jumpHist.Eligible Window.last V := by
  intro h
  have h1 := (h (jump 4)).2 rfl
  have e : jump 4 = (recvRecover freeTotal (free.F.bearer (jump 0).2)).f (jump 4) := h1
  have := congrArg (fun z => z.2.ind) e
  simp [jump, recvRecover, HistMap.comp, recvLift, recvProj, Recv.Total.over, freeTotal, rcv, rReform] at this
  have e2 : outL ((basinConn 2 false).key (ofPres c10)) = 10 := rfl
  rw [e2] at this
  norm_num at this

/-- The loose receiver's formation is not determinate (adopted from the delta review, probe `P4`). -/
theorem loose_not_det : ¬ loose.F.Det loose.D.Φ := fun hdet =>
  not_compat (startCompat_of_det looseTotal hdet hX)

/-- The free receiver's segment law does not keep the bearer: `jump`'s receiver part is admissible and its offset
moves from `0` to `1`. -/
theorem free_not_kept : ¬ BearerKept free := by
  intro hk
  have h := hk (a := 0) (b := 4) (p := fun t => (jump t).2) (by norm_num) jump_adm.2.1 4 (by norm_num) le_rfl
  have e4 : (jump 4).2.off = 1 := by
    have : ¬ ((4 : ℝ) ≤ 2) := by norm_num
    simp only [jump, ite_eq_right this]
    rfl
  have e0 : (jump 0).2.off = 0 := by
    have : (0 : ℝ) ≤ 2 := by norm_num
    simp only [jump, ite_eq_left this]
    rfl
  have h' : (jump 4).2.off = (jump 0).2.off := h
  rw [e4, e0] at h'
  norm_num at h'

end

end ASIInterp.Dynamics15.Premises
