import ASIDyn.Dynamics01.Interp.ThermalWitness
import ASIDyn.Dynamics11.Math.Idle

/-!
# ASIDyn.Dynamics11.Interp.IdealReceiver — an ideal non-loading temperature receiver

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 interpretation: a declared ideal model used to test `ASIDyn.Dynamics11.Math.Receiver`.  Not a theory of
any instrument.

## The declared model laws

A **receiver** present holds an installed offset `off`, the reference temperature `ref` it reads at its input, and
its indication `ind`.

* **Formation** (`Receiver.Formed`): `ind = ref + off`.  This is a DECLARED IDEAL law.
* **Segments** (`recvDyn`): formed at every instant, the offset constant on the segment.  The reference may vary
  during a segment; no continuity or rate condition is imposed.
* **Events**: none of its own.  It takes part in an outer event by re-formation (`rReform`): the offset (its bearer)
  is kept, the reference and the indication may change.
* **Key**: the whole present.  Nothing of the receiver is hidden.
* **Non-loading** is what the connection in `ThermalReceiver` says and what `recvTotal` supplies: the receiver reads
  a supplied output, has a completion at every offset and every reference, and nothing in its law constrains the
  part it reads.

## What is proved here

* `rcv_formed`, `Receiver.Formed.eq_rcv`, `rcv_det`: formation is solvable at every offset and reference and is
  determinate.
* `recvDyn_segFit`: segments fit at the key (the key is the present).
* `recv_hex`, `recv_hread`: existence and readout fitting of the receiver's law.  `recv_pfit`: its re-formation
  replays at its key.
* `recv : Recv …` and `recvTotal : recv.Total` — the receiver as a `Recv` with a completion law.

Scope.  Idealized model with supplied laws.  Nothing is claimed about a physical sensor, its loading of the measured
junction, its lag, or its range.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.Thermal.Downstream

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIInterp.Dynamics.Thermal

noncomputable section

/-- A receiver present: installed offset, the reference it reads, its indication. -/
@[ext] structure Receiver where
  off : ℝ
  ref : ℝ
  ind : ℝ

/-- **Formation (declared ideal law)**: the indication is the reference plus the installed offset. -/
def Receiver.Formed (x : Receiver) : Prop := x.ind = x.ref + x.off

/-- The completion of an installed offset at a reference. -/
def rcv (δ r : ℝ) : Receiver := ⟨δ, r, r + δ⟩

/-- **Existence**: every offset has a formed completion at every reference. -/
theorem rcv_formed (δ r : ℝ) : (rcv δ r).Formed := rfl

/-- A formed receiver is the completion of its offset at its reference. -/
theorem Receiver.Formed.eq_rcv {x : Receiver} (h : x.Formed) : x = rcv x.off x.ref :=
  Receiver.ext rfl rfl h

/-- **Determinate formation.** -/
theorem rcv_det (x y : Receiver) (hx : x.Formed) (hy : y.Formed) (hb : y.off = x.off) (hr : y.ref = x.ref) :
    y = x := by
  rw [hx.eq_rcv, hy.eq_rcv, hb, hr]

theorem recvNoEv_formed {x y : Receiver} (h : False) : x.Formed ∧ y.Formed := h.elim

/-- The receiver's dynamics: formed at every instant, the offset constant on a segment, no events of its own. -/
def recvDyn : Dyn ℝ Receiver :=
  Dyn.ofFormation Receiver.Formed (ConstOn Receiver.off) (fun _ _ => False)
    (fun a x _ => constOn_unit Receiver.off a x) recvNoEv_formed

theorem recvDyn_adm_iff (a b : ℝ) (p : ℝ → Receiver) :
    recvDyn.L.Adm a b p ↔
      (∀ t, a ≤ t → t ≤ b → (p t).Formed) ∧ ∀ t, a ≤ t → t ≤ b → (p t).off = (p a).off :=
  Iff.rfl

/-- **A receiver segment following any reference profile** on a fixed offset. -/
theorem rcv_adm (δ : ℝ) (a b : ℝ) (r : ℝ → ℝ) : recvDyn.L.Adm a b (fun t => rcv δ (r t)) :=
  ⟨fun t _ _ => rcv_formed δ (r t), fun _ _ _ => rfl⟩

/-- Segments fit at the key: the key is the whole present. -/
theorem recvDyn_segFit : SegFit recvDyn (id : Receiver → Receiver) := by
  intro a c p _ hp x' _ hπ
  have e : x' = p a := hπ
  exact ⟨p, hp, e.symm, fun _ _ _ => rfl⟩

/-- The account of the receiver as a re-forming part: it bears its installed offset and is formed at its
reference. -/
def rReform : Reform Receiver ℝ ℝ where
  bearer := Receiver.off
  ref := Receiver.ref

/-- **Existence for the receiver's law** at any start's own offset and any reference. -/
theorem recv_hex (x y x' : Receiver) (_h : rReform.Re Receiver.Formed x y) (_hx' : x'.Formed)
    (_hπ : x' = x) : rReform.Solv Receiver.Formed x'.off y.ref :=
  ⟨rcv x'.off y.ref, rcv_formed _ _, rfl, rfl⟩

/-- **Readout fitting for the receiver's law**: the present after re-formation is fixed by the present before and
the new reference. -/
theorem recv_hread (x y x' y' : Receiver) (h : rReform.Re Receiver.Formed x y)
    (h' : rReform.Re Receiver.Formed x' y') (hπ : x' = x) (hr : y'.ref = y.ref) : y' = y := by
  have hb : y.off = x.off := h.2.2
  have hb' : y'.off = x'.off := h'.2.2
  have hoff : y'.off = y.off := by rw [hb', hπ, hb]
  exact rcv_det y y' h.2.1 h'.2.1 hoff hr

/-- The receiver's re-formation replays at its key. -/
theorem recv_pfit {O : Type} (o : O) :
    PFit Receiver.Formed (fun _ : O => rReform.Re Receiver.Formed) (id : Receiver → Receiver) o :=
  Reform.pfit (F := rReform) (Φ := Receiver.Formed) (π := (id : Receiver → Receiver))
    (fun x y x' h hx' hπ => recv_hex x y x' h hx' hπ)
    (fun x y x' y' h h' hπ hr => recv_hread x y x' y' h h' hπ hr) o

/-- The receiver as a receiving part: key the whole present, reference read on the key. -/
def recv : Recv Receiver Receiver ℝ ℝ where
  D := recvDyn
  π := id
  F := rReform
  rin := Receiver.ref
  rin_ref := fun _ => rfl

/-- **The completion law of the ideal receiver**: a completion at every offset and reference, and a segment
following every reference profile on a fixed offset. -/
def recvTotal : recv.Total where
  cmp := rcv
  formed := fun δ r => rcv_formed δ r
  bearer := fun _ _ => rfl
  ref := fun _ _ => rfl
  adm := fun δ a b r _ => rcv_adm δ a b r

/-- The receiver's law is solvable at every offset and reference. -/
theorem recv_solv (δ r : ℝ) : rReform.Solv Receiver.Formed δ r := recvTotal.solv δ r

/-- Receiver formation is determinate (the identity-response premise holds). -/
theorem recv_Det : rReform.Det Receiver.Formed := rcv_det

end

end ASIInterp.Dynamics.Thermal.Downstream
