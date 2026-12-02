import ASIInterp.ValveFormation
import ASIMath.InputHistory

/-!
# ASIInterp.ValveHistory — the actual valve consumed through finite input histories

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-14 construction.  The read-only `Cascade` 3.0.0 reference (which imports Mathlib); no direct Mathlib import.

## What this file does

`ASIInterp.ValveCoupling.valve_bisim` is the bisimulation from the actual joint valve account `jAccR P K`
(inputs: admissible external inputs `e : Ext`) onto the coupling `valveK P K` of the control and port kinds
along `c ↦ (cm, pm)`, with input translation `e ↦ (e.cmd, e.dropV)` (state-independent) and readout map
`c ↦ (cm, pm)`.  `ASIMath.InputHistory` supplies finite input histories.  This file proves, for that
actual consumer, with the supplied toy premises `ParOK P`, `ValveShape P` and the supplied cross-kind
admissibility `K` unchanged:

* `valve_hist_sim` — every finite history of the joint account projects to a history of `valveK` whose
  inputs are the translated `(cmd, dropV)` at each step; `valve_hist_readouts` the readouts agree.
* `valve_hist_lift` — **chosen-start lifting**: a supplied finite history of `valveK` from the image of
  ANY admissible joint configuration `c` lifts to a joint history from that same `c` with the right image;
  the external inputs are *chosen* (only their `(cmd, dropV)` is determined).
* `valve_labelBack` and `valve_hist_fixed` — **the prescribed-word guarantee holds for the valve**: for
  every prescribed word `w` of admissible external inputs (with whatever ambient, induced and stress
  components it carries) and every `valveK` history from `(c.cm, c.pm)` whose word is `w.map cmdOf`,
  there is a joint history from `c` over exactly `w` with that image.  Ordinary `Back` (which `valve_bisim.2` is)
  does not by itself yield this fixed-word property; it is proved separately here, because for a valve shape the
  joint step reads only `(cmd, dropV)`
  (the other components act only through absent kinds).
* `valve_target_word_underdetermines` — the target word `(cmd, dropV)` does **not** determine the source
  word (inputs that differ only in `stress` translate alike), so a fixed full environmental input
  cannot be inferred from a target command word; `valve_hist_lift` chooses, `valve_hist_fixed` is for a
  prescribed word.
* `valve_hist_presents` — a `valveK` history is a chain of valid presents of the coupled valve whole
  (`valveWhole`), and the joint histories project to such chains.
* `valve_Kopen_hist` — the supplied `Kopen` leaves an admissible borne state that has a zero-step history
  and **no** one-step history on a particular input (`MV_Kopen_deadlock`): admissible is not formed.

## Qualifications

Everything physical is a supplied toy premise (`EPar`, `Cfg` over `Int`, `K`); nothing here is observed
evidence or a real-house validation.  Histories are discrete input words: no elapsed duration, no
interval profile; a formed present is an instant-level admissible step.  The prescribed-word guarantee is
proved from the valve shape (`valve_labelBack`); it is not obtained from `Back` alone.  Every theorem here
assumes an admissible start (which includes `K`); no nonempty positive instance for a concrete word is exhibited
(only the `Kopen` deadlock case), and `ParOK` is assumed where it is not used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Valve

open ASIMath ASIMath.RMoore ASIMath.CoupledFormation

/-- The translation of an external input to the kind-account input `(cmd, dropV)`. -/
abbrev cmdOf (P : EPar) (e : {e : Ext // ExtAdm P e}) : Int × Int := (e.1.cmd, e.1.dropV)

/-- The state map `c ↦ (cm, pm)`. -/
abbrev kindsOf (c : Cfg) : Int × Int := (c.cm, c.pm)

/-- **Forward projection of histories.**  A joint history of the actual valve account projects to a
history of `valveK`; at each step the translated input is `(cmd, dropV)` of the external input consumed. -/
theorem valve_hist_sim (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) (c : Cfg)
    (r : List ({e : Ext // ExtAdm P e} × Cfg)) (h : Hist (jAccR P K) c r) :
    Hist (valveK P K) (kindsOf c) (simSteps kindsOf (fun _ e => cmdOf P e) c r) :=
  sim_hist (valve_bisim P hP hs K).1 r c h

/-- Readouts along a joint history are the readouts of its projection. -/
theorem valve_hist_readouts (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) (c : Cfg)
    (r : List ({e : Ext // ExtAdm P e} × Cfg)) (h : Hist (jAccR P K) c r) :
    (readouts (jAccR P K) c r).map kindsOf =
      readouts (valveK P K) (kindsOf c) (simSteps kindsOf (fun _ e => cmdOf P e) c r) :=
  sim_readouts (valve_bisim P hP hs K).1 h

/-- **Chosen-start lifting for the actual valve.**  A supplied `valveK` history from the image of any
admissible joint configuration lifts to a joint history from that configuration, with the right image
(translated inputs and states).  The external inputs are chosen. -/
theorem valve_hist_lift (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) (c : Cfg)
    (hc : (jAccR P K).adm c) (r' : List ((Int × Int) × (Int × Int)))
    (h' : Hist (valveK P K) (kindsOf c) r') :
    ∃ r : List ({e : Ext // ExtAdm P e} × Cfg), Hist (jAccR P K) c r ∧
      simSteps kindsOf (fun _ e => cmdOf P e) c r = r' :=
  back_hist (valve_bisim P hP hs K).2 r' c hc h'

/-- A `valveK` history from the image of an admissible joint configuration exists iff it is the
projection of a joint history from that configuration. -/
theorem valve_hist_iff (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) (c : Cfg)
    (hc : (jAccR P K).adm c) (r' : List ((Int × Int) × (Int × Int))) :
    Hist (valveK P K) (kindsOf c) r' ↔
      ∃ r : List ({e : Ext // ExtAdm P e} × Cfg), Hist (jAccR P K) c r ∧
        simSteps kindsOf (fun _ e => cmdOf P e) c r = r' :=
  bisim_hist_iff (valve_bisim P hP hs K) hc r'

/-- **The labelwise backward condition for the valve shape.**  For EVERY admissible external input `e`
(not merely for some input translating to the target's) and every admissible target step on `e`'s
translation, there is a joint step on that same `e`.  The joint step of a valve-shaped element reads only
`(cmd, dropV)`; the ambient, induced and stress components act only through absent kinds. -/
theorem valve_labelBack (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) :
    LabelBack (jAccR P K) (valveK P K) kindsOf (fun _ e => cmdOf P e) := by
  intro c ⟨hc, hK⟩ e t ⟨hA, hB⟩ ⟨ta, tb, tK⟩
  have hfm := (hc.2.2.2.2.2.1) hs.fm
  have hts := (hc.2.2.2.2.2.2.2.1) hs.ts
  have hhs := (hc.2.2.2.2.2.2.2.2.2) hs.hs
  refine ⟨⟨t.1, t.2, c.fm, c.ts, c.hs⟩, ?_, ?_, rfl⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by simp [hs.cm]), fun _ => ?_,
      fun h => absurd h (by simp [hs.pm]), fun h => absurd h (by simp [hs.fm]), fun _ => rfl,
      fun h => absurd h (by simp [hs.ts]), fun _ => rfl, fun h => absurd h (by simp [hs.hs]),
      fun _ => rfl⟩
    · exact cmStep_congr (propext (permitB_iff_pm P c hs.wCT hs.wCH)).symm hA
    · exact pmStep_congr (propext (engaged_iff P c hs.cm)).symm hB
  · refine ⟨⟨fun _ => ta, fun h => absurd h (by simp [hs.cm]), fun _ => tb,
      fun h => absurd h (by simp [hs.pm]), fun h => absurd h (by simp [hs.fm]), fun _ => hfm,
      fun h => absurd h (by simp [hs.ts]), fun _ => hts, fun h => absurd h (by simp [hs.hs]),
      fun _ => hhs⟩, ?_⟩
    show K ⟨t.1, t.2, c.fm, c.ts, c.hs⟩
    have hce := valve_cfg_eq P hs c hc
    rw [hfm, hts, hhs]; exact tK

/-- **Prescribed-word guarantee for the actual valve.**  For every admissible joint configuration `c`,
every prescribed word `w` of admissible external inputs, and every `valveK` history from `(c.cm, c.pm)`
whose word is the translated `w`, there is a joint history from `c` over exactly `w` whose image is that
history. -/
theorem valve_hist_fixed (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) (c : Cfg)
    (hc : (jAccR P K).adm c) (w : List {e : Ext // ExtAdm P e})
    (r' : List ((Int × Int) × (Int × Int))) (h' : Hist (valveK P K) (kindsOf c) r')
    (hw : word r' = w.map (cmdOf P)) :
    ∃ r : List ({e : Ext // ExtAdm P e} × Cfg), Hist (jAccR P K) c r ∧ word r = w ∧
      simSteps kindsOf (fun _ e => cmdOf P e) c r = r' :=
  labelBack_word (cmdOf P) (valve_labelBack P hP hs K) w c hc r' h' hw

/-- **The target word does not determine the source word.**  Two distinct admissible external inputs
(they differ only in `stress`, which is unconstrained by `ExtAdm`) translate to the same `(cmd, dropV)`. -/
theorem valve_target_word_underdetermines (P : EPar) (hP : ParOK P) (cmd dv : Int) :
    ∃ e e' : {e : Ext // ExtAdm P e}, e ≠ e' ∧ cmdOf P e = (cmd, dv) ∧ cmdOf P e' = (cmd, dv) := by
  obtain ⟨-, -, -, -, f1, f2, -, -, t1, -, t3⟩ := hP
  refine ⟨⟨⟨cmd, P.tsLo, dv, 0, false⟩, Int.le_refl _, t3, f1, f2⟩,
    ⟨⟨cmd, P.tsLo, dv, 0, true⟩, Int.le_refl _, t3, f1, f2⟩, ?_, rfl, rfl⟩
  intro h
  have := congrArg (fun z : {e : Ext // ExtAdm P e} => z.1.stress) h
  simp at this

/-- **Histories of `valveK` are chains of valid presents of the coupled valve whole.** -/
theorem valve_hist_presents (P : EPar) (K : Cfg → Prop) (c : Int × Int)
    (r : List ((Int × Int) × (Int × Int))) :
    Hist (valveK P K) c r ↔
      (valveK P K).adm c ∧
        Chain (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩)
          (presents (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩) c r) :=
  hist_couple_chain (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩) r c

/-- A joint history of the actual valve account projects to a chain of valid presents of the coupled
valve whole, with the retained translated inputs. -/
theorem valve_joint_hist_presents (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop)
    (c : Cfg) (r : List ({e : Ext // ExtAdm P e} × Cfg)) (h : Hist (jAccR P K) c r) :
    Chain (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩)
      (presents (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩) (kindsOf c)
        (simSteps kindsOf (fun _ e => cmdOf P e) c r)) ∧
    (presents (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩) (kindsOf c)
        (simSteps kindsOf (fun _ e => cmdOf P e) c r)).map OPres.x = r.map (cmdOf P ∘ Prod.fst) := by
  refine ⟨((valve_hist_presents P K (kindsOf c) _).1 (valve_hist_sim P hP hs K c r h)).2, ?_⟩
  refine Eq.trans (presents_inputs ..) (Eq.trans (simSteps_word ..) ?_)
  clear h
  induction r generalizing c with
  | nil => rfl
  | cons a r ih =>
      obtain ⟨e, c'⟩ := a
      simp only [trWord, List.map_cons, Function.comp]
      exact congrArg (_ :: ·) (ih c')

/-- **The supplied `Kopen`: admissible is not formed.**  The borne state `(0, 6)` has a zero-step history
(it is `Kopen`-admissible) and, on a particular input, no one-step history (no present is formed). -/
theorem valve_Kopen_hist :
    Hist (valveK MV Kopen) ((0 : Int), (6 : Int)) [] ∧
    ∃ x, ∀ s', ¬ Hist (valveK MV Kopen) ((0 : Int), (6 : Int)) [(x, s')] := by
  obtain ⟨hadm, x, hx⟩ := MV_Kopen_deadlock
  refine ⟨hadm, x, fun s' h => ?_⟩
  obtain ⟨-, hst, hs'⟩ := (hist_cons (valveK MV Kopen) _ x s' []).1 h
  exact hx s' ⟨hst, hs'⟩

end ASIInterp.Valve
