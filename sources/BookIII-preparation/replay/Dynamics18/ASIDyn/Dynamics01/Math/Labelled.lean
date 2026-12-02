import ASIMath.Realization

/-!
# ASIDyn.Dynamics01.Math.Labelled — typed operations on a dynamics: labelled words, replay at a chosen start

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 construction.  Generic over the time order, the presents, the retained key and the operation type.
No direct Mathlib import (Cascade 3.0.0 imports Mathlib).

## Why this file exists

`ASIMath.Trace` realizes supplied retained pieces (`KPiece`, `Realizes`, `krun_lift`) but an event piece carries only
its two retained readouts: `EvFit` may answer a witnessed event by ANY event with the same readouts.  A typed
operation with operands (which edit, with which datum, with which participants) is not kept.  Here the event relation
is indexed by an operation `o : O`, the supplied pieces carry `o`, and replay must use the SAME `o`.

This is the generic form of the labelled-word layer that MathDev19 built for one edit dynamics
(`MemberEdits.Dynamics`: `LPiece`, `LReal`, `lreal_lift`, `lreal_realizes`).  That file is a comparison extract, not a
dependency: nothing is imported from it.  Correspondence: `OpPiece`/`OpRealizes`/`opRealizes_lift`/
`opRealizes_realizes` here, with `Ev := C.LEv`, `π := key P ρ`, are its `LPiece`/`LReal`/`lreal_lift`/`lreal_realizes`.

## Objects

* `Ev : O → V → V → Prop` — an operation-indexed step relation on presents.  `hEv : ∀ o x y, Ev o x y → D.E x y`
  says every labelled step is an event of `D` (the *erasure* premise).
* `OpFitAt D Ev π o` — **replay of one operation at the key `π`**: an `o`-step witnessed at `x` is answered, from
  every formed `x'` with `π x' = π x`, by an `o`-step with the same retained end.  A hypothesis, per operation.
* `OpPiece`, `OpRealizes`, `OpKRun` — supplied pieces with the operation recorded on every event piece; a realization
  through shared presents; a supplied retained history whose pieces are witnessed independently.
* `sesWord`, `SESReal` — one segment–event–segment history and the explicit content of its realization.

## Results

* `opRealizes_realizes`, `opRealizes_run` (**erasure**): forgetting labels gives the inherited `Realizes`; with the
  inherited time chain `KChain` it is an actual `Run`.
* `opKRun_lift`, `opRealizes_lift` (**replay**): under `SegFit` and `OpFitAt` for the operations that occur in the
  word (`WordFit`), a supplied history is realized from every formed start with the right key, every profile, event
  time, operation and readout kept.
* `ses_replay`: the segment–event–segment case with its content unpacked (`SESReal`): the event's two presents are
  the actual end of the first segment and the actual start of the second.
* `opFitAt_iff_stepsLift`: `OpFitAt` at a fixed operation IS Cascade's `Coarsening.StepsLift` for the key on the
  subtype of formed presents and the `o`-step relation.  `op_backAtTargets`: with `SegFit`, the one-operation dynamics
  `withEv D (Ev o)` satisfies Cascade's formed-relative `StepsLiftAtTargets` through the inherited
  `driven_backAtTargets`.

Scope.  `SegFit` and `OpFitAt` are hypotheses.  Nothing here shows they hold for a given dynamics, and no converse
(replay ⇒ fitting of profiles) is claimed.  Route reachability alone does not give `OpFitAt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath

universe u v w z

noncomputable section

section Labelled
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]

/-! ## A dynamics with its event relation replaced -/

/-- `D` with the event relation `E` (between formed presents) in place of `D.E`; segments and formation kept. -/
def withEv (D : Dyn T V) (E : V → V → Prop) (hE : ∀ x y, E x y → D.Φ x ∧ D.Φ y) : Dyn T V where
  L := D.L
  Φ := D.Φ
  E := E
  formed := D.formed
  unit := D.unit
  ev_valid := fun {x y} h => hE x y h

/-- Two dynamics with the same segment law, formation and events are equal. -/
theorem dyn_ext {D D' : Dyn T V} (hL : D.L = D'.L) (hΦ : D.Φ = D'.Φ) (hE : D.E = D'.E) : D = D' := by
  obtain ⟨L, Φ, E, f, un, e⟩ := D
  obtain ⟨L', Φ', E', f', un', e'⟩ := D'
  dsimp only at hL hΦ hE
  subst hL hΦ hE
  rfl

/-- Segment fitting does not read the event relation. -/
theorem segFit_withEv {D : Dyn T V} {π : V → K} {E : V → V → Prop} {hE} (hs : SegFit D π) :
    SegFit (withEv D E hE) π := hs

/-- Runs of the dynamics with a smaller event relation are runs of `D`. -/
theorem run_of_withEv {D : Dyn T V} {E : V → V → Prop} {hE} (hsub : ∀ x y, E x y → D.E x y) {a c : T}
    {x y : V} (r : Run (withEv D E hE) a c x y) : Run D a c x y :=
  Run.map_dyn (D := withEv D E hE) (D' := D) (fun h => h) (fun {x y} h => hsub x y h) r

/-! ## Replay of one operation at a retained key -/

/-- **Replay of the operation `o` at the key `π`.**  An `o`-step witnessed at `x` is answered from every formed
`x'` with the same retained value by an `o`-step with the same retained end. -/
def OpFitAt (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (o : O) : Prop :=
  ∀ x y x' : V, Ev o x y → D.Φ x' → π x' = π x → ∃ y', Ev o x' y' ∧ π y' = π y

/-- Replay of every operation gives the inherited (unlabelled) event fitting, when the labels cover the events. -/
theorem evFit_of_opFit {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}
    (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : ∀ o, OpFitAt D Ev π o) : EvFit D π := by
  intro x y x' hE hx' hπ
  obtain ⟨o, ho⟩ := hcov x y hE
  obtain ⟨y', hy', e⟩ := h o x y x' ho hx' hπ
  exact ⟨y', hEv o x' y' hy', e⟩

/-- Replay of one operation is the inherited event fitting of the one-operation dynamics. -/
theorem evFit_withEv_op {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K} {o : O} {hE}
    (h : OpFitAt D Ev π o) : EvFit (withEv D (Ev o) hE) π :=
  fun {x y x'} hxy hx' hπ => h x y x' hxy hx' hπ

/-! ## Supplied pieces with the operation recorded -/

/-- A supplied piece: a segment profile over `[a,b]`, or an event at `a` of the operation `o` with its two retained
readouts. -/
inductive OpPiece (T : Type u) (K : Type w) (O : Type z) : Type (max u w z)
  | seg (a b : T) (q : T → K) : OpPiece T K O
  | evt (a : T) (o : O) (k l : K) : OpPiece T K O

/-- Forgetting the operation. -/
def OpPiece.forget : OpPiece T K O → KPiece T K
  | OpPiece.seg a b q => KPiece.seg a b q
  | OpPiece.evt a _ k l => KPiece.evt a k l

/-- The operations of a word with their times, in order. -/
def opsOf : List (OpPiece T K O) → List (T × O)
  | [] => []
  | OpPiece.seg _ _ _ :: ms => opsOf ms
  | OpPiece.evt a o _ _ :: ms => (a, o) :: opsOf ms

/-- **A realization of a labelled word**: each segment piece is a `D`-segment with the supplied retained profile,
each event piece a step of the supplied operation with the supplied readouts; consecutive pieces share ONE
present. -/
def OpRealizes (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) : List (OpPiece T K O) → V → V → Prop
  | [], x, y => x = y ∧ D.Φ x
  | OpPiece.seg a b q :: ms, x, y =>
      ∃ p : T → V, a ≤ b ∧ D.L.Adm a b p ∧ p a = x ∧ Agree a b (fun t => π (p t)) q ∧
        OpRealizes D Ev π ms (p b) y
  | OpPiece.evt _ o k l :: ms, x, y =>
      ∃ z : V, Ev o x z ∧ π x = k ∧ π z = l ∧ OpRealizes D Ev π ms z y

/-- **A supplied retained history**: each segment profile is the trace of SOME `D`-segment, each event the readouts
of SOME step of the recorded operation; consecutive pieces share a retained value.  The pieces may be witnessed at
different presents. -/
def OpKRun (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) : List (OpPiece T K O) → K → K → Prop
  | [], k, l => k = l ∧ ∃ x, D.Φ x ∧ π x = k
  | OpPiece.seg a b q :: ms, k, l =>
      a ≤ b ∧ (∃ p : T → V, D.L.Adm a b p ∧ Agree a b (fun t => π (p t)) q) ∧ q a = k ∧
        OpKRun D Ev π ms (q b) l
  | OpPiece.evt _ o k₁ l₁ :: ms, k, l =>
      k = k₁ ∧ (∃ x y, Ev o x y ∧ π x = k₁ ∧ π y = l₁) ∧ OpKRun D Ev π ms l₁ l

variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

/-! ## Erasure to the inherited realization and run -/

/-- **Erasure.**  A labelled realization is an inherited realization of the forgotten pieces, through the same
presents. -/
theorem opRealizes_realizes (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y →
      Realizes D π (ms.map OpPiece.forget) x y
  | [], _, _, h => h
  | OpPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
    exact ⟨p, hab, hp, hpa, hag, opRealizes_realizes hEv ms (p b) y hr⟩
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, hev, hk, hl, hr⟩ := h
    exact ⟨z, hEv o x z hev, hk, hl, opRealizes_realizes hEv ms z y hr⟩

/-- **A labelled realization of time-chained pieces is a run**, by the inherited `realizes_run`. -/
theorem opRealizes_run (hEv : ∀ o x y, Ev o x y → D.E x y) (ms : List (OpPiece T K O)) (a c : T) (x y : V)
    (hc : KChain a (ms.map OpPiece.forget) c) (h : OpRealizes D Ev π ms x y) : Run D a c x y :=
  realizes_run _ a c x y hc (opRealizes_realizes hEv ms x y h)

/-- **Soundness**: a labelled realization has the supplied retained history through its own traces. -/
theorem opRealizes_kRun :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y → OpKRun D Ev π ms (π x) (π y)
  | [], x, _, h => ⟨congrArg π h.1, ⟨x, h.2, rfl⟩⟩
  | OpPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
    have hqa : q a = π x := by
      rw [← hpa]
      exact (hag a (tle_refl a) hab).symm
    have ih := opRealizes_kRun ms (p b) y hR
    have hb : π (p b) = q b := hag b hab (tle_refl b)
    rw [hb] at ih
    exact ⟨hab, ⟨p, hp, hag⟩, hqa, ih⟩
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, hE, hx, hz, hR⟩ := h
    have ih := opRealizes_kRun ms z y hR
    rw [hz] at ih
    exact ⟨hx, ⟨x, z, hE, hx, hz⟩, ih⟩

/-- Forgetting the operations of a supplied history gives an inherited `KRun`. -/
theorem opKRun_kRun (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ (ms : List (OpPiece T K O)) (k l : K), OpKRun D Ev π ms k l → KRun D π (ms.map OpPiece.forget) k l
  | [], _, _, h => h
  | OpPiece.seg a b q :: ms, k, l, h => by
    obtain ⟨hab, hp, hqa, hr⟩ := h
    exact ⟨hab, hp, hqa, opKRun_kRun hEv ms (q b) l hr⟩
  | OpPiece.evt a o k₁ l₁ :: ms, k, l, h => by
    obtain ⟨hk, ⟨x, y, hE, hx, hy⟩, hr⟩ := h
    exact ⟨hk, ⟨x, y, hEv o x y hE, hx, hy⟩, opKRun_kRun hEv ms l₁ l hr⟩

/-! ## Replay of a supplied history from a chosen start -/

/-- The operations occurring in the word replay at the key. -/
def WordFit (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (ms : List (OpPiece T K O)) : Prop :=
  ∀ (a : T) (o : O) (k l : K), OpPiece.evt a o k l ∈ ms → OpFitAt D Ev π o

theorem WordFit.tail {m : OpPiece T K O} {ms : List (OpPiece T K O)} (h : WordFit D Ev π (m :: ms)) :
    WordFit D Ev π ms :=
  fun a o k l hm => h a o k l (List.mem_cons.2 (Or.inr hm))

theorem WordFit.head {a : T} {o : O} {k l : K} {ms : List (OpPiece T K O)}
    (h : WordFit D Ev π (OpPiece.evt a o k l :: ms)) : OpFitAt D Ev π o :=
  h a o k l (List.mem_cons.2 (Or.inl rfl))

theorem wordFit_of_opFit (h : ∀ o, OpFitAt D Ev π o) (ms : List (OpPiece T K O)) : WordFit D Ev π ms :=
  fun _ o _ _ _ => h o

/-- **Replay from every formed start.**  Under `SegFit` and replay of the operations that occur, a supplied
retained history is realized from every formed present with the right retained start: every segment profile, every
event time, operation and readout is kept, and the event presents are the shared presents of the realization. -/
theorem opKRun_lift (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π) :
    ∀ (ms : List (OpPiece T K O)) (k l : K) (x' : V), WordFit D Ev π ms → OpKRun D Ev π ms k l →
      D.Φ x' → π x' = k → ∃ y' : V, OpRealizes D Ev π ms x' y' ∧ π y' = l
  | [], _, _, x', _, hr, hx', hπ => ⟨x', ⟨rfl, hx'⟩, hπ.trans hr.1⟩
  | OpPiece.seg a b q :: ms, k, l, x', hw, hr, hx', hπ => by
    obtain ⟨hab, ⟨p, hp, hag⟩, hqa, hr'⟩ := hr
    have hπ' : π x' = π (p a) := by
      rw [hπ, ← hqa]
      exact (hag a (tle_refl a) hab).symm
    obtain ⟨p', hp', hpa, hag'⟩ := hs hab hp x' hx' hπ'
    have hb : π (p' b) = q b := (hag' b hab (tle_refl b)).trans (hag b hab (tle_refl b))
    obtain ⟨y', hR, hy'⟩ :=
      opKRun_lift hEv hs ms (q b) l (p' b) hw.tail hr' (D.formed hp' b hab (tle_refl b)) hb
    exact ⟨y', ⟨p', hab, hp', hpa, fun t h1 h2 => (hag' t h1 h2).trans (hag t h1 h2), hR⟩, hy'⟩
  | OpPiece.evt a o k₁ l₁ :: ms, k, l, x', hw, hr, hx', hπ => by
    obtain ⟨hk, ⟨x, y, hE, hx, hy⟩, hr'⟩ := hr
    have hπ' : π x' = π x := by rw [hπ, hk, hx]
    obtain ⟨z, hEz, hz⟩ := hw.head x y x' hE hx' hπ'
    obtain ⟨y', hR, hy'⟩ :=
      opKRun_lift hEv hs ms l₁ l z hw.tail hr' (D.ev_valid (hEv o x' z hEz)).2 (hz.trans hy)
    exact ⟨y', ⟨z, hEz, hπ'.trans hx, hz.trans hy, hR⟩, hy'⟩

/-- **Replay of a realized history at another start with the same key.** -/
theorem opRealizes_lift (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    {ms : List (OpPiece T K O)} (hw : WordFit D Ev π ms) {x y x' : V} (h : OpRealizes D Ev π ms x y)
    (hx' : D.Φ x') (hπ : π x' = π x) : ∃ y' : V, OpRealizes D Ev π ms x' y' ∧ π y' = π y :=
  opKRun_lift hEv hs ms (π x) (π y) x' hw (opRealizes_kRun ms x y h) hx' hπ

/-! ## One segment–event–segment history -/

/-- The supplied history: profile `q₁` on `[a,b]`, the operation `o` at `b`, profile `q₂` on `[b,c]`. -/
def sesWord (a b c : T) (q₁ q₂ : T → K) (o : O) : List (OpPiece T K O) :=
  [OpPiece.seg a b q₁, OpPiece.evt b o (q₁ b) (q₂ b), OpPiece.seg b c q₂]

/-- The pieces are chained in time from `a` to `c`, with the event at `b`. -/
theorem sesWord_chain (a b c : T) (q₁ q₂ : T → K) (o : O) :
    KChain a ((sesWord a b c q₁ q₂ o).map OpPiece.forget) c :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Only the one operation has to replay. -/
theorem wordFit_ses {a b c : T} {q₁ q₂ : T → K} {o : O} (he : OpFitAt D Ev π o) :
    WordFit D Ev π (sesWord a b c q₁ q₂ o) := by
  intro a' o' k l hm
  have hm' : OpPiece.evt a' o' k l ∈
      [OpPiece.seg a b q₁, OpPiece.evt b o (q₁ b) (q₂ b), OpPiece.seg b c q₂] := hm
  rcases List.mem_cons.1 hm' with h | hm'
  · cases h
  rcases List.mem_cons.1 hm' with h | hm'
  · cases h
    exact he
  rcases List.mem_cons.1 hm' with h | hm'
  · cases h
  · cases hm'

/-- **The content of a realized segment–event–segment history from `x'`.**  `p₁` is the first segment from `x'`,
`p₂` the second; the event of operation `o` relates the actual end `p₁ b` of the first to the actual start `p₂ b` of
the second; both supplied profiles are kept on their whole intervals. -/
structure SESReal (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (a b c : T) (q₁ q₂ : T → K) (o : O)
    (x' : V) (p₁ p₂ : T → V) : Prop where
  le₁ : a ≤ b
  le₂ : b ≤ c
  adm₁ : D.L.Adm a b p₁
  start : p₁ a = x'
  prof₁ : Agree a b (fun t => π (p₁ t)) q₁
  ev : Ev o (p₁ b) (p₂ b)
  adm₂ : D.L.Adm b c p₂
  prof₂ : Agree b c (fun t => π (p₂ t)) q₂

variable {a b c : T} {q₁ q₂ : T → K} {o : O} {x' : V} {p₁ p₂ : T → V}

/-- Both event readouts are the supplied ones. -/
theorem SESReal.readouts (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) :
    π (p₁ b) = q₁ b ∧ π (p₂ b) = q₂ b :=
  ⟨h.prof₁ b h.le₁ (tle_refl b), h.prof₂ b (tle_refl b) h.le₂⟩

/-- The unpacked content is a labelled realization of the word. -/
theorem SESReal.realizes (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) :
    OpRealizes D Ev π (sesWord a b c q₁ q₂ o) x' (p₂ c) :=
  ⟨p₁, h.le₁, h.adm₁, h.start, h.prof₁, p₂ b, h.ev, h.readouts.1, h.readouts.2,
    p₂, h.le₂, h.adm₂, rfl, h.prof₂, rfl, D.formed h.adm₂ c h.le₂ (tle_refl c)⟩

/-- A labelled realization of the word has the unpacked content. -/
theorem sesReal_of_realizes {y' : V} (h : OpRealizes D Ev π (sesWord a b c q₁ q₂ o) x' y') :
    ∃ p₁ p₂ : T → V, SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂ ∧ p₂ c = y' := by
  obtain ⟨p₁, hab, hp₁, hpa, hag₁, z, hE, -, -, p₂, hbc, hp₂, hpb, hag₂, hend, -⟩ := h
  subst hpb
  exact ⟨p₁, p₂, ⟨hab, hbc, hp₁, hpa, hag₁, hE, hp₂, hag₂⟩, hend⟩

/-- **The timed run of a realized segment–event–segment history**, over `[a, c]`, by erasure and the time chain. -/
theorem SESReal.run (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) : Run D a c x' (p₂ c) :=
  opRealizes_run hEv _ a c x' (p₂ c) (sesWord_chain a b c q₁ q₂ o) h.realizes

/-- **Replay of one segment–event–segment history at a chosen start.**  If the supplied history is witnessed
piecewise (`OpKRun`), `D` fits segments at `π` and the ONE operation `o` replays at `π`, then from every formed `x'`
with the supplied retained start there are segments `p₁`, `p₂` realizing it: the same profiles, the same event time
`b`, the same operation, the same readouts, and the same retained end. -/
theorem ses_replay (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π) (he : OpFitAt D Ev π o) {l : K}
    (hk : OpKRun D Ev π (sesWord a b c q₁ q₂ o) (q₁ a) l) (x' : V) (hx' : D.Φ x') (hπ : π x' = q₁ a) :
    ∃ p₁ p₂ : T → V, SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂ ∧ π (p₂ c) = l := by
  obtain ⟨y', hR, hy'⟩ := opKRun_lift hEv hs _ (q₁ a) l x' (wordFit_ses he) hk hx' hπ
  obtain ⟨p₁, p₂, hses, hend⟩ := sesReal_of_realizes hR
  exact ⟨p₁, p₂, hses, by rw [hend]; exact hy'⟩

end Labelled

/-! ## The connection to Cascade's step lifting, at a fixed operation -/

section CascadeLink

open Cascade.Coarsening

/-- **Replay of one operation IS Cascade's `StepsLift` on formed presents.**  For a fixed operation `o` whose steps
relate formed presents, `OpFitAt D Ev π o` is exactly `Cascade.Coarsening.StepsLift` for the key restricted to the
subtype of formed presents and the `o`-step relation on it. -/
theorem opFitAt_iff_stepsLift {T : Type w} {V K : Type u} {O : Type z} [LE T] (D : Dyn T V)
    (Ev : O → V → V → Prop) (π : V → K) (o : O)
    (hΦ : ∀ x y, Ev o x y → D.Φ x ∧ D.Φ y) :
    OpFitAt D Ev π o ↔
      StepsLift (fun x : {x : V // D.Φ x} => π x.1) (fun x y : {x : V // D.Φ x} => Ev o x.1 y.1) := by
  constructor
  · intro h x y' hp
    obtain ⟨u, w, huw, hu, hw⟩ := hp
    obtain ⟨y₁, hE, hy⟩ := h u.1 w.1 x.1 huw x.2 hu.symm
    exact ⟨⟨y₁, (hΦ _ _ hE).2⟩, hE, hy.trans hw⟩
  · intro h x y x' hE hx' hπ
    obtain ⟨y', hE', hy'⟩ :=
      h ⟨x', hx'⟩ (π y) ⟨⟨x, (hΦ x y hE).1⟩, ⟨y, (hΦ x y hE).2⟩, hE, hπ.symm, rfl⟩
    exact ⟨y'.1, hE', hy'⟩

/-- **The one-operation dynamics at Cascade's formed-relative interface**, through the inherited fitting bridge
`driven_backAtTargets`.  Scope: the timed key and the run relation of `withEv D (Ev o)` (segments of `D`, events of
the one operation); it is the endpoint-key statement, the profile-level statement being `opKRun_lift`. -/
theorem op_backAtTargets {T V K : Type u} {O : Type z} [LE T] [Std.IsLinearOrder T] {D : Dyn T V}
    {Ev : O → V → V → Prop} {π : V → K} {o : O}
    (hΦ : ∀ x y, Ev o x y → D.Φ x ∧ D.Φ y) (hs : SegFit D π) (he : OpFitAt D Ev π o) :
    RestrictedStepsLift.StepsLiftAtTargets (timedBoundary π) (RunRel (withEv D (Ev o) hΦ)) :=
  driven_backAtTargets (D := withEv D (Ev o) hΦ) (segFit_withEv hs) (evFit_withEv_op he)

end CascadeLink

end

end ASIMath.Dynamics
