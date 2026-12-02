import ASIDyn.Dynamics01.Math.Labelled

/-!
# ASIDyn.Dynamics03.Math.Relabel — label maps on typed words, and two events at one scheduled instant

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 construction.  Generic over the time order, the presents, the retained key and the operation types.
Depends on the layout-corrected Dynamics01 leaf `ASIDyn.Dynamics01.Math.Labelled` only.

## Why this file exists

Dynamics01 gave labelled words (`OpPiece`, `OpRealizes`, `OpKRun`, `opKRun_lift`) for ONE operation family.
Dynamics03 puts two families on one connected pair.  Two generic things are needed before any pair is mentioned.

* **Label maps.**  A word over an operation type `O` is carried to a word over `O'` along `f : O → O'`
  (`OpPiece.mapOp`).  If every `o`-step is an `f o`-step, a realization of the word is a realization of the relabelled
  word THROUGH THE SAME PRESENTS (`opRealizes_mapOp`); if the `f o`-steps are exactly the `o`-steps the converse
  holds (`opRealizes_of_mapOp`) and replay transfers (`opFitAt_mapOp`).  This is how a history of one family is read
  inside the mixed dynamics, and read back.
* **What a realized word keeps.**  `opRealizes_split` (positional): an event piece of a realized word is carried by
  a step of the RECORDED operation ON THE REALIZING CHAIN, between a realization of the pieces before it and a
  realization of the pieces after it.  `opRealizes_evt_mem` is the weaker existence statement (some step of that
  operation with those readouts exists); that much already follows from the merely supplied history
  (`opKRun_evt_mem`).
  `opRealizes_evt_time`, `opKRun_evt_time`: the recorded TIME of an event piece is not read by `OpRealizes` or
  `OpKRun`; only the time chain `KChain` reads it.
* **Two events at one instant.**  `seesWord`: segment, event `o₁`, event `o₂`, segment, with both events at the one
  scheduled instant `b`.  `SEESReal` is the unpacked content of a realization: the two segments, the two actual
  event endpoints `p₁ b`, `p₂ b`, and the INTERMEDIATE present `m` between the events.  `SEESReal.swap` records what
  an exchange of the two events is at word level: the same segments, the same time, the same actual endpoints, the
  other order, and another intermediate present.  It is a re-packaging; the content of an exchange is producing the
  two steps of the other order, which is the business of `ASIDyn.Dynamics03.Math.Exchange`.

Scope.  Nothing here shows that any exchange exists.  Replay of a FIXED word (`opKRun_lift`) keeps the order and
every readout; an exchange changes the order and the intermediate readout.  The two are different statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath

universe u v w z z'

noncomputable section

section Relabel
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} {O' : Type z'} [LE T] [Std.IsLinearOrder T]

/-! ## Label maps -/

/-- Relabel the operation of an event piece; segment pieces, times and readouts are kept. -/
def OpPiece.mapOp (f : O → O') : OpPiece T K O → OpPiece T K O'
  | OpPiece.seg a b q => OpPiece.seg a b q
  | OpPiece.evt a o k l => OpPiece.evt a (f o) k l

/-- Relabelling does not change the unlabelled piece. -/
theorem OpPiece.forget_mapOp (f : O → O') (m : OpPiece T K O) : (m.mapOp f).forget = m.forget := by
  cases m <;> rfl

/-- Relabelling does not change the unlabelled word (so the time chain `KChain` is the same). -/
theorem forget_map_mapOp (f : O → O') :
    ∀ ms : List (OpPiece T K O), (ms.map (OpPiece.mapOp f)).map OpPiece.forget = ms.map OpPiece.forget
  | [] => rfl
  | m :: ms => by
    show (m.mapOp f).forget :: (ms.map (OpPiece.mapOp f)).map OpPiece.forget = m.forget :: ms.map OpPiece.forget
    rw [OpPiece.forget_mapOp, forget_map_mapOp f ms]

/-- **Embedding along a label map.**  If `D'` admits `D`'s segments and formation and every `o`-step is an
`f o`-step, a realization of a word is a realization of the relabelled word through the same presents. -/
theorem opRealizes_mapOp {D D' : Dyn T V} {Ev : O → V → V → Prop} {Ev' : O' → V → V → Prop} {π : V → K}
    (f : O → O') (hL : ∀ {a b : T} {p : T → V}, D.L.Adm a b p → D'.L.Adm a b p) (hΦ : ∀ x, D.Φ x → D'.Φ x)
    (hEv : ∀ o x y, Ev o x y → Ev' (f o) x y) :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y →
      OpRealizes D' Ev' π (ms.map (OpPiece.mapOp f)) x y
  | [], _, _, h => ⟨h.1, hΦ _ h.2⟩
  | OpPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
    exact ⟨p, hab, hL hp, hpa, hag, opRealizes_mapOp f hL hΦ hEv ms (p b) y hr⟩
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, hev, hk, hl, hr⟩ := h
    exact ⟨z, hEv o x z hev, hk, hl, opRealizes_mapOp f hL hΦ hEv ms z y hr⟩

/-- **Reading a relabelled realization back.**  If `D` admits `D'`'s segments and formation and every `f o`-step is
an `o`-step, a realization of the relabelled word is a realization of the original word through the same presents. -/
theorem opRealizes_of_mapOp {D D' : Dyn T V} {Ev : O → V → V → Prop} {Ev' : O' → V → V → Prop} {π : V → K}
    (f : O → O') (hL : ∀ {a b : T} {p : T → V}, D'.L.Adm a b p → D.L.Adm a b p) (hΦ : ∀ x, D'.Φ x → D.Φ x)
    (hEv : ∀ o x y, Ev' (f o) x y → Ev o x y) :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D' Ev' π (ms.map (OpPiece.mapOp f)) x y →
      OpRealizes D Ev π ms x y
  | [], _, _, h => ⟨h.1, hΦ _ h.2⟩
  | OpPiece.seg a b q :: ms, x, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
    exact ⟨p, hab, hL hp, hpa, hag, opRealizes_of_mapOp f hL hΦ hEv ms (p b) y hr⟩
  | OpPiece.evt a o k l :: ms, x, y, h => by
    obtain ⟨z, hev, hk, hl, hr⟩ := h
    exact ⟨z, hEv o x z hev, hk, hl, opRealizes_of_mapOp f hL hΦ hEv ms z y hr⟩

/-- **Replay transfers along a label map** when the `f o`-steps are exactly the `o`-steps and formation is the
same: replay of `o` in the one-family dynamics is replay of `f o` in the larger one. -/
theorem opFitAt_mapOp {D D' : Dyn T V} {Ev : O → V → V → Prop} {Ev' : O' → V → V → Prop} {π : V → K}
    (f : O → O') {o : O} (hΦ : ∀ x, D'.Φ x → D.Φ x) (hto : ∀ x y, Ev o x y → Ev' (f o) x y)
    (hfrom : ∀ x y, Ev' (f o) x y → Ev o x y) (h : OpFitAt D Ev π o) : OpFitAt D' Ev' π (f o) := by
  intro x y x' hE hx' hπ
  obtain ⟨y', hy', e⟩ := h x y x' (hfrom x y hE) (hΦ x' hx') hπ
  exact ⟨y', hto x' y' hy', e⟩

/-! ## What a realized word keeps -/

variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

/-- **An event piece of a realized word is carried by a step on the realizing chain.**  If the word is
`pre ++ evt a o k l :: post`, a realization from `x` to `y` splits at two presents `u`, `v`: the pieces before are
realized from `x` to `u`, the RECORDED operation `o` steps from `u` to `v` with the recorded readouts, and the
pieces after are realized from `v` to `y`.  (Adopted from the separated review, probe P10.) -/
theorem opRealizes_split (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ (pre post : List (OpPiece T K O)) (a : T) (o : O) (k l : K) (x y : V),
      OpRealizes D Ev π (pre ++ OpPiece.evt a o k l :: post) x y →
        ∃ u v : V, OpRealizes D Ev π pre x u ∧ Ev o u v ∧ π u = k ∧ π v = l ∧ OpRealizes D Ev π post v y
  | [], post, a, o, k, l, x, y, h => by
    obtain ⟨z, hE, hk, hl, hr⟩ := h
    exact ⟨x, z, ⟨rfl, (D.ev_valid (hEv o x z hE)).1⟩, hE, hk, hl, hr⟩
  | OpPiece.seg a' b q :: pre, post, a, o, k, l, x, y, h => by
    obtain ⟨p, hab, hp, hpa, hag, hr⟩ := h
    obtain ⟨u, v, h1, hE, hk, hl, h2⟩ := opRealizes_split hEv pre post a o k l (p b) y hr
    exact ⟨u, v, ⟨p, hab, hp, hpa, hag, h1⟩, hE, hk, hl, h2⟩
  | OpPiece.evt a' o' k' l' :: pre, post, a, o, k, l, x, y, h => by
    obtain ⟨z, hE', hk', hl', hr⟩ := h
    obtain ⟨u, v, h1, hE, hk, hl, h2⟩ := opRealizes_split hEv pre post a o k l z y hr
    exact ⟨u, v, ⟨z, hE', hk', hl', h1⟩, hE, hk, hl, h2⟩

/-- The recorded time of an event piece is not read by a realization. -/
theorem opRealizes_evt_time (a a' : T) (o : O) (k l : K) (ms : List (OpPiece T K O)) (x y : V) :
    OpRealizes D Ev π (OpPiece.evt a o k l :: ms) x y ↔ OpRealizes D Ev π (OpPiece.evt a' o k l :: ms) x y :=
  Iff.rfl

/-- The recorded time of an event piece is not read by a supplied history either.  Time is enforced by the time
chain `KChain` (as in `opRealizes_run`), not by `OpRealizes` or `OpKRun`. -/
theorem opKRun_evt_time (a a' : T) (o : O) (k l : K) (ms : List (OpPiece T K O)) (k₀ l₀ : K) :
    OpKRun D Ev π (OpPiece.evt a o k l :: ms) k₀ l₀ ↔ OpKRun D Ev π (OpPiece.evt a' o k l :: ms) k₀ l₀ :=
  Iff.rfl

/-- **Existence form.**  For every event piece of a realized word there is SOME step of the recorded operation with
the recorded readouts.  This does not locate the step on the realizing chain (see `opRealizes_split` for that), and
the same conclusion already follows from the merely supplied history `OpKRun`. -/
theorem opRealizes_evt_mem :
    ∀ (ms : List (OpPiece T K O)) (x y : V), OpRealizes D Ev π ms x y →
      ∀ (a : T) (o : O) (k l : K), OpPiece.evt a o k l ∈ ms → ∃ u v : V, Ev o u v ∧ π u = k ∧ π v = l
  | [], _, _, _, _, _, _, _, hm => by cases hm
  | OpPiece.seg a' b q :: ms, x, y, h, a, o, k, l, hm => by
    obtain ⟨p, -, -, -, -, hr⟩ := h
    rcases List.mem_cons.1 hm with e | hm'
    · cases e
    · exact opRealizes_evt_mem ms (p b) y hr a o k l hm'
  | OpPiece.evt a' o' k' l' :: ms, x, y, h, a, o, k, l, hm => by
    obtain ⟨z, hev, hk, hl, hr⟩ := h
    rcases List.mem_cons.1 hm with e | hm'
    · cases e
      exact ⟨x, z, hev, hk, hl⟩
    · exact opRealizes_evt_mem ms z y hr a o k l hm'

/-- The existence form needs no realization: it already follows from the supplied history `OpKRun`, whose pieces
may be witnessed at unrelated presents.  (Adopted from the separated review, probe P3.) -/
theorem opKRun_evt_mem :
    ∀ (ms : List (OpPiece T K O)) (k l : K), OpKRun D Ev π ms k l →
      ∀ (a : T) (o : O) (k' l' : K), OpPiece.evt a o k' l' ∈ ms → ∃ u v : V, Ev o u v ∧ π u = k' ∧ π v = l'
  | [], _, _, _, _, _, _, _, hm => by cases hm
  | OpPiece.seg a' b q :: ms, k, l, h, a, o, k', l', hm => by
    obtain ⟨-, -, -, hr⟩ := h
    rcases List.mem_cons.1 hm with e | hm'
    · cases e
    · exact opKRun_evt_mem ms (q b) l hr a o k' l' hm'
  | OpPiece.evt a' o' k₁ l₁ :: ms, k, l, h, a, o, k', l', hm => by
    obtain ⟨-, hw, hr⟩ := h
    rcases List.mem_cons.1 hm with e | hm'
    · cases e
      exact hw
    · exact opKRun_evt_mem ms l₁ l hr a o k' l' hm'

/-! ## Two events at one scheduled instant -/

/-- The supplied history: profile `q₁` on `[a,b]`; at the instant `b` the operation `o₁` and then the operation
`o₂`, through the intermediate retained value `km`; profile `q₂` on `[b,c]`. -/
def seesWord (a b c : T) (q₁ q₂ : T → K) (o₁ o₂ : O) (km : K) : List (OpPiece T K O) :=
  [OpPiece.seg a b q₁, OpPiece.evt b o₁ (q₁ b) km, OpPiece.evt b o₂ km (q₂ b), OpPiece.seg b c q₂]

/-- The pieces are chained in time from `a` to `c`; both events are at `b`. -/
theorem seesWord_chain (a b c : T) (q₁ q₂ : T → K) (o₁ o₂ : O) (km : K) :
    KChain a ((seesWord a b c q₁ q₂ o₁ o₂ km).map OpPiece.forget) c :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The operations of the two-event word with their times, in order. -/
theorem seesWord_ops (a b c : T) (q₁ q₂ : T → K) (o₁ o₂ : O) (km : K) :
    opsOf (seesWord a b c q₁ q₂ o₁ o₂ km) = [(b, o₁), (b, o₂)] := rfl

/-- An event piece of the two-event word carries one of its two operations. -/
theorem seesWord_evt_mem {a b c : T} {q₁ q₂ : T → K} {o₁ o₂ : O} {km : K} {a' : T} {o' : O} {k l : K}
    (hm : OpPiece.evt a' o' k l ∈ seesWord a b c q₁ q₂ o₁ o₂ km) : o' = o₁ ∨ o' = o₂ := by
  have hm' : OpPiece.evt a' o' k l ∈
      [OpPiece.seg a b q₁, OpPiece.evt b o₁ (q₁ b) km, OpPiece.evt b o₂ km (q₂ b), OpPiece.seg b c q₂] := hm
  rcases List.mem_cons.1 hm' with e | hm'
  · cases e
  rcases List.mem_cons.1 hm' with e | hm'
  · cases e
    exact Or.inl rfl
  rcases List.mem_cons.1 hm' with e | hm'
  · cases e
    exact Or.inr rfl
  rcases List.mem_cons.1 hm' with e | hm'
  · cases e
  · cases hm'

/-- **The content of a realized two-event history from `x'`.**  `p₁` is the first segment from `x'`, `p₂` the
second; at the one instant `b` the operation `o₁` relates the actual end `p₁ b` of the first segment to the
intermediate present `m`, and `o₂` relates `m` to the actual start `p₂ b` of the second; both supplied profiles are
kept on their whole intervals. -/
structure SEESReal (D : Dyn T V) (Ev : O → V → V → Prop) (π : V → K) (a b c : T) (q₁ q₂ : T → K)
    (o₁ o₂ : O) (x' : V) (p₁ p₂ : T → V) (m : V) : Prop where
  le₁ : a ≤ b
  le₂ : b ≤ c
  adm₁ : D.L.Adm a b p₁
  start : p₁ a = x'
  prof₁ : Agree a b (fun t => π (p₁ t)) q₁
  ev₁ : Ev o₁ (p₁ b) m
  ev₂ : Ev o₂ m (p₂ b)
  adm₂ : D.L.Adm b c p₂
  prof₂ : Agree b c (fun t => π (p₂ t)) q₂

variable {a b c : T} {q₁ q₂ : T → K} {o₁ o₂ : O} {x' : V} {p₁ p₂ : T → V} {m : V}

/-- The readouts at the two actual event endpoints are the supplied ones. -/
theorem SEESReal.readouts (h : SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m) :
    π (p₁ b) = q₁ b ∧ π (p₂ b) = q₂ b :=
  ⟨h.prof₁ b h.le₁ (tle_refl b), h.prof₂ b (tle_refl b) h.le₂⟩

/-- The unpacked content is a labelled realization of the two-event word whose intermediate readout is the
readout of the intermediate present. -/
theorem SEESReal.realizes (h : SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m) :
    OpRealizes D Ev π (seesWord a b c q₁ q₂ o₁ o₂ (π m)) x' (p₂ c) :=
  ⟨p₁, h.le₁, h.adm₁, h.start, h.prof₁, m, h.ev₁, h.readouts.1, rfl, p₂ b, h.ev₂, rfl, h.readouts.2,
    p₂, h.le₂, h.adm₂, rfl, h.prof₂, rfl, D.formed h.adm₂ c h.le₂ (tle_refl c)⟩

/-- A labelled realization of the two-event word has the unpacked content, with an intermediate present of the
supplied intermediate readout. -/
theorem seesReal_of_realizes {km : K} {y' : V}
    (h : OpRealizes D Ev π (seesWord a b c q₁ q₂ o₁ o₂ km) x' y') :
    ∃ (p₁ p₂ : T → V) (m : V), SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m ∧ π m = km ∧ p₂ c = y' := by
  obtain ⟨p₁, hab, hp₁, hpa, hag₁, m, hE₁, -, hm, z, hE₂, -, -, p₂, hbc, hp₂, hpb, hag₂, hend, -⟩ := h
  subst hpb
  exact ⟨p₁, p₂, m, ⟨hab, hbc, hp₁, hpa, hag₁, hE₁, hE₂, hp₂, hag₂⟩, hm, hend⟩

/-- **The timed run of a realized two-event history**, over `[a, c]`, by erasure and the time chain. -/
theorem SEESReal.run (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m) : Run D a c x' (p₂ c) :=
  opRealizes_run hEv _ a c x' (p₂ c) (seesWord_chain a b c q₁ q₂ o₁ o₂ (π m)) h.realizes

/-- The two events are a zero-span run at the scheduled instant, through the intermediate present. -/
theorem SEESReal.run_instant (hEv : ∀ o x y, Ev o x y → D.E x y)
    (h : SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m) : Run D b b (p₁ b) (p₂ b) :=
  Run.seq (Run.ev (hEv o₁ _ _ h.ev₁)) (Run.ev (hEv o₂ _ _ h.ev₂))

/-- **An exchange at word level.**  If, between the SAME two actual event endpoints, the operation `o₂` has a step
to some `m'` and `o₁` a step from `m'`, the history with the two events in the other order is realized with the same
segments, the same scheduled time, the same actual endpoints and both whole profiles.  The intermediate present, and
with it the intermediate readout `π m'`, is the alternate one.  This lemma only re-packages; it does not produce the
two steps. -/
theorem SEESReal.swap (h : SEESReal D Ev π a b c q₁ q₂ o₁ o₂ x' p₁ p₂ m) {m' : V}
    (h₁ : Ev o₂ (p₁ b) m') (h₂ : Ev o₁ m' (p₂ b)) :
    SEESReal D Ev π a b c q₁ q₂ o₂ o₁ x' p₁ p₂ m' :=
  ⟨h.le₁, h.le₂, h.adm₁, h.start, h.prof₁, h₁, h₂, h.adm₂, h.prof₂⟩

end Relabel

end

end ASIMath.Dynamics
