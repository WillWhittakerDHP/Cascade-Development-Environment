import ASIMath.TimedInput.ContextRegroup
import ASIDyn.Dynamics11.Math.Receiver

/-!
# ASIDyn.Dynamics11.Math.Idle — the idle-partner regime of the nest, and where regrouping stops applying

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 construction.  Real time.  Generic.  No physics.

## What is compared

The accepted `regroup_run_iff` relates the two parenthesizations of THREE IDLE-PARTNER components
(`left3 = (1 2) 3`, `right3 = 1 (2 3)`): every event is one component's own event while the other two presents are
kept, the inner pair carries no constraint, and the outer join carries the full ternary compatibility.  The nest of
`Nest`/`Receiver` has typed events in which all three parts take part.  This file checks exactly how the two meet.

## Recovery in the idle-partner regime (checked specializations)

* `nestPair` — `pairDyn (pairDyn D₁ D₂ π₁ π₂ C) D₃ …`: the idle-partner pair of an idle-partner pair, the inner pair
  carrying its OWN connector `C`.
* `idleConn_nest_dyn_eq`: Dynamics01's `idleConn` applied twice (the outer one to the inner one's dynamics) has
  dynamics `nestPair`, by `idle_dyn_eq` twice.
* `idle3` — the flat three-part account with the three operations "part `i` makes an event of its own, the other two
  keep their presents" (`Side3`).  `idle3_nested_E_iff`, `idle3_nested_dyn_eq`: its nest IS `nestPair` (equal as
  dynamics).  So the nest construction of this commission has the idle-partner pair-of-pairs as a special case.
* `nestPair_run_iff_left3`: moving the inner connector to the outer join (`C₃ := C ∧ C'`) does not change the runs —
  the premise shape of `regroup_run_iff`.
* `nestPair_run_iff_right3`, `idle3_nested_run_iff_right3`, `idle3_flat_run_iff_right3` (**regrouping recovered**):
  runs of the idle nest, and of the flat idle account, are exactly the runs of `right3` under the merged ternary
  compatibility, through `assoc3` (through the identity for the flat account).
* `nestPair_pRunC_iff`: the accepted `pRunC_iff` with the idle-partner pair as the first component — inside every
  boundary-reading context the pair may be replaced by its trace machine at its joint key, under the pair's
  unlabelled segment and event fitting.

## The scope boundary for the one-way receiver nest

`recvNest … .conn.dyn` has ONLY shared events (`OneWay.event_has_op`): no receiver event of its own and no branch
in which the pair acts while the receiver present is kept.  Therefore:

* `recvNest_sev_pair_event`, `recvNest_run_pair`: when the receiver's formation is determinate and an outer event
  leaves the output unchanged, that event is the idle-partner event "the pair acts, the receiver is kept"; a run all
  of whose events keep the output is a run of the idle-partner pair.
* `recvNest_run_of_pair`, `recvNest_run_iff_pair`: conversely, when the receiver has no events of its own, every
  run of the idle-partner pair is a run of the receiver nest (a kept receiver present is the identity re-formation).
  So for a determinate, eventless receiver and output-keeping inner events the receiver nest IS the idle-partner pair
  at the level of runs.
* `recvNest_idle_run_right3` (one way), `recvNest_idle_run_iff_right3` (both ways for an eventless receiver): for an
  idle-partner inner pair under those premises, runs of the receiver nest are runs of `right3`.  Without the
  eventless premise only the forward map is proved here; `right3` also admits the receiver's own events, and
  `ASIDyn.Dynamics11.Interp.ReceiverScope.converse_fails_with_receiver_events` is a counterexample to the converse.
* `recvNest_changed_not_idle`, `recvNest_no_idle_run_at_instant` (**AT ONE INSTANT**): between two outer presents
  whose outputs differ there is no event of the idle-partner pair, no two idle-partner events even with receiver
  re-formation admitted as a separate event, and no zero-span idle-partner run of any length.  So an outer event that
  changes the output is not an idle-partner step at its instant, and the correspondence that describes it is
  `Flat3.nested_sev_iff`, not `regroup_run_iff`.  This is NOT a reachability separation: over a positive span the
  idle-partner pair may join the same two presents by another route
  (`ASIDyn.Dynamics11.Interp.ReceiverScope.outer_idle_positive_span_route`).

Not built: a right-nested reading `1 (2 3)` of a SHARED event.  It would make the pair `(2 3)` the responding part,
which needs a joint re-formation law for a pair.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

section IdleRegime

variable {V₁ V₂ V₃ K₁ K₂ K₃ : Type} (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (D₃ : Dyn ℝ V₃)
  (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (π₃ : V₃ → K₃) (C : K₁ → K₂ → Prop) (C' : K₁ × K₂ → K₃ → Prop)

/-- The idle-partner pair of an idle-partner pair; the inner pair carries its own connector `C`, the outer join
reads the inner joint key. -/
abbrev nestPair : Dyn ℝ ((V₁ × V₂) × V₃) :=
  pairDyn (pairDyn D₁ D₂ π₁ π₂ C) D₃ (pairKey π₁ π₂) π₃ C'

/-- **`idle_dyn_eq`, twice.**  The idle-partner `Conn` over the dynamics of an idle-partner `Conn` has the dynamics
`nestPair`. -/
theorem idleConn_nest_dyn_eq :
    (idleConn (idleConn D₁ D₂ π₁ π₂ C).dyn D₃ (pairKey π₁ π₂) π₃ C').dyn = nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C' := by
  rw [idle_dyn_eq, idle_dyn_eq]

/-- Which of three parts acts while the other two idle. -/
inductive Side3
  | first
  | second
  | third

/-- **The flat idle-partner account of three parts**: for each `Side3`, that part makes an event of its own and the
other two keep their presents. -/
def idle3 : Flat3 V₁ V₂ V₃ K₁ K₂ K₃ Side3 where
  D₁ := D₁
  D₂ := D₂
  D₃ := D₃
  π₁ := π₁
  π₂ := π₂
  π₃ := π₃
  C₁₂ := C
  C₃ := fun k₁ k₂ k₃ => C' (k₁, k₂) k₃
  A₁ := fun s x y => match s with
    | Side3.first => D₁.E x y
    | Side3.second => idle x y
    | Side3.third => idle x y
  A₂ := fun s x y => match s with
    | Side3.first => idle x y
    | Side3.second => D₂.E x y
    | Side3.third => idle x y
  A₃ := fun s x y => match s with
    | Side3.first => idle x y
    | Side3.second => idle x y
    | Side3.third => D₃.E x y

/-- **The events of the idle nest are the events of the idle-partner pair of pairs.** -/
theorem idle3_nested_E_iff (x y : (V₁ × V₂) × V₃) :
    (idle3 D₁ D₂ D₃ π₁ π₂ π₃ C C').nested.dyn.E x y ↔ (nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C').E x y := by
  constructor
  · rintro ⟨s, ⟨a1, a2, hix, hiy⟩, a3, hx, hy⟩
    cases s with
    | first => exact ⟨Or.inl ⟨⟨Or.inl ⟨a1, a2⟩, hix, hiy⟩, a3⟩, hx, hy⟩
    | second => exact ⟨Or.inl ⟨⟨Or.inr ⟨a2, a1⟩, hix, hiy⟩, a3⟩, hx, hy⟩
    | third => exact ⟨Or.inr ⟨a3, Prod.ext a1 a2⟩, hx, hy⟩
  · rintro ⟨hcase, hx, hy⟩
    rcases hcase with ⟨⟨hin, hix, hiy⟩, h3⟩ | ⟨h3, h12⟩
    · rcases hin with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact ⟨Side3.first, ⟨h1, h2, hix, hiy⟩, h3, hx, hy⟩
      · exact ⟨Side3.second, ⟨h1, h2, hix, hiy⟩, h3, hx, hy⟩
    · exact ⟨Side3.third, ⟨congrArg Prod.fst h12, congrArg Prod.snd h12, hx.1, hy.1⟩, h3, hx, hy⟩

/-- **The idle nest IS the idle-partner pair of pairs**: the same segment law, the same formation, the same events. -/
theorem idle3_nested_dyn_eq :
    (idle3 D₁ D₂ D₃ π₁ π₂ π₃ C C').nested.dyn = nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C' :=
  dyn_ext rfl rfl (funext fun x => funext fun y => propext (idle3_nested_E_iff D₁ D₂ D₃ π₁ π₂ π₃ C C' x y))

/-- The merged ternary compatibility: the inner connector and the outer connector together. -/
abbrev mergedC : K₁ → K₂ → K₃ → Prop := fun k₁ k₂ k₃ => C k₁ k₂ ∧ C' (k₁, k₂) k₃

theorem nestPair_Φ_left3 {x : (V₁ × V₂) × V₃} (h : (nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C').Φ x) :
    (left3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')).Φ x :=
  ⟨⟨h.1.1, h.1.2.1, trivial⟩, h.2.1, h.1.2.2, h.2.2⟩

theorem left3_Φ_nestPair {x : (V₁ × V₂) × V₃} (h : (left3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')).Φ x) :
    (nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C').Φ x :=
  ⟨⟨h.1.1, h.1.2.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩

/-- **Moving the inner connector to the outer join keeps the runs.**  `nestPair` and `left3` under the merged
ternary compatibility have the same timed runs between the same presents. -/
theorem nestPair_run_iff_left3 {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C') a c x y ↔
      Run (left3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')) a c x y := by
  constructor
  · intro r
    refine Run.map_dyn (D := nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C')
      (D' := left3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')) ?_ ?_ r
    · intro a b p hp
      exact ⟨⟨hp.1.1, hp.1.2.1, fun _ _ _ => trivial⟩, hp.2.1,
        fun t h1 h2 => ⟨hp.1.2.2 t h1 h2, hp.2.2 t h1 h2⟩⟩
    · rintro x y ⟨hcase, hx, hy⟩
      refine ⟨?_, nestPair_Φ_left3 D₁ D₂ D₃ π₁ π₂ π₃ C C' hx, nestPair_Φ_left3 D₁ D₂ D₃ π₁ π₂ π₃ C C' hy⟩
      rcases hcase with ⟨⟨hin, hix, hiy⟩, h3⟩ | h
      · exact Or.inl ⟨⟨hin, ⟨hix.1, hix.2.1, trivial⟩, ⟨hiy.1, hiy.2.1, trivial⟩⟩, h3⟩
      · exact Or.inr h
  · intro r
    refine Run.map_dyn (D := left3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C'))
      (D' := nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C') ?_ ?_ r
    · intro a b p hp
      exact ⟨⟨hp.1.1, hp.1.2.1, fun t h1 h2 => (hp.2.2 t h1 h2).1⟩, hp.2.1,
        fun t h1 h2 => (hp.2.2 t h1 h2).2⟩
    · rintro x y ⟨hcase, hx, hy⟩
      have hx' := left3_Φ_nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C' hx
      have hy' := left3_Φ_nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C' hy
      refine ⟨?_, hx', hy'⟩
      rcases hcase with ⟨⟨hin, -, -⟩, h3⟩ | h
      · exact Or.inl ⟨⟨hin, hx'.1, hy'.1⟩, h3⟩
      · exact Or.inr h

/-- **Regrouping recovered for the idle-partner pair of pairs**: its runs are the runs of `1 (2 3)` under the
merged ternary compatibility, through `assoc3` (the accepted `regroup_run_iff` at its own premises). -/
theorem nestPair_run_iff_right3 {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (nestPair D₁ D₂ D₃ π₁ π₂ π₃ C C') a c x y ↔
      Run (right3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')) a c (assoc3 x) (assoc3 y) :=
  (nestPair_run_iff_left3 D₁ D₂ D₃ π₁ π₂ π₃ C C' x y).trans
    (regroup_run_iff D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C') x y)

/-- **… for the idle nest.** -/
theorem idle3_nested_run_iff_right3 {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (idle3 D₁ D₂ D₃ π₁ π₂ π₃ C C').nested.dyn a c x y ↔
      Run (right3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')) a c (assoc3 x) (assoc3 y) := by
  rw [idle3_nested_dyn_eq]
  exact nestPair_run_iff_right3 D₁ D₂ D₃ π₁ π₂ π₃ C C' x y

/-- **… for the flat idle account**, between the same presents: the flat three-part idle dynamics has exactly the
runs of `1 (2 3)`. -/
theorem idle3_flat_run_iff_right3 {a c : ℝ} (x y : V₁ × V₂ × V₃) :
    Run (idle3 D₁ D₂ D₃ π₁ π₂ π₃ C C').dyn a c x y ↔
      Run (right3 D₁ D₂ D₃ π₁ π₂ π₃ (mergedC C C')) a c x y := by
  have h1 := (idle3 D₁ D₂ D₃ π₁ π₂ π₃ C C').nested_run_iff (a := a) (c := c) (unassoc3 x) (unassoc3 y)
  have h2 := idle3_nested_run_iff_right3 D₁ D₂ D₃ π₁ π₂ π₃ C C' (a := a) (c := c) (unassoc3 x) (unassoc3 y)
  exact h1.symm.trans h2

variable {D₁ D₂ D₃ π₁ π₂ π₃ C C'}

/-- **The accepted exact replacement, with the idle-partner pair as first component.**  Inside every
boundary-reading context on (inner joint key, third key), the public relation *(inner joint key, third present)* of
`nestPair` is the run relation of the joint with the pair replaced by its trace machine. -/
theorem nestPair_pRunC_iff (hs₁ : SegFit D₁ π₁) (hs₂ : SegFit D₂ π₂) (he₁ : EvFit D₁ π₁) (he₂ : EvFit D₂ π₂)
    (Bc : BCtx (K₁ × K₂) K₃) (a c : ℝ) (X Y : (K₁ × K₂) × V₃) :
    (∃ x y : V₁ × V₂, pairKey π₁ π₂ x = X.1 ∧ pairKey π₁ π₂ y = Y.1 ∧
        Run (ctxC (pairDyn D₁ D₂ π₁ π₂ C) D₃ (pairKey π₁ π₂) π₃ C' Bc) a c (x, X.2) (y, Y.2)) ↔
      Run (ctxA (pairDyn D₁ D₂ π₁ π₂ C) D₃ (pairKey π₁ π₂) π₃ C' (segFit_pair hs₁ hs₂) Bc) a c X Y :=
  pRunC_iff (segFit_pair hs₁ hs₂) (evFit_pair he₁ he₂) Bc a c X Y

end IdleRegime

/-! ## The scope boundary for the one-way receiver nest -/

section Boundary

variable {V₁ V₂ V₃ K₁ K₂ K₃ O B R K : Type} (S : Conn V₁ V₂ K₁ K₂ O) (κ : V₁ × V₂ → K) (out : K → R)
  (Rc : Recv V₃ K₃ B R)

/-- **An output-keeping outer event is an idle-partner event** "the pair acts, the receiver is kept", under
determinate receiver formation (Dynamics01's `OneWay.sev_pair_event`). -/
theorem recvNest_sev_pair_event (hdet : Rc.F.Det Rc.D.Φ) {o : O} {x y : (V₁ × V₂) × V₃}
    (h : (recvNest S κ out Rc).conn.SEv o x y) (hsame : out (κ y.1) = out (κ x.1)) :
    (pairDyn S.dyn Rc.D κ Rc.π (fun k k₃ => Rc.rin k₃ = out k)).E x y :=
  (recvNest S κ out Rc).sev_pair_event hdet h hsame

/-- A run of the receiver nest all of whose events keep the output is a run of the idle-partner pair. -/
theorem recvNest_run_pair (hdet : Rc.F.Det Rc.D.Φ)
    (hsame : ∀ o x y, S.SEv o x y → out (κ y) = out (κ x)) {a c : ℝ} {x y : (V₁ × V₂) × V₃}
    (r : Run (recvNest S κ out Rc).conn.dyn a c x y) :
    Run (pairDyn S.dyn Rc.D κ Rc.π (fun k k₃ => Rc.rin k₃ = out k)) a c x y := by
  refine Run.map_dyn (D := (recvNest S κ out Rc).conn.dyn)
    (D' := pairDyn S.dyn Rc.D κ Rc.π (fun k k₃ => Rc.rin k₃ = out k)) (fun h => h) ?_ r
  rintro x y ⟨o, h⟩
  exact recvNest_sev_pair_event S κ out Rc hdet h (hsame o x.1 y.1 h.1)

/-- **Conversely, for a receiver with no events of its own**, every run of the idle-partner pair is a run of the
receiver nest: an inner event with the receiver present kept is the outer event of the same inner operation, the
receiver taking part by the identity re-formation. -/
theorem recvNest_run_of_pair (hno : ∀ x y, ¬ Rc.D.E x y) {a c : ℝ} {x y : (V₁ × V₂) × V₃}
    (r : Run (pairDyn S.dyn Rc.D κ Rc.π (fun k k₃ => Rc.rin k₃ = out k)) a c x y) :
    Run (recvNest S κ out Rc).conn.dyn a c x y := by
  refine Run.map_dyn (D := pairDyn S.dyn Rc.D κ Rc.π (fun k k₃ => Rc.rin k₃ = out k))
    (D' := (recvNest S κ out Rc).conn.dyn) (fun h => h) ?_ r
  rintro x y ⟨hcase, hx, hy⟩
  rcases hcase with ⟨⟨o, ho⟩, h2⟩ | ⟨h3, -⟩
  · exact ⟨o, ho, Reform.re_of_idle hx.2.1 h2, hx, hy⟩
  · exact (hno _ _ h3).elim

/-- **For a determinate, eventless receiver and output-keeping inner events, the receiver nest and the
idle-partner pair have the same runs.** -/
theorem recvNest_run_iff_pair (hdet : Rc.F.Det Rc.D.Φ) (hno : ∀ x y, ¬ Rc.D.E x y)
    (hsame : ∀ o x y, S.SEv o x y → out (κ y) = out (κ x)) {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (recvNest S κ out Rc).conn.dyn a c x y ↔
      Run (pairDyn S.dyn Rc.D κ Rc.π (fun k k₃ => Rc.rin k₃ = out k)) a c x y :=
  ⟨recvNest_run_pair S κ out Rc hdet hsame, recvNest_run_of_pair S κ out Rc hno⟩

/-- **Between outer presents with different outputs there is no idle-partner step at one instant.**  No event of
the idle-partner pair relates them, and no two idle-partner events join them, even with receiver re-formation
admitted as a separate event.  (No event hypothesis is needed; in particular this applies to the two presents of an
output-changing outer event.) -/
theorem recvNest_changed_not_idle {x y : (V₁ × V₂) × V₃} (hne : out (κ y.1) ≠ out (κ x.1)) :
    ¬ (recvNest S κ out Rc).conn.pair.E x y ∧
      ¬ ∃ m, (recvNest S κ out Rc).interleaved.E x m ∧ (recvNest S κ out Rc).interleaved.E m y := by
  constructor
  · rintro ⟨hc, hx, hy⟩
    have hE : (recvNest S κ out Rc).interleaved.E x y :=
      ⟨hc.imp (fun h => h) (fun h => ⟨Or.inl h.1, h.2⟩), hx, hy⟩
    exact hne ((recvNest S κ out Rc).interleaved_event_keeps_sup hE)
  · exact (recvNest S κ out Rc).no_interleaving hne

/-- **Every zero-span run of the idle-partner pair keeps the output**: no finite chain of idle-partner events at
one instant changes the value the receiver reads.  (Adopted from the separated review, finding F2.) -/
theorem recvNest_no_idle_run_at_instant {a c : ℝ} {x y : (V₁ × V₂) × V₃}
    (r : Run (recvNest S κ out Rc).conn.pair a c x y) (hac : a = c) : out (κ y.1) = out (κ x.1) := by
  have r' : Run (recvNest S κ out Rc).interleaved a c x y :=
    Run.map_dyn (D := (recvNest S κ out Rc).conn.pair) (D' := (recvNest S κ out Rc).interleaved) (fun h => h)
      (fun {x y} h => ⟨h.1.imp (fun h => h) (fun h => ⟨Or.inl h.1, h.2⟩), h.2.1, h.2.2⟩) r
  exact (recvNest S κ out Rc).shared_value_fixed_at_an_instant r' hac

end Boundary

section IdleInner

variable {V₁ V₂ V₃ K₁ K₂ K₃ B R : Type} (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂)
  (C : K₁ → K₂ → Prop) (out : K₁ × K₂ → R) (Rc : Recv V₃ K₃ B R)

/-- **The receiver nest over an idle-partner inner pair maps into `1 (2 3)`** — one way, under determinate receiver
formation and when every inner event keeps the output. -/
theorem recvNest_idle_run_right3 (hdet : Rc.F.Det Rc.D.Φ)
    (hsame : ∀ s x y, (idleConn D₁ D₂ π₁ π₂ C).SEv s x y →
      out (pairKey π₁ π₂ y) = out (pairKey π₁ π₂ x)) {a c : ℝ} {x y : (V₁ × V₂) × V₃}
    (r : Run (recvNest (idleConn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) out Rc).conn.dyn a c x y) :
    Run (right3 D₁ D₂ Rc.D π₁ π₂ Rc.π (mergedC C (fun k k₃ => Rc.rin k₃ = out k))) a c (assoc3 x)
      (assoc3 y) := by
  have r1 := recvNest_run_pair (idleConn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) out Rc hdet hsame r
  rw [idle_dyn_eq] at r1
  exact (nestPair_run_iff_right3 D₁ D₂ Rc.D π₁ π₂ Rc.π C (fun k k₃ => Rc.rin k₃ = out k) x y).1 r1

/-- **… and both ways when the receiver has no events of its own.** -/
theorem recvNest_idle_run_iff_right3 (hdet : Rc.F.Det Rc.D.Φ) (hno : ∀ x y, ¬ Rc.D.E x y)
    (hsame : ∀ s x y, (idleConn D₁ D₂ π₁ π₂ C).SEv s x y →
      out (pairKey π₁ π₂ y) = out (pairKey π₁ π₂ x)) {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (recvNest (idleConn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) out Rc).conn.dyn a c x y ↔
      Run (right3 D₁ D₂ Rc.D π₁ π₂ Rc.π (mergedC C (fun k k₃ => Rc.rin k₃ = out k))) a c (assoc3 x)
        (assoc3 y) := by
  have h1 := recvNest_run_iff_pair (idleConn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) out Rc hdet hno hsame
    (a := a) (c := c) x y
  rw [idle_dyn_eq] at h1
  exact h1.trans (nestPair_run_iff_right3 D₁ D₂ Rc.D π₁ π₂ Rc.π C (fun k k₃ => Rc.rin k₃ = out k) x y)

end IdleInner

end

end ASIMath.Dynamics
