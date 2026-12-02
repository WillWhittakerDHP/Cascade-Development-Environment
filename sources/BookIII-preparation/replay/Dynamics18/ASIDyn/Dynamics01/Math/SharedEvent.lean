import ASIMath.TimedInput.Joint
import ASIDyn.Dynamics01.Math.Labelled

/-!
# ASIDyn.Dynamics01.Math.SharedEvent — one typed operation in which both connected parts take part

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics01 construction.  Real time.  Generic over two dynamics, their retained keys, a connector read on the keys and
an operation type.  No physics.

## The gap this file addresses

`TimedInput.Joint.pairDyn` has two event branches: one part makes an event of its own and the OTHER PRESENT IS KEPT.
For a one-way equational connector (the partner's reference equals a value the acting part supplies), an event that
changes the supplied value leaves the kept present disconnected (`OneWay.idle_violates`), so the joint present after
the event is not formed and `pairDyn` has no such event.  The partner has to change at the same instant.
`shared_value_fixed_at_an_instant` below proves that no chain of idle-partner events AT ONE INSTANT can make that
change, even when the partner's change is admitted as an event of its own.  (Over a positive span the idle-partner
dynamics may still reach the same presents by another route; see `ASIDyn.Dynamics01.Interp.ThermalScope`.)

## The construction

* `Conn` — two dynamics `D₁`, `D₂`, keys `π₁`, `π₂`, a connector `C` on the keys (exactly the data of `pairDyn`)
  and, for each operation `o`, a **participation relation** of each part: `A₁ o`, `A₂ o`.  How a part takes part is
  the content of its relation: an event of its own, the identity (`idle`), or a re-formation (`Reform.Re`).
* `Conn.SEv o x y` (**the shared event of `o`**): both participation relations hold and both joint presents are formed
  (members formed, connector holds) — before AND after.  `Conn.dyn`: `pairDyn`'s segment law and formation with
  these events.  The segment law is literally `pairL` (`Conn.dyn_L`): member laws and connector at every instant.
* `Reform` — the account of a *passively responding* part: its `bearer` (organization and installed data) and the
  `ref`erence it is formed at.  `Reform.Re`: the same bearer, formed before and after by the part's own formation
  law; the reference and the completion may differ.  `Reform.Solv β r`: the part's law has a completion of bearer
  `β` at reference `r`.
* `OneWay` — an initiating part with typed operations `Op o` (events of `D₁`), a passive part with a `Reform`
  account, and the one-way connector "passive reference = value supplied by the initiator" (`sup`), read on the keys.

## Results

Formation and decomposition.
* `OneWay.sev_iff` exposes the obligations of a shared event: the initiator's local operation, the passive
  re-formation with its bearer kept, and the connector at both presents.
* `OneWay.sev_intro` (**introduction from constituent laws**): the initiator's operation and solvability of the
  PASSIVE law at the same bearer and the newly supplied value give the shared event.  `OneWay.sev_exists_iff`: that
  solvability is also necessary.  `OneWay.blocked`: without it there is no shared event of that operation.
* `OneWay.sev_passive_moves`, `OneWay.sev_passive_unique`.

Projection.
* `Conn.run_proj₁`, `Conn.run_proj₂`: a joint run projects to a member run when every participation step is a
  member event or the identity — the premise of `Connected.run_member`, in the pair representation.
* `OneWay.run_init`, `OneWay.run_passive`: the initiator projects to `D₁`; the passive part projects to `reDyn`
  (its own dynamics with re-formation admitted as an event), NOT to `D₂`, whose event relation need not admit the
  change.  `OneWay.run_passive_D₂` states the premise under which it does.

Recovery of `pairDyn`.
* `idleConn`, `idle_left_iff`, `idle_right_iff`, `idle_E_iff`, `idle_dyn_eq`: with the two operations "left acts,
  right idles" and "right acts, left idles", the shared-event dynamics IS `pairDyn` (equal as dynamics).
  `idle_opFitAt` gives replay branch by branch and `evFit_pair_recovered` re-derives the inherited `evFit_pair`
  from it; `idle_realizes` erases a labelled idle-partner realization into the inherited `Realizes` of `pairDyn`.
* `OneWay.sev_iff_pair_left`: when the operation leaves the supplied value unchanged and passive formation is
  determinate (`Reform.Det`, the identity-response premise), the shared event is the old left branch.

Replay at a chosen start.
* `PFit`: replay of one part's participation at its own key.  `Conn.opFitAt`: both parts' `PFit` give replay of the
  shared event at the joint key; the connector survives because it reads the keys.  `pfit_idle`, `pfit_of_evFit`,
  `Reform.pfit` (from existence and readout fitting of the passive law), `Reform.hex_of_domKey`.
* `OneWay.Supplies`, `OneWay.opFitAt_of_supplied`: the passive premises are needed only for re-formations between
  values the operation can actually supply; `OneWay.opFitAt` (premises for every re-formation) is the special case.
  The unrestricted existence premise is sufficient, NOT necessary (`ASIDyn.Dynamics01.Math.SuppliedGuard`).  What is
  necessary is joint-level solvability at the transported input: `OneWay.solv_of_opFitAt`.
* `OneWay.ses_assemble`: a joint segment–event–segment realization from component segments, the local operation,
  the bearer equation and pointwise connector agreement (the shared-event analogue of `pair_assemble`).
* `OneWay.ses_replay`: one supplied segment–event–segment history, replayed from a chosen formed joint start.
* `Conn.opFitAt_iff_stepsLift`, `Conn.op_backAtTargets`: the Cascade step-lift forms at a fixed operation.

Separation.
* `OneWay.idle_violates`, `OneWay.interleaved_event_keeps_sup`, `OneWay.shared_value_fixed_at_an_instant`,
  `OneWay.no_interleaving`.

Where the content sits.  The event law is the DEFINITION `Conn.SEv`; `sev_iff`, `sev_intro`, `sev_exists_iff`,
`blocked` and `Conn.dyn_L` unfold it (with `ev_valid` and `rin_ref`).  The theorems with proof content are
`Conn.opFitAt` / `OneWay.opFitAt_of_supplied` (the connector survives because it reads the keys), the replay of
`Labelled`, `idle_dyn_eq` and `shared_value_fixed_at_an_instant`.

Scope.  One initiating part, one passive part, a fixed one-way connector read on the retained keys.  No alignment of
several operations is discovered, no simultaneous two-way feedback, no rewiring.  All fitting premises are
hypotheses.  Uniqueness is claimed only in `sev_passive_unique` (the passive completion, under `Reform.Det`).
`OneWay.conn.dyn` has ONLY the shared events of the operations (`OneWay.event_has_op`): the passive part's own events
and initiator events outside `Op` are not included, and it is not an extension of `pairDyn`.  "Bearer kept" has
exactly the content of the supplied `bearer` map: whatever the passive present holds besides bearer and reference is
re-established at the event (`OneWay.sev_any_completion`), so a part with stored state must carry it in the
bearer.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## Participation of one part -/

section Part
variable {V K O : Type}

/-- **Replay of one part's participation in `o` at its key.**  A participation step witnessed at `x` (both ends
formed) is answered, from every formed `x'` with the same retained value, by a participation step of the same
operation to a formed present with the same retained end. -/
def PFit (Φ : V → Prop) (A : O → V → V → Prop) (π : V → K) (o : O) : Prop :=
  ∀ x y x' : V, A o x y → Φ x → Φ y → Φ x' → π x' = π x → ∃ y', A o x' y' ∧ Φ y' ∧ π y' = π y

/-- The idle participation: the present is kept. -/
def idle : V → V → Prop := fun x y => y = x

/-- An idling part replays at every key. -/
theorem pfit_idle (Φ : V → Prop) (π : V → K) (o : O) : PFit Φ (fun _ : O => idle) π o := by
  intro x y x' hA _ _ hx' hπ
  have hy : y = x := hA
  exact ⟨x', rfl, hx', by rw [hπ, hy]⟩

/-- A part whose participation is any event of its own dynamics replays when that dynamics fits events. -/
theorem pfit_of_evFit {D : Dyn ℝ V} {π : V → K} (he : EvFit D π) (o : O) :
    PFit D.Φ (fun _ : O => D.E) π o := by
  intro x y x' hA _ _ hx' hπ
  obtain ⟨y', hE, hy'⟩ := he hA hx' hπ
  exact ⟨y', hE, (D.ev_valid hE).2, hy'⟩

end Part

/-! ## The passive account: bearer, reference, re-formation -/

/-- The account of a part that responds to a supplied reference: what it bears (organization and installed data)
and the reference its present is formed at.  Whatever else the present holds is its completion, re-established by
the part's own formation law. -/
structure Reform (V B R : Type) where
  bearer : V → B
  ref : V → R

namespace Reform

variable {V B R : Type} (F : Reform V B R) (Φ : V → Prop)

/-- **Re-formation.**  The same bearer, formed before and after by the part's own law.  The reference and the
completion may change. -/
def Re (x y : V) : Prop := Φ x ∧ Φ y ∧ F.bearer y = F.bearer x

/-- The part's law has a completion of the bearer `β` at the reference `r`. -/
def Solv (β : B) (r : R) : Prop := ∃ y, Φ y ∧ F.bearer y = β ∧ F.ref y = r

/-- **Determinate formation** (the identity-response premise): a formed present is fixed by its bearer and its
reference. -/
def Det : Prop := ∀ x y : V, Φ x → Φ y → F.bearer y = F.bearer x → F.ref y = F.ref x → y = x

variable {F Φ}

theorem re_refl {x : V} (hx : Φ x) : F.Re Φ x x := ⟨hx, hx, rfl⟩

theorem re_symm {x y : V} (h : F.Re Φ x y) : F.Re Φ y x := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem re_trans {x y z : V} (h₁ : F.Re Φ x y) (h₂ : F.Re Φ y z) : F.Re Φ x z :=
  ⟨h₁.1, h₂.2.1, h₂.2.2.trans h₁.2.2⟩

/-- Keeping the whole present is the identity re-formation. -/
theorem re_of_idle {x y : V} (hx : Φ x) (h : idle x y) : F.Re Φ x y := by
  have hy : y = x := h
  rw [hy]
  exact re_refl hx

/-- A re-formation witnesses solvability of the kept bearer at the new reference. -/
theorem re_solv {x y : V} (h : F.Re Φ x y) : F.Solv Φ (F.bearer x) (F.ref y) := ⟨y, h.2.1, h.2.2, rfl⟩

/-- Under determinate formation a re-formation at the same reference is the identity. -/
theorem re_idle_of_det (hdet : F.Det Φ) {x y : V} (h : F.Re Φ x y) (href : F.ref y = F.ref x) : y = x :=
  hdet x y h.1 h.2.1 h.2.2 href

/-- **Replay of a passive re-formation from its formation law.**  `hex`: the law at the new start's own bearer has a
completion at the witnessed new reference (existence).  `hread`: the retained value of a re-formed present is fixed
by the retained value before and the new reference (readout fitting). -/
theorem pfit {K O : Type} {π : V → K}
    (hex : ∀ x y x' : V, F.Re Φ x y → Φ x' → π x' = π x → F.Solv Φ (F.bearer x') (F.ref y))
    (hread : ∀ x y x' y' : V, F.Re Φ x y → F.Re Φ x' y' → π x' = π x → F.ref y' = F.ref y → π y' = π y)
    (o : O) : PFit Φ (fun _ : O => F.Re Φ) π o := by
  intro x y x' hA _ _ hx' hπ
  obtain ⟨y', hy', hb, hr⟩ := hex x y x' hA hx' hπ
  have hRe : F.Re Φ x' y' := ⟨hx', hy', hb⟩
  exact ⟨y', hRe, hy', hread x y x' y' hA hRe hπ hr⟩

/-- **Existence from a retained domain.**  If the key decides which references the bearer can be formed at
(`dom`), the existence premise of `pfit` holds: the range test is retained, not hidden. -/
theorem hex_of_domKey {K : Type} {π : V → K} {dom : K → R → Prop}
    (hdom : ∀ x : V, Φ x → ∀ r, F.Solv Φ (F.bearer x) r ↔ dom (π x) r) :
    ∀ x y x' : V, F.Re Φ x y → Φ x' → π x' = π x → F.Solv Φ (F.bearer x') (F.ref y) := by
  intro x y x' h hx' hπ
  have h1 : dom (π x) (F.ref y) := (hdom x h.1 (F.ref y)).1 (re_solv h)
  rw [← hπ] at h1
  exact (hdom x' hx' (F.ref y)).2 h1

end Reform

/-! ## A connected pair with typed joint operations -/

/-- Two parts on one clock with retained keys, a connector read on the keys, and for every operation the
participation relation of each part. -/
structure Conn (V₁ V₂ K₁ K₂ O : Type) where
  D₁ : Dyn ℝ V₁
  D₂ : Dyn ℝ V₂
  π₁ : V₁ → K₁
  π₂ : V₂ → K₂
  C : K₁ → K₂ → Prop
  A₁ : O → V₁ → V₁ → Prop
  A₂ : O → V₂ → V₂ → Prop

namespace Conn

variable {V₁ V₂ K₁ K₂ O : Type} (S : Conn V₁ V₂ K₁ K₂ O)

/-- The inherited idle-partner joint dynamics on the same members, keys and connector. -/
def pair : Dyn ℝ (V₁ × V₂) := pairDyn S.D₁ S.D₂ S.π₁ S.π₂ S.C

/-- The joint key. -/
abbrev key : V₁ × V₂ → K₁ × K₂ := pairKey S.π₁ S.π₂

/-- **Joint formation**: both members formed and the connector holds on their keys. -/
def Φ (x : V₁ × V₂) : Prop := S.D₁.Φ x.1 ∧ S.D₂.Φ x.2 ∧ S.C (S.π₁ x.1) (S.π₂ x.2)

/-- **The shared event of the operation `o`.**  Each part takes part by its own relation, and the joint present is
formed before and after. -/
def SEv (o : O) (x y : V₁ × V₂) : Prop := S.A₁ o x.1 y.1 ∧ S.A₂ o x.2 y.2 ∧ S.Φ x ∧ S.Φ y

/-- **The joint dynamics with shared events**: the segment law and formation of `pairDyn`, events the shared events
of some operation. -/
def dyn : Dyn ℝ (V₁ × V₂) :=
  withEv S.pair (fun x y => ∃ o, S.SEv o x y) (fun _ _ h => by
    obtain ⟨o, h⟩ := h
    exact ⟨h.2.2.1, h.2.2.2⟩)

/-- The segment law is the inherited joint interval law: member laws and connector at every instant. -/
theorem dyn_L : S.dyn.L = pairL S.D₁.L S.D₂.L (fun x => S.C (S.π₁ x.1) (S.π₂ x.2)) := rfl

theorem dyn_Φ (x : V₁ × V₂) : S.dyn.Φ x ↔ S.Φ x := Iff.rfl

theorem pair_Φ (x : V₁ × V₂) : S.pair.Φ x ↔ S.Φ x := Iff.rfl

/-- Every shared event is an event of the joint dynamics (the erasure premise of `Labelled`). -/
theorem labels : ∀ (o : O) (x y : V₁ × V₂), S.SEv o x y → S.dyn.E x y := fun o _ _ h => ⟨o, h⟩

theorem sev_formed : ∀ (o : O) (x y : V₁ × V₂), S.SEv o x y → S.dyn.Φ x ∧ S.dyn.Φ y :=
  fun _ _ _ h => ⟨h.2.2.1, h.2.2.2⟩

variable {S}

theorem SEv.left {o : O} {x y : V₁ × V₂} (h : S.SEv o x y) : S.A₁ o x.1 y.1 := h.1

theorem SEv.right {o : O} {x y : V₁ × V₂} (h : S.SEv o x y) : S.A₂ o x.2 y.2 := h.2.1

theorem SEv.pre {o : O} {x y : V₁ × V₂} (h : S.SEv o x y) : S.Φ x := h.2.2.1

theorem SEv.post {o : O} {x y : V₁ × V₂} (h : S.SEv o x y) : S.Φ y := h.2.2.2

/-! ### Segment fitting and replay at the joint key -/

/-- Joint segment fitting is the inherited `segFit_pair`: the segment law and formation are those of `pairDyn`. -/
theorem segFit (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂) : SegFit S.dyn S.key :=
  segFit_withEv (D := S.pair) (segFit_pair hs₁ hs₂)

/-- **Replay of a shared event at the joint key, from the parts.**  If each part's participation in `o` replays at
its own key, the shared event of `o` replays at the joint key.  The connector holds after the replayed event because
it reads the keys, and the keys after are the witnessed ones. -/
theorem opFitAt {o : O} (h₁ : PFit S.D₁.Φ S.A₁ S.π₁ o) (h₂ : PFit S.D₂.Φ S.A₂ S.π₂ o) :
    OpFitAt S.dyn S.SEv S.key o := by
  intro x y x' hE hx' hπ
  obtain ⟨hA₁, hA₂, hx, hy⟩ := hE
  have hπ1 : S.π₁ x'.1 = S.π₁ x.1 := congrArg Prod.fst hπ
  have hπ2 : S.π₂ x'.2 = S.π₂ x.2 := congrArg Prod.snd hπ
  obtain ⟨y₁, a₁, f₁, e₁⟩ := h₁ x.1 y.1 x'.1 hA₁ hx.1 hy.1 hx'.1 hπ1
  obtain ⟨y₂, a₂, f₂, e₂⟩ := h₂ x.2 y.2 x'.2 hA₂ hx.2.1 hy.2.1 hx'.2.1 hπ2
  have hC : S.C (S.π₁ y₁) (S.π₂ y₂) := by
    rw [e₁, e₂]
    exact hy.2.2
  exact ⟨(y₁, y₂), ⟨a₁, a₂, hx', f₁, f₂, hC⟩, Prod.ext e₁ e₂⟩

/-! ### Projection to the members -/

/-- **Projection to the first member.**  A run of the joint dynamics is a run of `D₁'` on the first component
whenever `D₁'` admits `D₁`'s segments and formation and every participation step of the first part is a `D₁'` event
or the identity (the premise of `Connected.run_member`, in the pair representation). -/
theorem run_proj₁ {D₁' : Dyn ℝ V₁}
    (hL : ∀ {a b : ℝ} {p : ℝ → V₁}, S.D₁.L.Adm a b p → D₁'.L.Adm a b p) (hΦ : ∀ x, S.D₁.Φ x → D₁'.Φ x)
    (hA : ∀ o x y, S.A₁ o x y → S.D₁.Φ x → S.D₁.Φ y → D₁'.E x y ∨ y = x)
    {a c : ℝ} {x y : V₁ × V₂} (r : Run S.dyn a c x y) : Run D₁' a c x.1 y.1 := by
  induction r with
  | @seg a b p hab hp => exact Run.seg (p := fun t => (p t).1) hab (hL hp.1)
  | @ev a x y hE =>
      obtain ⟨o, hA₁, -, hx, hy⟩ := hE
      rcases hA o x.1 y.1 hA₁ hx.1 hy.1 with h' | h'
      · exact Run.ev h'
      · rw [h']
        exact Run.unit_of_valid (hΦ x.1 hx.1) a
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Projection to the second member**, under the same premise for the second part. -/
theorem run_proj₂ {D₂' : Dyn ℝ V₂}
    (hL : ∀ {a b : ℝ} {p : ℝ → V₂}, S.D₂.L.Adm a b p → D₂'.L.Adm a b p) (hΦ : ∀ x, S.D₂.Φ x → D₂'.Φ x)
    (hA : ∀ o x y, S.A₂ o x y → S.D₂.Φ x → S.D₂.Φ y → D₂'.E x y ∨ y = x)
    {a c : ℝ} {x y : V₁ × V₂} (r : Run S.dyn a c x y) : Run D₂' a c x.2 y.2 := by
  induction r with
  | @seg a b p hab hp => exact Run.seg (p := fun t => (p t).2) hab (hL hp.2.1)
  | @ev a x y hE =>
      obtain ⟨o, -, hA₂, hx, hy⟩ := hE
      rcases hA o x.2 y.2 hA₂ hx.2.1 hy.2.1 with h' | h'
      · exact Run.ev h'
      · rw [h']
        exact Run.unit_of_valid (hΦ x.2 hx.2.1) a
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-! ### Cascade's step lifting at a fixed operation -/

/-- **Replay of the shared event of `o` is Cascade's `StepsLift`** for the joint key on formed joint presents and
the `o`-event relation (a fixed operation, the participation relations of `S`). -/
theorem opFitAt_iff_stepsLift (S : Conn V₁ V₂ K₁ K₂ O) (o : O) :
    OpFitAt S.dyn S.SEv S.key o ↔
      Cascade.Coarsening.StepsLift (fun x : {x : V₁ × V₂ // S.dyn.Φ x} => S.key x.1)
        (fun x y : {x : V₁ × V₂ // S.dyn.Φ x} => S.SEv o x.1 y.1) :=
  ASIMath.Dynamics.opFitAt_iff_stepsLift S.dyn S.SEv S.key o (S.sev_formed o)

/-- **The one-operation joint dynamics at Cascade's formed-relative interface** (`StepsLiftAtTargets` for the
timed joint key), through the inherited fitting bridge. -/
theorem op_backAtTargets {o : O} (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he : OpFitAt S.dyn S.SEv S.key o) :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary S.key)
      (RunRel (withEv S.dyn (S.SEv o) (S.sev_formed o))) :=
  ASIMath.Dynamics.op_backAtTargets (S.sev_formed o) (segFit hs₁ hs₂) he

end Conn

/-! ## Recovery of `pairDyn`: the two idle-partner operations -/

section Idle
variable {V₁ V₂ K₁ K₂ : Type}

/-- Which part acts while the other idles. -/
inductive Side
  | left
  | right

/-- The idle-partner participation: `left` — the first part makes an event of its own and the second keeps its
present; `right` — the reverse. -/
def idleConn (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop) :
    Conn V₁ V₂ K₁ K₂ Side where
  D₁ := D₁
  D₂ := D₂
  π₁ := π₁
  π₂ := π₂
  C := C
  A₁ := fun s x y => match s with
    | Side.left => D₁.E x y
    | Side.right => idle x y
  A₂ := fun s x y => match s with
    | Side.left => idle x y
    | Side.right => D₂.E x y

variable (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop)

/-- **The left idle specialization is the first event branch of `pairDyn`**, on the same endpoints. -/
theorem idle_left_iff (x y : V₁ × V₂) :
    (idleConn D₁ D₂ π₁ π₂ C).SEv Side.left x y ↔
      (D₁.E x.1 y.1 ∧ y.2 = x.2) ∧ (pairDyn D₁ D₂ π₁ π₂ C).Φ x ∧ (pairDyn D₁ D₂ π₁ π₂ C).Φ y :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

/-- **The right idle specialization is the second event branch of `pairDyn`**, on the same endpoints. -/
theorem idle_right_iff (x y : V₁ × V₂) :
    (idleConn D₁ D₂ π₁ π₂ C).SEv Side.right x y ↔
      (D₂.E x.2 y.2 ∧ y.1 = x.1) ∧ (pairDyn D₁ D₂ π₁ π₂ C).Φ x ∧ (pairDyn D₁ D₂ π₁ π₂ C).Φ y :=
  ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2.1, h.2.2⟩⟩

/-- **After forgetting the labels the events are exactly `pairDyn`'s.** -/
theorem idle_E_iff (x y : V₁ × V₂) :
    (idleConn D₁ D₂ π₁ π₂ C).dyn.E x y ↔ (pairDyn D₁ D₂ π₁ π₂ C).E x y := by
  constructor
  · rintro ⟨s, h⟩
    cases s with
    | left =>
      obtain ⟨hb, hx, hy⟩ := (idle_left_iff D₁ D₂ π₁ π₂ C x y).1 h
      exact ⟨Or.inl hb, hx, hy⟩
    | right =>
      obtain ⟨hb, hx, hy⟩ := (idle_right_iff D₁ D₂ π₁ π₂ C x y).1 h
      exact ⟨Or.inr hb, hx, hy⟩
  · rintro ⟨hb, hx, hy⟩
    rcases hb with hb | hb
    · exact ⟨Side.left, (idle_left_iff D₁ D₂ π₁ π₂ C x y).2 ⟨hb, hx, hy⟩⟩
    · exact ⟨Side.right, (idle_right_iff D₁ D₂ π₁ π₂ C x y).2 ⟨hb, hx, hy⟩⟩

/-- **Recovery.**  With the two idle-partner operations the shared-event dynamics IS `pairDyn`: the same segment
law, the same formation, the same events. -/
theorem idle_dyn_eq : (idleConn D₁ D₂ π₁ π₂ C).dyn = pairDyn D₁ D₂ π₁ π₂ C :=
  dyn_ext rfl rfl (funext fun x => funext fun y => propext (idle_E_iff D₁ D₂ π₁ π₂ C x y))

variable {D₁ D₂ π₁ π₂ C}

/-- **`evFit_pair`, branch by branch.**  Under the members' event fitting each idle-partner operation replays at the
joint key: `Conn.opFitAt` with one part fitting its own events and the other idling. -/
theorem idle_opFitAt (he₁ : EvFit D₁ π₁) (he₂ : EvFit D₂ π₂) (s : Side) :
    OpFitAt (idleConn D₁ D₂ π₁ π₂ C).dyn (idleConn D₁ D₂ π₁ π₂ C).SEv (idleConn D₁ D₂ π₁ π₂ C).key s := by
  cases s with
  | left =>
    exact Conn.opFitAt (S := idleConn D₁ D₂ π₁ π₂ C) (o := Side.left)
      (fun x y x' hA hx hy hx' hπ => pfit_of_evFit he₁ Side.left x y x' hA hx hy hx' hπ)
      (fun x y x' hA hx hy hx' hπ => pfit_idle D₂.Φ π₂ Side.left x y x' hA hx hy hx' hπ)
  | right =>
    exact Conn.opFitAt (S := idleConn D₁ D₂ π₁ π₂ C) (o := Side.right)
      (fun x y x' hA hx hy hx' hπ => pfit_idle D₁.Φ π₁ Side.right x y x' hA hx hy hx' hπ)
      (fun x y x' hA hx hy hx' hπ => pfit_of_evFit he₂ Side.right x y x' hA hx hy hx' hπ)

/-- **The inherited `evFit_pair`, re-derived** from the branch-by-branch replay and the recovery `idle_dyn_eq`. -/
theorem evFit_pair_recovered (he₁ : EvFit D₁ π₁) (he₂ : EvFit D₂ π₂) :
    EvFit (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) := by
  have h : EvFit (idleConn D₁ D₂ π₁ π₂ C).dyn (idleConn D₁ D₂ π₁ π₂ C).key :=
    evFit_of_opFit (fun _ _ hE => hE) (idleConn D₁ D₂ π₁ π₂ C).labels (idle_opFitAt he₁ he₂)
  rw [idle_dyn_eq] at h
  exact fun {x y x'} hE hx' hπ => h hE hx' hπ

/-- **Erasure into the inherited `pairDyn`.**  A labelled realization of idle-partner operations is an inherited
realization by `pairDyn` of the forgotten pieces, through the same presents. -/
theorem idle_realizes {ms : List (OpPiece ℝ (K₁ × K₂) Side)} {x y : V₁ × V₂}
    (h : OpRealizes (idleConn D₁ D₂ π₁ π₂ C).dyn (idleConn D₁ D₂ π₁ π₂ C).SEv
      (idleConn D₁ D₂ π₁ π₂ C).key ms x y) :
    Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (ms.map OpPiece.forget) x y := by
  have h' := opRealizes_realizes (idleConn D₁ D₂ π₁ π₂ C).labels ms x y h
  rw [idle_dyn_eq] at h'
  exact h'

end Idle

/-! ## An initiating part, a passive part, a one-way connector -/

/-- **An initiating part and a passively responding part.**  `Op o` is the initiator's typed local operation (its
guard and update), an event of `D₁`.  `F` is the passive part's account.  The connector is one-way: the value the
initiator supplies, read from its key by `out`, is the reference of the passive part, retained in its key (`rin`,
`rin_ref`). -/
structure OneWay (V₁ V₂ K₁ K₂ O B R : Type) where
  D₁ : Dyn ℝ V₁
  D₂ : Dyn ℝ V₂
  π₁ : V₁ → K₁
  π₂ : V₂ → K₂
  Op : O → V₁ → V₁ → Prop
  op_ev : ∀ o x y, Op o x y → D₁.E x y
  F : Reform V₂ B R
  out : K₁ → R
  rin : K₂ → R
  rin_ref : ∀ x, rin (π₂ x) = F.ref x

namespace OneWay

variable {V₁ V₂ K₁ K₂ O B R : Type} (W : OneWay V₁ V₂ K₁ K₂ O B R)

/-- The connected pair: the initiator takes part by its operation, the passive part by re-formation, and the
connector equates the passive reference with the supplied value. -/
def conn : Conn V₁ V₂ K₁ K₂ O where
  D₁ := W.D₁
  D₂ := W.D₂
  π₁ := W.π₁
  π₂ := W.π₂
  C := fun k₁ k₂ => W.rin k₂ = W.out k₁
  A₁ := W.Op
  A₂ := fun _ => W.F.Re W.D₂.Φ

/-- The value the initiator supplies at a present. -/
def sup (x₁ : V₁) : R := W.out (W.π₁ x₁)

/-- Joint formation: both formed, and the passive reference is the supplied value. -/
theorem Φ_iff (x : V₁ × V₂) :
    W.conn.Φ x ↔ W.D₁.Φ x.1 ∧ W.D₂.Φ x.2 ∧ W.F.ref x.2 = W.sup x.1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (W.rin_ref x.2).symm.trans h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (W.rin_ref x.2).trans h3⟩

theorem Φ_ref {x : V₁ × V₂} (h : W.conn.Φ x) : W.F.ref x.2 = W.sup x.1 := ((W.Φ_iff x).1 h).2.2

/-! ### Formation, decomposition, introduction -/

/-- **Decomposition of the shared event into its constituent obligations**: the initiator's local operation; the
passive re-formation (formed before and after by the passive law, bearer kept); the connector before and after. -/
theorem sev_iff (o : O) (x y : V₁ × V₂) :
    W.conn.SEv o x y ↔
      W.Op o x.1 y.1 ∧ (W.D₂.Φ x.2 ∧ W.D₂.Φ y.2 ∧ W.F.bearer y.2 = W.F.bearer x.2) ∧
        W.F.ref x.2 = W.sup x.1 ∧ W.F.ref y.2 = W.sup y.1 := by
  constructor
  · rintro ⟨hA₁, hA₂, hx, hy⟩
    exact ⟨hA₁, hA₂, W.Φ_ref hx, W.Φ_ref hy⟩
  · rintro ⟨hop, hre, hcx, hcy⟩
    have hv := W.D₁.ev_valid (W.op_ev o x.1 y.1 hop)
    exact ⟨hop, hre, (W.Φ_iff x).2 ⟨hv.1, hre.1, hcx⟩, (W.Φ_iff y).2 ⟨hv.2, hre.2.1, hcy⟩⟩

/-- The passive bearer is kept across a shared event. -/
theorem sev_bearer {o : O} {x y : V₁ × V₂} (h : W.conn.SEv o x y) : W.F.bearer y.2 = W.F.bearer x.2 :=
  h.2.1.2.2

/-- **Introduction of the shared event from the constituent laws.**  The initiator's local operation from `x.1` to
`y₁`, a formed passive present connected to it, and solvability of the passive law at the SAME bearer and the newly
supplied value give a passive completion `y₂` and the shared event to `(y₁, y₂)`. -/
theorem sev_intro {o : O} {x : V₁ × V₂} {y₁ : V₁} (hop : W.Op o x.1 y₁) (hx₂ : W.D₂.Φ x.2)
    (hc : W.F.ref x.2 = W.sup x.1) (hsolv : W.F.Solv W.D₂.Φ (W.F.bearer x.2) (W.sup y₁)) :
    ∃ y₂, W.conn.SEv o x (y₁, y₂) ∧ W.F.bearer y₂ = W.F.bearer x.2 ∧ W.F.ref y₂ = W.sup y₁ := by
  obtain ⟨y₂, hy₂, hb, hr⟩ := hsolv
  exact ⟨y₂, (W.sev_iff o x (y₁, y₂)).2 ⟨hop, ⟨hx₂, hy₂, hb⟩, hc, hr⟩, hb, hr⟩

/-- **Exactly when a shared event exists.**  For a given initiator successor `y₁`, a shared event of `o` from `x`
exists iff the local operation holds, the passive start is formed and connected, and the passive law is solvable at
its bearer and the newly supplied value. -/
theorem sev_exists_iff {o : O} {x : V₁ × V₂} {y₁ : V₁} :
    (∃ y₂, W.conn.SEv o x (y₁, y₂)) ↔
      W.Op o x.1 y₁ ∧ W.D₂.Φ x.2 ∧ W.F.ref x.2 = W.sup x.1 ∧
        W.F.Solv W.D₂.Φ (W.F.bearer x.2) (W.sup y₁) := by
  constructor
  · rintro ⟨y₂, h⟩
    obtain ⟨hop, hre, hcx, hcy⟩ := (W.sev_iff o x (y₁, y₂)).1 h
    exact ⟨hop, hre.1, hcx, y₂, hre.2.1, hre.2.2, hcy⟩
  · rintro ⟨hop, hx₂, hc, hsolv⟩
    obtain ⟨y₂, h, -, -⟩ := W.sev_intro hop hx₂ hc hsolv
    exact ⟨y₂, h⟩

/-- **Blocked re-formation.**  If the passive law is unsolvable at its bearer for the value supplied after every
local `o`-step of the initiator, there is no shared event of `o` from `x`. -/
theorem blocked {o : O} {x : V₁ × V₂}
    (h : ∀ y₁, W.Op o x.1 y₁ → ¬ W.F.Solv W.D₂.Φ (W.F.bearer x.2) (W.sup y₁)) :
    ¬ ∃ y, W.conn.SEv o x y := by
  rintro ⟨⟨y₁, y₂⟩, hs⟩
  exact h y₁ hs.1 ((W.sev_exists_iff (y₁ := y₁)).1 ⟨y₂, hs⟩).2.2.2

/-- **A changed supplied value moves the passive present**: the step is a re-formation at a changed input, not a
whole-present idle step. -/
theorem sev_passive_moves {o : O} {x y : V₁ × V₂} (h : W.conn.SEv o x y) (hne : W.sup y.1 ≠ W.sup x.1) :
    y.2 ≠ x.2 := by
  intro e
  apply hne
  rw [← W.Φ_ref h.post, ← W.Φ_ref h.pre, e]

/-- **Uniqueness, at its proved scope.**  Under determinate passive formation the passive completion of a shared
event is fixed by the initiator's successor. -/
theorem sev_passive_unique (hdet : W.F.Det W.D₂.Φ) {o : O} {x : V₁ × V₂} {y₁ : V₁} {y₂ y₂' : V₂}
    (h : W.conn.SEv o x (y₁, y₂)) (h' : W.conn.SEv o x (y₁, y₂')) : y₂' = y₂ :=
  hdet y₂ y₂' h.2.1.2.1 h'.2.1.2.1 ((W.sev_bearer h').trans (W.sev_bearer h).symm)
    ((W.Φ_ref h'.post).trans (W.Φ_ref h.post).symm)

/-- **What "bearer kept" does not fix.**  Every formed completion of the kept bearer at the newly supplied value is a
successor of the shared event: whatever the passive present holds besides its bearer and its reference is re-chosen
at the event (uniquely only under `Reform.Det`). -/
theorem sev_any_completion {o : O} {x : V₁ × V₂} {y₁ : V₁} {y₂ y₂' : V₂} (h : W.conn.SEv o x (y₁, y₂))
    (hy : W.D₂.Φ y₂') (hb : W.F.bearer y₂' = W.F.bearer x.2) (hr : W.F.ref y₂' = W.sup y₁) :
    W.conn.SEv o x (y₁, y₂') := by
  obtain ⟨hop, hre, hcx, -⟩ := (W.sev_iff o x (y₁, y₂)).1 h
  exact (W.sev_iff o x (y₁, y₂')).2 ⟨hop, ⟨hre.1, hy, hb⟩, hcx, hr⟩

/-- Every event of `conn.dyn` carries a local operation of the initiator: the dynamics has only shared events. -/
theorem event_has_op {x y : V₁ × V₂} (h : W.conn.dyn.E x y) : ∃ o, W.Op o x.1 y.1 := by
  obtain ⟨o, h⟩ := h
  exact ⟨o, h.1⟩

/-! ### Projection: the initiator to `D₁`, the passive part to its re-formation extension -/

/-- The passive part with re-formation admitted as an event of its own. -/
def reDyn : Dyn ℝ V₂ :=
  withEv W.D₂ (fun x y => W.D₂.E x y ∨ W.F.Re W.D₂.Φ x y) (fun _ _ h => by
    rcases h with h | h
    · exact W.D₂.ev_valid h
    · exact ⟨h.1, h.2.1⟩)

/-- The initiator's projection of a joint run is a run of `D₁`: its participation is an event of `D₁`. -/
theorem run_init {a c : ℝ} {x y : V₁ × V₂} (r : Run W.conn.dyn a c x y) : Run W.D₁ a c x.1 y.1 :=
  Conn.run_proj₁ (S := W.conn) (D₁' := W.D₁) (fun h => h) (fun _ h => h)
    (fun o x y h _ _ => Or.inl (W.op_ev o x y h)) r

/-- **The passive projection.**  The passive part's projection of a joint run is a run of `reDyn`.  It is not
claimed to be a run of `D₂`: the event relation of `D₂` need not admit a re-formation. -/
theorem run_passive {a c : ℝ} {x y : V₁ × V₂} (r : Run W.conn.dyn a c x y) : Run W.reDyn a c x.2 y.2 :=
  Conn.run_proj₂ (S := W.conn) (D₂' := W.reDyn) (fun h => h) (fun _ h => h)
    (fun _ _ _ h _ _ => Or.inl (Or.inr h)) r

/-- The passive projection is a run of `D₂` itself exactly under the premise of `Connected.run_member`: every
re-formation is a `D₂` event or the identity. -/
theorem run_passive_D₂ (hre : ∀ x y, W.F.Re W.D₂.Φ x y → W.D₂.E x y ∨ y = x) {a c : ℝ} {x y : V₁ × V₂}
    (r : Run W.conn.dyn a c x y) : Run W.D₂ a c x.2 y.2 :=
  Conn.run_proj₂ (S := W.conn) (D₂' := W.D₂) (fun h => h) (fun _ h => h) (fun _ x y h _ _ => hre x y h) r

/-! ### Reduction to the idle branch -/

/-- Under determinate passive formation, a shared event that leaves the supplied value unchanged keeps the passive
present. -/
theorem sev_idle_of_same (hdet : W.F.Det W.D₂.Φ) {o : O} {x y : V₁ × V₂} (h : W.conn.SEv o x y)
    (hsame : W.sup y.1 = W.sup x.1) : y.2 = x.2 :=
  Reform.re_idle_of_det hdet h.2.1 (by rw [W.Φ_ref h.post, W.Φ_ref h.pre, hsame])

/-- **Reduction to the old left branch.**  With (i) the supplied value unchanged by the step and (ii) determinate
passive formation, the shared event of `o` is "the initiator's operation while the passive present is kept", between
formed joint presents. -/
theorem sev_iff_pair_left (hdet : W.F.Det W.D₂.Φ) {o : O} {x y : V₁ × V₂}
    (hsame : W.sup y.1 = W.sup x.1) :
    W.conn.SEv o x y ↔ (W.Op o x.1 y.1 ∧ y.2 = x.2) ∧ W.conn.Φ x ∧ W.conn.Φ y := by
  constructor
  · intro h
    exact ⟨⟨h.1, W.sev_idle_of_same hdet h hsame⟩, h.pre, h.post⟩
  · rintro ⟨⟨hop, he⟩, hx, hy⟩
    exact ⟨hop, Reform.re_of_idle hx.2.1 he, hx, hy⟩

/-- In that case the shared event is an event of the inherited `pairDyn` (its first branch). -/
theorem sev_pair_event (hdet : W.F.Det W.D₂.Φ) {o : O} {x y : V₁ × V₂} (h : W.conn.SEv o x y)
    (hsame : W.sup y.1 = W.sup x.1) : W.conn.pair.E x y :=
  ⟨Or.inl ⟨W.op_ev o x.1 y.1 h.1, W.sev_idle_of_same hdet h hsame⟩, h.pre, h.post⟩

/-! ### Separation from the idle interleaving -/

/-- **Holding the passive present while the supplied value changes violates the connector.** -/
theorem idle_violates {x : V₁ × V₂} {y₁ : V₁} (hx : W.conn.Φ x) (hne : W.sup y₁ ≠ W.sup x.1) :
    ¬ W.conn.Φ (y₁, x.2) := by
  intro h
  apply hne
  have e₁ : W.F.ref x.2 = W.sup y₁ := W.Φ_ref h
  rw [← e₁, W.Φ_ref hx]

/-- The idle-partner pair dynamics in which the passive re-formation is admitted as a separate passive event. -/
def interleaved : Dyn ℝ (V₁ × V₂) := pairDyn W.D₁ W.reDyn W.π₁ W.π₂ W.conn.C

theorem interleaved_Φ_ref {x : V₁ × V₂} (h : W.interleaved.Φ x) : W.F.ref x.2 = W.sup x.1 :=
  (W.rin_ref x.2).symm.trans h.2.2

/-- **Every idle-partner event keeps the supplied value.**  Whichever part acts, the other present is kept and the
connector holds afterwards; so the value read by the connector is the same. -/
theorem interleaved_event_keeps_sup {x m : V₁ × V₂} (h : W.interleaved.E x m) : W.sup m.1 = W.sup x.1 := by
  obtain ⟨hcase, hx, hm⟩ := h
  have ex := W.interleaved_Φ_ref hx
  have em := W.interleaved_Φ_ref hm
  rcases hcase with ⟨-, h2⟩ | ⟨-, h1⟩
  · rw [← em, h2, ex]
  · rw [h1]

/-- **The supplied value cannot change at one instant in the idle-partner dynamics.**  Along every zero-span run of
`interleaved` — any finite chain of separate initiator events and passive re-formations at one instant — the supplied
value is the same at both ends. -/
theorem shared_value_fixed_at_an_instant {a c : ℝ} {x y : V₁ × V₂} (r : Run W.interleaved a c x y)
    (hac : a = c) : W.sup y.1 = W.sup x.1 := by
  induction r with
  | @seg a b p hab hp =>
    subst hac
    rfl
  | @ev a x y hE => exact W.interleaved_event_keeps_sup hE
  | @seq a b c x y z r₁ r₂ ih₁ ih₂ =>
    have h1 : a ≤ b := r₁.le
    have h2 : b ≤ c := r₂.le
    have hab : a = b := le_antisymm h1 (by rw [hac]; exact h2)
    have hbc : b = c := by rw [← hab]; exact hac
    rw [ih₂ hbc, ih₁ hab]

/-- **Failure of the idle interleaving, in either order.**  Between formed joint presents whose supplied values
differ there are no two separate idle-partner events through any intermediate present: both mixed endpoints (the
initiator's change with the passive present held, and the passive change with the initiator's present held) are
excluded. -/
theorem no_interleaving {x y : V₁ × V₂} (hne : W.sup y.1 ≠ W.sup x.1) :
    ¬ ∃ m, W.interleaved.E x m ∧ W.interleaved.E m y := by
  rintro ⟨m, h1, h2⟩
  apply hne
  rw [W.interleaved_event_keeps_sup h2, W.interleaved_event_keeps_sup h1]

/-! ### Replay at a chosen joint start -/

/-- The pairs of supplied values (before, after) that the operation `o` can produce across one local step. -/
def Supplies (o : O) (r r' : R) : Prop := ∃ x₁ y₁, W.Op o x₁ y₁ ∧ W.sup x₁ = r ∧ W.sup y₁ = r'

/-- **Replay of the shared event at the joint key, from component premises.**  `h₁`: the initiator's operation
replays at its key (its guard and update are decided by the key).  `hex`, `hread`: for re-formations between values
the operation can supply (`Supplies`), the passive law has a completion at the new start's own bearer and the
witnessed new reference, and the retained value of a re-formed present is fixed by the retained value before and
that reference.  The connector survives because it reads the two keys: the replayed initiator key is the witnessed
one, so the transported input is the witnessed reference. -/
theorem opFitAt_of_supplied {o : O} (h₁ : PFit W.D₁.Φ W.Op W.π₁ o)
    (hex : ∀ x y x' : V₂, W.F.Re W.D₂.Φ x y → W.Supplies o (W.F.ref x) (W.F.ref y) → W.D₂.Φ x' →
      W.π₂ x' = W.π₂ x → W.F.Solv W.D₂.Φ (W.F.bearer x') (W.F.ref y))
    (hread : ∀ x y x' y' : V₂, W.F.Re W.D₂.Φ x y → W.Supplies o (W.F.ref x) (W.F.ref y) →
      W.F.Re W.D₂.Φ x' y' → W.π₂ x' = W.π₂ x → W.F.ref y' = W.F.ref y → W.π₂ y' = W.π₂ y) :
    OpFitAt W.conn.dyn W.conn.SEv W.conn.key o := by
  intro x y x' hE hx' hπ
  obtain ⟨hop, hre, hcx, hcy⟩ := (W.sev_iff o x y).1 hE
  have hsup : W.Supplies o (W.F.ref x.2) (W.F.ref y.2) := ⟨x.1, y.1, hop, hcx.symm, hcy.symm⟩
  have hπ1 : W.π₁ x'.1 = W.π₁ x.1 := congrArg Prod.fst hπ
  have hπ2 : W.π₂ x'.2 = W.π₂ x.2 := congrArg Prod.snd hπ
  obtain ⟨y₁, a₁, -, e₁⟩ := h₁ x.1 y.1 x'.1 hop hE.pre.1 hE.post.1 hx'.1 hπ1
  obtain ⟨y₂, hy₂, hb, hr⟩ := hex x.2 y.2 x'.2 hre hsup hx'.2.1 hπ2
  have hRe : W.F.Re W.D₂.Φ x'.2 y₂ := ⟨hx'.2.1, hy₂, hb⟩
  have e₂ : W.π₂ y₂ = W.π₂ y.2 := hread x.2 y.2 x'.2 y₂ hre hsup hRe hπ2 hr
  have hc' : W.F.ref y₂ = W.sup y₁ := by
    show W.F.ref y₂ = W.out (W.π₁ y₁)
    rw [hr, hcy, e₁]
    rfl
  exact ⟨(y₁, y₂), (W.sev_iff o x' (y₁, y₂)).2 ⟨a₁, hRe, W.Φ_ref hx', hc'⟩, Prod.ext e₁ e₂⟩

/-- The same with the passive premises stated for EVERY re-formation (sufficient, stronger than needed). -/
theorem opFitAt {o : O} (h₁ : PFit W.D₁.Φ W.Op W.π₁ o)
    (hex : ∀ x y x' : V₂, W.F.Re W.D₂.Φ x y → W.D₂.Φ x' → W.π₂ x' = W.π₂ x →
      W.F.Solv W.D₂.Φ (W.F.bearer x') (W.F.ref y))
    (hread : ∀ x y x' y' : V₂, W.F.Re W.D₂.Φ x y → W.F.Re W.D₂.Φ x' y' → W.π₂ x' = W.π₂ x →
      W.F.ref y' = W.F.ref y → W.π₂ y' = W.π₂ y) :
    OpFitAt W.conn.dyn W.conn.SEv W.conn.key o :=
  W.opFitAt_of_supplied h₁ (fun x y x' h _ hx' hπ => hex x y x' h hx' hπ)
    (fun x y x' y' h _ h' hπ hr => hread x y x' y' h h' hπ hr)

/-- The same through the parts: the initiator's `PFit` and the passive part's `PFit` (`Reform.pfit`) combined by
`Conn.opFitAt`. -/
theorem opFitAt_of_parts {o : O} (h₁ : PFit W.D₁.Φ W.Op W.π₁ o)
    (h₂ : PFit W.D₂.Φ (fun _ : O => W.F.Re W.D₂.Φ) W.π₂ o) :
    OpFitAt W.conn.dyn W.conn.SEv W.conn.key o :=
  Conn.opFitAt (S := W.conn) h₁ h₂

/-- **Joint-level solvability is forced.**  If the shared event of `o` replays at the joint key, then from every
formed joint start with the key of a witnessed event the initiator has a local `o`-step after which the passive law
is solvable at that start's own bearer and the newly supplied value.  So solvability at the transported input is
necessary for replay, not only sufficient. -/
theorem solv_of_opFitAt {o : O} (hfit : OpFitAt W.conn.dyn W.conn.SEv W.conn.key o) {x y x' : V₁ × V₂}
    (h : W.conn.SEv o x y) (hx' : W.conn.Φ x') (hπ : W.conn.key x' = W.conn.key x) :
    ∃ y₁', W.Op o x'.1 y₁' ∧ W.π₁ y₁' = W.π₁ y.1 ∧
      W.F.Solv W.D₂.Φ (W.F.bearer x'.2) (W.sup y₁') := by
  obtain ⟨⟨y₁', y₂'⟩, hs, hk⟩ := hfit x y x' h hx' hπ
  have hsol := ((W.sev_exists_iff (y₁ := y₁')).1 ⟨y₂', hs⟩).2.2.2
  exact ⟨y₁', hs.1, congrArg Prod.fst hk, hsol⟩

/-- **A joint segment–event–segment realization from component data** (the shared-event analogue of
`pair_assemble`): component segments before and after, connected at every instant; the initiator's local operation
between its segment ends; the passive bearer kept between its segment ends. -/
theorem ses_assemble {o : O} {a b c : ℝ} {u₁ u₂ : ℝ → V₁} {v₁ v₂ : ℝ → V₂} (hab : a ≤ b) (hbc : b ≤ c)
    (hu₁ : W.D₁.L.Adm a b u₁) (hv₁ : W.D₂.L.Adm a b v₁)
    (hc₁ : ∀ t, a ≤ t → t ≤ b → W.rin (W.π₂ (v₁ t)) = W.out (W.π₁ (u₁ t)))
    (hop : W.Op o (u₁ b) (u₂ b)) (hbear : W.F.bearer (v₂ b) = W.F.bearer (v₁ b))
    (hu₂ : W.D₁.L.Adm b c u₂) (hv₂ : W.D₂.L.Adm b c v₂)
    (hc₂ : ∀ t, b ≤ t → t ≤ c → W.rin (W.π₂ (v₂ t)) = W.out (W.π₁ (u₂ t))) :
    SESReal W.conn.dyn W.conn.SEv W.conn.key a b c
      (fun t => (W.π₁ (u₁ t), W.π₂ (v₁ t))) (fun t => (W.π₁ (u₂ t), W.π₂ (v₂ t))) o (u₁ a, v₁ a)
      (fun t => (u₁ t, v₁ t)) (fun t => (u₂ t, v₂ t)) := by
  have adm₁ : W.conn.dyn.L.Adm a b (fun t => (u₁ t, v₁ t)) := ⟨hu₁, hv₁, hc₁⟩
  have adm₂ : W.conn.dyn.L.Adm b c (fun t => (u₂ t, v₂ t)) := ⟨hu₂, hv₂, hc₂⟩
  have f₁ : W.conn.Φ (u₁ b, v₁ b) := W.conn.dyn.formed adm₁ b hab (le_refl b)
  have f₂ : W.conn.Φ (u₂ b, v₂ b) := W.conn.dyn.formed adm₂ b (le_refl b) hbc
  exact ⟨hab, hbc, adm₁, rfl, fun _ _ _ => rfl, ⟨hop, ⟨f₁.2.1, f₂.2.1, hbear⟩, f₁, f₂⟩, adm₂,
    fun _ _ _ => rfl⟩

/-- **One supplied segment–event–segment history, replayed from a chosen formed joint start.**  From component
premises (segment fitting of each part; `PFit` of the initiator's operation; existence and readout fitting of the
passive law for the values the operation supplies), a history witnessed piecewise at the joint key is realized from
every formed joint present with the supplied retained start: both profiles on their whole intervals, the event at
the supplied time `b` by the SAME operation between the actual end of the first segment and the actual start of the
second, the passive bearer kept across it, the supplied retained end, and the timed joint run over `[a, c]`. -/
theorem ses_replay (hs₁ : SegFit W.D₁ W.π₁) (hs₂ : SegFit W.D₂ W.π₂) {o : O}
    (h₁ : PFit W.D₁.Φ W.Op W.π₁ o)
    (hex : ∀ x y x' : V₂, W.F.Re W.D₂.Φ x y → W.Supplies o (W.F.ref x) (W.F.ref y) → W.D₂.Φ x' →
      W.π₂ x' = W.π₂ x → W.F.Solv W.D₂.Φ (W.F.bearer x') (W.F.ref y))
    (hread : ∀ x y x' y' : V₂, W.F.Re W.D₂.Φ x y → W.Supplies o (W.F.ref x) (W.F.ref y) →
      W.F.Re W.D₂.Φ x' y' → W.π₂ x' = W.π₂ x → W.F.ref y' = W.F.ref y → W.π₂ y' = W.π₂ y)
    {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂} {l : K₁ × K₂}
    (hk : OpKRun W.conn.dyn W.conn.SEv W.conn.key (sesWord a b c q₁ q₂ o) (q₁ a) l)
    (x' : V₁ × V₂) (hx' : W.conn.Φ x') (hπ : W.conn.key x' = q₁ a) :
    ∃ p₁ p₂ : ℝ → V₁ × V₂, SESReal W.conn.dyn W.conn.SEv W.conn.key a b c q₁ q₂ o x' p₁ p₂ ∧
      W.conn.key (p₂ c) = l ∧ Run W.conn.dyn a c x' (p₂ c) ∧
      W.F.bearer (p₂ b).2 = W.F.bearer (p₁ b).2 := by
  obtain ⟨p₁, p₂, hses, hend⟩ :=
    ASIMath.Dynamics.ses_replay W.conn.labels (Conn.segFit (S := W.conn) hs₁ hs₂)
      (W.opFitAt_of_supplied h₁ hex hread) hk x' hx' hπ
  exact ⟨p₁, p₂, hses, hend, hses.run W.conn.labels, W.sev_bearer hses.ev⟩

end OneWay

end

end ASIMath.Dynamics
