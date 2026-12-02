import ASIDyn.Dynamics11.Math.History

/-!
# ASIDyn.Dynamics11.Math.Receiver — a connected pair as INITIATOR for a downstream receiver

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 construction.  Real time.  Generic.  No physics.

## The construction

* `Recv` — a third part that reads a supplied reference and responds by re-formation: its dynamics, its key, its
  `Reform` account (bearer, reference) and the reference as read on its key.
* `recvNest S κ out Rc : OneWay …` — Dynamics01's one-way pair whose INITIATOR is the existing pair `S`: carrier the
  pair of inner presents, dynamics `S.dyn`, typed operation `S.SEv` (licensed by `S.labels`), retained key `κ` (any
  key of the pair; `S.key` is the native one), and an output map `out` of that key.  The directed connector sets the
  receiver's reference to `out (κ x)`.  Nothing is sent back to the pair.
* `recvFlat S out Rc : Flat3 …` — the flat three-part account of the same data at the native key;
  `recvNest_conn : (recvNest S S.key out Rc).conn = (recvFlat S out Rc).nested` by unfolding, so every result of
  `Nest` and `History` applies.

## Results

The event.
* `recvNest_Φ_iff`, `recvNest_sev_iff`: formation and the typed event written from the three local laws, both
  connectors and the three participation clauses: both ACTUAL inner participations, the receiver formed before and
  after on its KEPT bearer, the inner connector before and after, and the receiver's reference equal to the output
  before and after.  Both end presents are given; no completion is assumed to exist.
* `recvNest_sev_exists_iff`: for a given inner successor, an outer event exists iff the inner shared event holds, the
  receiver start is formed and connected, and the receiver's law is solvable at its kept bearer and the NEW output.
  `recvNest_blocked_inner`: with no inner shared event there is no outer event, whatever the receiver can solve.

Replay.
* `recvNest_opFitAt`: the outer event lifts at the outer key `(κ, receiver key)` when the inner event lifts at `κ`
  and the receiver's law has existence and readout fitting for the reference changes the operation can supply.
  `recvNest_opFitAt_native`: at the native key the inner premise follows from the two inner parts' `PFit`.
* `recvNest_inner_opFitAt` (**the inner lift is necessary**): if the receiver can re-form between the outputs of
  every inner event of `o`, then the outer lift at `(κ, receiver key)` gives the inner lift at `κ`.
  `recvNest_not_opFitAt`: the adverse schema — a witnessed outer event, a second formed outer start with the same
  outer key, no inner event there ⇒ the outer event does not replay at that key.
* `recvNest_ses_replay`: one supplied segment–event–segment history replayed from a chosen formed outer start.
  `recvNest_ses_inner`: every outer realization projects to an inner realization of the projected profiles.

Non-loading.
* `Recv.Total` — a completion law for the receiver: for every bearer and reference a formed completion, and for every
  reference profile an admissible segment of completions on a fixed bearer.
* `recvNest_lift_Φ`, `recvNest_lift_sev`, `recvNest_lift_adm`, `recvNest_lift_run`, `recvNest_lift_ses`: under
  `Recv.Total` every formed inner present, inner shared event, inner segment, inner run and inner realization
  extends to the outer pair on any chosen receiver bearer.  `recvNest_lift_ses_supplied`: the same realization with
  the outer profiles written from the supplied inner profiles.
* `recvNest_nonloading`: the inner pair's timed run relation inside the outer pair is its run relation alone.
  `recvNest_run_from`: under determinate receiver formation, from ANY formed outer present every inner run is the
  projection of an outer run from that present, the receiver keeping its bearer.
  `recvNest_sev_exists_total`: from a formed outer present an outer event of `o` exists iff an inner one does.
* `recvNest_opFitAt_iff_total`: for a total receiver with readout fitting, the outer lift at `(κ, receiver key)` is
  EQUIVALENT to the inner lift at `κ`.

Scope.  The pair is the initiator.  The receiver has no events of its own in `recvNest … .conn.dyn`
(`OneWay.event_has_op`).  A pair used as the responding part needs a joint re-formation law and is not treated.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

/-- **A receiving part**: its dynamics, its key, its account as a re-forming part (what it bears, the reference it
is formed at) and that reference as read on its key. -/
structure Recv (V₃ K₃ B R : Type) where
  D : Dyn ℝ V₃
  π : V₃ → K₃
  F : Reform V₃ B R
  rin : K₃ → R
  rin_ref : ∀ x, rin (π x) = F.ref x

section RecvNest

variable {V₁ V₂ V₃ K₁ K₂ K₃ O B R K : Type}

/-- **The connected pair `S` as initiator for the receiver `Rc`.**  The pair's retained key is `κ`, its typed
operation is its own shared event, and the receiver's reference is set to `out (κ x)`. -/
def recvNest (S : Conn V₁ V₂ K₁ K₂ O) (κ : V₁ × V₂ → K) (out : K → R) (Rc : Recv V₃ K₃ B R) :
    OneWay (V₁ × V₂) V₃ K K₃ O B R where
  D₁ := S.dyn
  D₂ := Rc.D
  π₁ := κ
  π₂ := Rc.π
  Op := S.SEv
  op_ev := S.labels
  F := Rc.F
  out := out
  rin := Rc.rin
  rin_ref := Rc.rin_ref

/-- The flat three-part account at the native key: the receiver's connector `reference = out (k₁, k₂)` and its
participation by re-formation. -/
def recvFlat (S : Conn V₁ V₂ K₁ K₂ O) (out : K₁ × K₂ → R) (Rc : Recv V₃ K₃ B R) :
    Flat3 V₁ V₂ V₃ K₁ K₂ K₃ O :=
  flatOf S Rc.D Rc.π (fun k k₃ => Rc.rin k₃ = out k) (fun _ => Rc.F.Re Rc.D.Φ)

/-- At the native key, the one-way nest is the nest of the flat account. -/
theorem recvNest_conn (S : Conn V₁ V₂ K₁ K₂ O) (out : K₁ × K₂ → R) (Rc : Recv V₃ K₃ B R) :
    (recvNest S S.key out Rc).conn = (recvFlat S out Rc).nested := rfl

variable (S : Conn V₁ V₂ K₁ K₂ O) (κ : V₁ × V₂ → K) (out : K → R) (Rc : Recv V₃ K₃ B R)

/-! ### Formation and the typed event, clause by clause -/

/-- **Formation**: the three local formation laws, the inner connector, and the receiver's reference equal to the
output of the pair's key. -/
theorem recvNest_Φ_iff (x : (V₁ × V₂) × V₃) :
    (recvNest S κ out Rc).conn.Φ x ↔
      S.D₁.Φ x.1.1 ∧ S.D₂.Φ x.1.2 ∧ Rc.D.Φ x.2 ∧ S.C (S.π₁ x.1.1) (S.π₂ x.1.2) ∧
        Rc.F.ref x.2 = out (κ x.1) := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2, hc⟩, h3, hr⟩ := ((recvNest S κ out Rc).Φ_iff x).1 h
    exact ⟨h1, h2, h3, hc, hr⟩
  · rintro ⟨h1, h2, h3, hc, hr⟩
    exact ((recvNest S κ out Rc).Φ_iff x).2 ⟨⟨h1, h2, hc⟩, h3, hr⟩

/-- **The typed event**, from the three local laws, both connectors and the three participation clauses: both actual
inner participations; the receiver formed before and after with its bearer kept; the inner formation and connector
and the receiver's reference at the output, before and after. -/
theorem recvNest_sev_iff (o : O) (x y : (V₁ × V₂) × V₃) :
    (recvNest S κ out Rc).conn.SEv o x y ↔
      S.A₁ o x.1.1 y.1.1 ∧ S.A₂ o x.1.2 y.1.2 ∧
        (Rc.D.Φ x.2 ∧ Rc.D.Φ y.2 ∧ Rc.F.bearer y.2 = Rc.F.bearer x.2) ∧
        (S.D₁.Φ x.1.1 ∧ S.D₂.Φ x.1.2 ∧ S.C (S.π₁ x.1.1) (S.π₂ x.1.2) ∧ Rc.F.ref x.2 = out (κ x.1)) ∧
        (S.D₁.Φ y.1.1 ∧ S.D₂.Φ y.1.2 ∧ S.C (S.π₁ y.1.1) (S.π₂ y.1.2) ∧ Rc.F.ref y.2 = out (κ y.1)) := by
  constructor
  · intro h
    obtain ⟨⟨a1, a2, hx, hy⟩, hre, hcx, hcy⟩ := ((recvNest S κ out Rc).sev_iff o x y).1 h
    exact ⟨a1, a2, hre, ⟨hx.1, hx.2.1, hx.2.2, hcx⟩, ⟨hy.1, hy.2.1, hy.2.2, hcy⟩⟩
  · rintro ⟨a1, a2, hre, ⟨x1, x2, xc, xr⟩, ⟨y1, y2, yc, yr⟩⟩
    exact ((recvNest S κ out Rc).sev_iff o x y).2 ⟨⟨a1, a2, ⟨x1, x2, xc⟩, ⟨y1, y2, yc⟩⟩, hre, xr, yr⟩

/-- **Exactly when an outer event exists**, for a given inner successor `y`: the inner shared event, a formed and
connected receiver start, and solvability of the receiver's law at its KEPT bearer and the NEW output.  The last
clause is a condition, not an assumption. -/
theorem recvNest_sev_exists_iff {o : O} {x : (V₁ × V₂) × V₃} {y : V₁ × V₂} :
    (∃ y₃, (recvNest S κ out Rc).conn.SEv o x (y, y₃)) ↔
      S.SEv o x.1 y ∧ Rc.D.Φ x.2 ∧ Rc.F.ref x.2 = out (κ x.1) ∧
        Rc.F.Solv Rc.D.Φ (Rc.F.bearer x.2) (out (κ y)) :=
  (recvNest S κ out Rc).sev_exists_iff

/-- **No inner event, no outer event** — whatever the receiver's law can solve. -/
theorem recvNest_blocked_inner {o : O} {x : (V₁ × V₂) × V₃} (h : ¬ ∃ y, S.SEv o x.1 y) :
    ¬ ∃ Y, (recvNest S κ out Rc).conn.SEv o x Y := by
  rintro ⟨Y, hY⟩
  exact h ⟨Y.1, hY.1⟩

/-- The receiver's bearer is kept across every outer event. -/
theorem recvNest_bearer {o : O} {x y : (V₁ × V₂) × V₃} (h : (recvNest S κ out Rc).conn.SEv o x y) :
    Rc.F.bearer y.2 = Rc.F.bearer x.2 :=
  (recvNest S κ out Rc).sev_bearer h

/-! ### Replay at the outer key -/

/-- **The outer event lifts at `(κ, receiver key)`** when (i) the inner shared event lifts at `κ` and (ii) for the
reference changes the operation can supply, the receiver's law has a completion at the new start's own bearer and
the retained value after re-formation is fixed by the retained value before and the new reference. -/
theorem recvNest_opFitAt {o : O} (hin : OpFitAt S.dyn S.SEv κ o)
    (hex : ∀ x y x' : V₃, Rc.F.Re Rc.D.Φ x y →
      (recvNest S κ out Rc).Supplies o (Rc.F.ref x) (Rc.F.ref y) → Rc.D.Φ x' → Rc.π x' = Rc.π x →
      Rc.F.Solv Rc.D.Φ (Rc.F.bearer x') (Rc.F.ref y))
    (hread : ∀ x y x' y' : V₃, Rc.F.Re Rc.D.Φ x y →
      (recvNest S κ out Rc).Supplies o (Rc.F.ref x) (Rc.F.ref y) → Rc.F.Re Rc.D.Φ x' y' →
      Rc.π x' = Rc.π x → Rc.F.ref y' = Rc.F.ref y → Rc.π y' = Rc.π y) :
    OpFitAt (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv (recvNest S κ out Rc).conn.key o :=
  (recvNest S κ out Rc).opFitAt_of_supplied ((S.pfit_sev_iff κ o).2 hin) hex hread

/-- **The inner lift is necessary.**  If the receiver can re-form between the outputs before and after every inner
event of `o`, replay of the outer event at `(κ, receiver key)` gives replay of the inner event at `κ`. -/
theorem recvNest_inner_opFitAt {o : O}
    (hout : OpFitAt (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
      (recvNest S κ out Rc).conn.key o)
    (hrecv : ∀ x y, S.SEv o x y →
      ∃ x₃ y₃, Rc.F.Re Rc.D.Φ x₃ y₃ ∧ Rc.F.ref x₃ = out (κ x) ∧ Rc.F.ref y₃ = out (κ y)) :
    OpFitAt S.dyn S.SEv κ o := by
  intro x y x' hE hx' hπ
  obtain ⟨x₃, y₃, hre, hrx, hry⟩ := hrecv x y hE
  have hsev : (recvNest S κ out Rc).conn.SEv o (x, x₃) (y, y₃) :=
    ((recvNest S κ out Rc).sev_iff o (x, x₃) (y, y₃)).2 ⟨hE, hre, hrx, hry⟩
  have hrx' : Rc.F.ref x₃ = out (κ x') := by
    rw [hπ]
    exact hrx
  have hX' : (recvNest S κ out Rc).conn.Φ (x', x₃) :=
    ((recvNest S κ out Rc).Φ_iff (x', x₃)).2 ⟨hx', hre.1, hrx'⟩
  have hkey : (recvNest S κ out Rc).conn.key (x', x₃) = (recvNest S κ out Rc).conn.key (x, x₃) :=
    Prod.ext hπ rfl
  obtain ⟨Y, hY, hk⟩ := hout (x, x₃) (y, y₃) (x', x₃) hsev hX' hkey
  exact ⟨Y.1, hY.1, congrArg Prod.fst hk⟩

/-- **The adverse schema.**  A witnessed outer event of `o`, a second formed outer start with the same outer key,
and no inner shared event of `o` from that start's inner present: the outer event does not replay at that key. -/
theorem recvNest_not_opFitAt {o : O} {X Y X' : (V₁ × V₂) × V₃}
    (hw : (recvNest S κ out Rc).conn.SEv o X Y) (hX' : (recvNest S κ out Rc).conn.Φ X')
    (hk : (recvNest S κ out Rc).conn.key X' = (recvNest S κ out Rc).conn.key X)
    (hno : ¬ ∃ y, S.SEv o X'.1 y) :
    ¬ OpFitAt (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
      (recvNest S κ out Rc).conn.key o := by
  intro hfit
  obtain ⟨Y', hY', -⟩ := hfit X Y X' hw hX' hk
  exact recvNest_blocked_inner S κ out Rc hno ⟨Y', hY'⟩

/-- **One supplied segment–event–segment history, replayed from a chosen formed outer start.**  Premises: segment
fitting of the pair at `κ` and of the receiver at its key; replay of the inner event at `κ`; the receiver's
existence and readout fitting for supplied reference changes. -/
theorem recvNest_ses_replay (hsin : SegFit S.dyn κ) (hs₃ : SegFit Rc.D Rc.π) {o : O}
    (hin : OpFitAt S.dyn S.SEv κ o)
    (hex : ∀ x y x' : V₃, Rc.F.Re Rc.D.Φ x y →
      (recvNest S κ out Rc).Supplies o (Rc.F.ref x) (Rc.F.ref y) → Rc.D.Φ x' → Rc.π x' = Rc.π x →
      Rc.F.Solv Rc.D.Φ (Rc.F.bearer x') (Rc.F.ref y))
    (hread : ∀ x y x' y' : V₃, Rc.F.Re Rc.D.Φ x y →
      (recvNest S κ out Rc).Supplies o (Rc.F.ref x) (Rc.F.ref y) → Rc.F.Re Rc.D.Φ x' y' →
      Rc.π x' = Rc.π x → Rc.F.ref y' = Rc.F.ref y → Rc.π y' = Rc.π y)
    {a b c : ℝ} {q₁ q₂ : ℝ → K × K₃} {l : K × K₃}
    (hk : OpKRun (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
      (recvNest S κ out Rc).conn.key (sesWord a b c q₁ q₂ o) (q₁ a) l)
    (x' : (V₁ × V₂) × V₃) (hx' : (recvNest S κ out Rc).conn.Φ x')
    (hπ : (recvNest S κ out Rc).conn.key x' = q₁ a) :
    ∃ p₁ p₂ : ℝ → (V₁ × V₂) × V₃,
      SESReal (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
        (recvNest S κ out Rc).conn.key a b c q₁ q₂ o x' p₁ p₂ ∧
      (recvNest S κ out Rc).conn.key (p₂ c) = l ∧
      Run (recvNest S κ out Rc).conn.dyn a c x' (p₂ c) ∧
      Rc.F.bearer (p₂ b).2 = Rc.F.bearer (p₁ b).2 :=
  (recvNest S κ out Rc).ses_replay hsin hs₃ ((S.pfit_sev_iff κ o).2 hin) hex hread hk x' hx' hπ

/-- **Every outer realization projects to an inner realization** of the projected profiles: the same times, the
same operation, the inner event between the actual inner presents. -/
theorem recvNest_ses_inner {a b c : ℝ} {q₁ q₂ : ℝ → K × K₃} {o : O} {x' : (V₁ × V₂) × V₃}
    {p₁ p₂ : ℝ → (V₁ × V₂) × V₃}
    (h : SESReal (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
      (recvNest S κ out Rc).conn.key a b c q₁ q₂ o x' p₁ p₂) :
    SESReal S.dyn S.SEv κ a b c (fun t => (q₁ t).1) (fun t => (q₂ t).1) o x'.1 (fun t => (p₁ t).1)
      (fun t => (p₂ t).1) where
  le₁ := h.le₁
  le₂ := h.le₂
  adm₁ := h.adm₁.1
  start := congrArg Prod.fst h.start
  prof₁ := fun t h1 h2 => congrArg Prod.fst (h.prof₁ t h1 h2)
  ev := h.ev.1
  adm₂ := h.adm₂.1
  prof₂ := fun t h1 h2 => congrArg Prod.fst (h.prof₂ t h1 h2)

end RecvNest

/-! ## The native key: premises from the parts -/

section Native

variable {V₁ V₂ V₃ K₁ K₂ K₃ O B R : Type} (S : Conn V₁ V₂ K₁ K₂ O) (out : K₁ × K₂ → R)
  (Rc : Recv V₃ K₃ B R)

/-- At the native key the inner premise is the two inner parts' `PFit` (Dynamics01's `Conn.opFitAt`). -/
theorem recvNest_opFitAt_native {o : O} (h₁ : PFit S.D₁.Φ S.A₁ S.π₁ o) (h₂ : PFit S.D₂.Φ S.A₂ S.π₂ o)
    (hex : ∀ x y x' : V₃, Rc.F.Re Rc.D.Φ x y →
      (recvNest S S.key out Rc).Supplies o (Rc.F.ref x) (Rc.F.ref y) → Rc.D.Φ x' → Rc.π x' = Rc.π x →
      Rc.F.Solv Rc.D.Φ (Rc.F.bearer x') (Rc.F.ref y))
    (hread : ∀ x y x' y' : V₃, Rc.F.Re Rc.D.Φ x y →
      (recvNest S S.key out Rc).Supplies o (Rc.F.ref x) (Rc.F.ref y) → Rc.F.Re Rc.D.Φ x' y' →
      Rc.π x' = Rc.π x → Rc.F.ref y' = Rc.F.ref y → Rc.π y' = Rc.π y) :
    OpFitAt (recvNest S S.key out Rc).conn.dyn (recvNest S S.key out Rc).conn.SEv
      (recvNest S S.key out Rc).conn.key o :=
  recvNest_opFitAt S S.key out Rc (Conn.opFitAt (S := S) h₁ h₂) hex hread

/-- The nested event and the flat event of the receiver account, at the actual presents. -/
theorem recvNest_sev_flat (o : O) (x y : (V₁ × V₂) × V₃) :
    (recvNest S S.key out Rc).conn.SEv o x y ↔ (recvFlat S out Rc).SEv o (assoc3 x) (assoc3 y) :=
  (recvFlat S out Rc).nested_sev_iff o x y

/-- Nested and flat formation of the receiver account. -/
theorem recvNest_Φ_flat (x : (V₁ × V₂) × V₃) :
    (recvNest S S.key out Rc).conn.Φ x ↔ (recvFlat S out Rc).Φ (assoc3 x) :=
  (recvFlat S out Rc).nested_Φ_iff x

/-- Nested and flat segments of the receiver account. -/
theorem recvNest_L_flat {a b : ℝ} (p : ℝ → (V₁ × V₂) × V₃) :
    (recvNest S S.key out Rc).conn.dyn.L.Adm a b p ↔
      (recvFlat S out Rc).dyn.L.Adm a b (fun t => assoc3 (p t)) :=
  (recvFlat S out Rc).nested_L_iff p

/-- One labelled history of the receiver account, nested and flat. -/
theorem recvNest_ses_flat {a b c : ℝ} {q₁ q₂ : ℝ → (K₁ × K₂) × K₃} {o : O} {x' : (V₁ × V₂) × V₃}
    {p₁ p₂ : ℝ → (V₁ × V₂) × V₃} :
    SESReal (recvNest S S.key out Rc).conn.dyn (recvNest S S.key out Rc).conn.SEv
        (recvNest S S.key out Rc).conn.key a b c q₁ q₂ o x' p₁ p₂ ↔
      SESReal (recvFlat S out Rc).dyn (recvFlat S out Rc).SEv (recvFlat S out Rc).key a b c
        (fun t => assoc3 (q₁ t)) (fun t => assoc3 (q₂ t)) o (assoc3 x') (fun t => assoc3 (p₁ t))
        (fun t => assoc3 (p₂ t)) :=
  (recvFlat S out Rc).nested_ses_iff

end Native

/-! ## A receiver with a completion law: non-loading -/

/-- **A completion law for a receiver.**  For every bearer and reference a formed completion with that bearer and
reference, and for every reference profile an admissible segment of completions on a fixed bearer. -/
structure Recv.Total {V₃ K₃ B R : Type} (Rc : Recv V₃ K₃ B R) where
  cmp : B → R → V₃
  formed : ∀ β r, Rc.D.Φ (cmp β r)
  bearer : ∀ β r, Rc.F.bearer (cmp β r) = β
  ref : ∀ β r, Rc.F.ref (cmp β r) = r
  adm : ∀ (β : B) (a b : ℝ) (r : ℝ → R), a ≤ b → Rc.D.L.Adm a b (fun t => cmp β (r t))

section NonLoading

variable {V₁ V₂ V₃ K₁ K₂ K₃ O B R K : Type} (S : Conn V₁ V₂ K₁ K₂ O) (κ : V₁ × V₂ → K) (out : K → R)
  {Rc : Recv V₃ K₃ B R} (N : Rc.Total)

include N

/-- The receiver's law is solvable at every bearer and reference. -/
theorem Recv.Total.solv (β : B) (r : R) : Rc.F.Solv Rc.D.Φ β r :=
  ⟨N.cmp β r, N.formed β r, N.bearer β r, N.ref β r⟩

/-- The receiver can re-form on a kept bearer between any two references. -/
theorem Recv.Total.re (β : B) (r r' : R) : Rc.F.Re Rc.D.Φ (N.cmp β r) (N.cmp β r') :=
  ⟨N.formed β r, N.formed β r', (N.bearer β r').trans (N.bearer β r).symm⟩

/-- The outer present over an inner present, on the receiver bearer `β`. -/
def Recv.Total.over (β : B) (x : V₁ × V₂) : (V₁ × V₂) × V₃ := (x, N.cmp β (out (κ x)))

/-- A formed inner present extends to a formed outer present on any receiver bearer. -/
theorem recvNest_lift_Φ (β : B) {x : V₁ × V₂} (hx : S.Φ x) :
    (recvNest S κ out Rc).conn.Φ (N.over κ out β x) :=
  ((recvNest S κ out Rc).Φ_iff _).2 ⟨hx, N.formed β _, N.ref β _⟩

/-- **An inner shared event extends to the outer event of the same operation**, the receiver re-forming on its kept
bearer at the new output. -/
theorem recvNest_lift_sev (β : B) {o : O} {x y : V₁ × V₂} (h : S.SEv o x y) :
    (recvNest S κ out Rc).conn.SEv o (N.over κ out β x) (N.over κ out β y) :=
  ((recvNest S κ out Rc).sev_iff o _ _).2 ⟨h, N.re β _ _, N.ref β _, N.ref β _⟩

/-- **An inner segment extends to an outer segment**, the receiver following the output on a fixed bearer. -/
theorem recvNest_lift_adm (β : B) {a b : ℝ} {p : ℝ → V₁ × V₂} (hab : a ≤ b) (hp : S.dyn.L.Adm a b p) :
    (recvNest S κ out Rc).conn.dyn.L.Adm a b (fun t => N.over κ out β (p t)) :=
  ⟨hp, N.adm β a b (fun t => out (κ (p t))) hab,
    fun _ _ _ => (Rc.rin_ref _).trans (N.ref β _)⟩

/-- **An inner run extends to an outer run** over the same span. -/
theorem recvNest_lift_run (β : B) {a c : ℝ} {x y : V₁ × V₂} (r : Run S.dyn a c x y) :
    Run (recvNest S κ out Rc).conn.dyn a c (N.over κ out β x) (N.over κ out β y) := by
  induction r with
  | @seg a b p hab hp =>
    exact Run.seg (p := fun t => N.over κ out β (p t)) hab (recvNest_lift_adm S κ out N β hab hp)
  | @ev a x y hE =>
    obtain ⟨o, h⟩ := hE
    exact Run.ev ⟨o, recvNest_lift_sev S κ out N β h⟩
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Non-loading.**  The inner pair's timed run relation inside the outer pair is its run relation alone. -/
theorem recvNest_nonloading (β : B) {a c : ℝ} (x y : V₁ × V₂) :
    Run S.dyn a c x y ↔ ∃ x₃ y₃, Run (recvNest S κ out Rc).conn.dyn a c (x, x₃) (y, y₃) := by
  constructor
  · intro r
    exact ⟨_, _, recvNest_lift_run S κ out N β r⟩
  · rintro ⟨x₃, y₃, r⟩
    exact (recvNest S κ out Rc).run_init r

/-- **From any actual formed outer start.**  Under determinate receiver formation, every run of the inner pair from
the inner present of a formed outer present `X` is the inner projection of an outer run FROM `X`, the receiver
keeping its own bearer and ending at the completion of that bearer at the final output. -/
theorem recvNest_run_from (hdet : Rc.F.Det Rc.D.Φ) {a c : ℝ} {X : (V₁ × V₂) × V₃} {y : V₁ × V₂}
    (hX : (recvNest S κ out Rc).conn.Φ X) (r : Run S.dyn a c X.1 y) :
    Run (recvNest S κ out Rc).conn.dyn a c X (y, N.cmp (Rc.F.bearer X.2) (out (κ y))) := by
  obtain ⟨-, h3, hr⟩ := ((recvNest S κ out Rc).Φ_iff X).1 hX
  have e : X.2 = N.cmp (Rc.F.bearer X.2) (out (κ X.1)) :=
    hdet (N.cmp (Rc.F.bearer X.2) (out (κ X.1))) X.2 (N.formed _ _) h3 (N.bearer _ _).symm
      (hr.trans (N.ref _ _).symm)
  have hXe : N.over κ out (Rc.F.bearer X.2) X.1 = X := Prod.ext rfl e.symm
  have r' := recvNest_lift_run S κ out N (Rc.F.bearer X.2) r
  rw [hXe] at r'
  exact r'

/-- **An inner realization extends to an outer realization** on any receiver bearer: the same times, the same
operation, the event between the extended actual presents. -/
theorem recvNest_lift_ses (β : B) {a b c : ℝ} {q₁ q₂ : ℝ → K} {o : O} {x' : V₁ × V₂}
    {p₁ p₂ : ℝ → V₁ × V₂} (h : SESReal S.dyn S.SEv κ a b c q₁ q₂ o x' p₁ p₂) :
    SESReal (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv (recvNest S κ out Rc).conn.key
      a b c (fun t => (recvNest S κ out Rc).conn.key (N.over κ out β (p₁ t)))
      (fun t => (recvNest S κ out Rc).conn.key (N.over κ out β (p₂ t))) o (N.over κ out β x')
      (fun t => N.over κ out β (p₁ t)) (fun t => N.over κ out β (p₂ t)) where
  le₁ := h.le₁
  le₂ := h.le₂
  adm₁ := recvNest_lift_adm S κ out N β h.le₁ h.adm₁
  start := congrArg (N.over κ out β) h.start
  prof₁ := fun _ _ _ => rfl
  ev := recvNest_lift_sev S κ out N β h.ev
  adm₂ := recvNest_lift_adm S κ out N β h.le₂ h.adm₂
  prof₂ := fun _ _ _ => rfl

/-- **The same extension with the outer profiles written from the SUPPLIED inner profiles** `q₁`, `q₂`: the inner
readouts are kept and the receiver's readout is the completion at the output of the supplied inner readout.
(Adopted from the separated review, finding F6.) -/
theorem recvNest_lift_ses_supplied (β : B) {a b c : ℝ} {q₁ q₂ : ℝ → K} {o : O} {x' : V₁ × V₂}
    {p₁ p₂ : ℝ → V₁ × V₂} (h : SESReal S.dyn S.SEv κ a b c q₁ q₂ o x' p₁ p₂) :
    SESReal (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv (recvNest S κ out Rc).conn.key
      a b c (fun t => (q₁ t, Rc.π (N.cmp β (out (q₁ t))))) (fun t => (q₂ t, Rc.π (N.cmp β (out (q₂ t))))) o
      (N.over κ out β x') (fun t => N.over κ out β (p₁ t)) (fun t => N.over κ out β (p₂ t)) := by
  have H := recvNest_lift_ses S κ out N β h
  refine ⟨H.le₁, H.le₂, H.adm₁, H.start, ?_, H.ev, H.adm₂, ?_⟩
  · intro t h1 h2
    have e : κ (p₁ t) = q₁ t := h.prof₁ t h1 h2
    show (κ (p₁ t), Rc.π (N.cmp β (out (κ (p₁ t))))) = _
    rw [e]
  · intro t h1 h2
    have e : κ (p₂ t) = q₂ t := h.prof₂ t h1 h2
    show (κ (p₂ t), Rc.π (N.cmp β (out (κ (p₂ t))))) = _
    rw [e]

/-- **From a formed outer present, an outer event of `o` exists iff an inner one does.**  The receiver neither
blocks an inner event nor supplies a missing one. -/
theorem recvNest_sev_exists_total {o : O} {X : (V₁ × V₂) × V₃} (hX : (recvNest S κ out Rc).conn.Φ X) :
    (∃ Y, (recvNest S κ out Rc).conn.SEv o X Y) ↔ ∃ y, S.SEv o X.1 y := by
  constructor
  · rintro ⟨Y, hY⟩
    exact ⟨Y.1, hY.1⟩
  · rintro ⟨y, hy⟩
    obtain ⟨-, h3, hr⟩ := ((recvNest S κ out Rc).Φ_iff X).1 hX
    obtain ⟨y₃, h⟩ := (recvNest_sev_exists_iff S κ out Rc (o := o) (x := X) (y := y)).2
      ⟨hy, h3, hr, N.solv (Rc.F.bearer X.2) (out (κ y))⟩
    exact ⟨(y, y₃), h⟩

/-- **For a total receiver the outer lift is the inner lift.**  With readout fitting of the receiver's law (and a
bearer to witness with), the outer event of `o` replays at `(κ, receiver key)` iff the inner shared event of `o`
replays at `κ`. -/
theorem recvNest_opFitAt_iff_total (β : B) {o : O}
    (hread : ∀ x y x' y' : V₃, Rc.F.Re Rc.D.Φ x y → Rc.F.Re Rc.D.Φ x' y' → Rc.π x' = Rc.π x →
      Rc.F.ref y' = Rc.F.ref y → Rc.π y' = Rc.π y) :
    OpFitAt (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
        (recvNest S κ out Rc).conn.key o ↔ OpFitAt S.dyn S.SEv κ o := by
  constructor
  · intro hout
    exact recvNest_inner_opFitAt S κ out Rc hout
      (fun x y _ => ⟨N.cmp β (out (κ x)), N.cmp β (out (κ y)), N.re β _ _, N.ref β _, N.ref β _⟩)
  · intro hin
    exact recvNest_opFitAt S κ out Rc hin (fun _ y x' _ _ _ _ => N.solv (Rc.F.bearer x') (Rc.F.ref y))
      (fun x y x' y' h _ h' hπ hr => hread x y x' y' h h' hπ hr)

end NonLoading

end

end ASIMath.Dynamics
