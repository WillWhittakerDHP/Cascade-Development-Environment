import ASIDyn.Dynamics15.Math.Regroup
import ASIDyn.Dynamics11.Math.Receiver

/-!
# ASIDyn.Dynamics15.Math.Attach — actual histories with an ideal non-loading receiver attached

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
Real time.  Generic over a Dynamics01 connected pair `S` (the initiator), a key `κ` of the pair, an output map `out`
and a Dynamics11 receiver `Rc`, through Dynamics11's `recvNest S κ out Rc`.  No physics.

Write `W := (recvNest S κ out Rc).conn` for the outer pair: carrier `(V₁ × V₂) × V₃`, dynamics `W.dyn`, typed event
`W.SEv`.  The inner pair is `S` with `S.dyn`, `S.SEv`.

## Three distinct claims and what each needs

| claim | premises | declarations |
|---|---|---|
| **sound projection**: every outer history projects to an inner history with the same times, the same operations at the same positions, the inner components of the outer junction presents | none | `recvProj`, `proj_ops`, `proj_stepList`, `proj_visits` |
| **non-loading existence**: every inner history extends to an outer one on any chosen receiver bearer | `Recv.Total` (a completion at every bearer and reference; a segment of completions on a fixed bearer following every reference profile) | `recvLift`, `proj_lift`, `lift_exists` |
| ... **as a lift from a specified formed outer start** | the start is the completion `N.cmp` of its own bearer at its output (`StartCompat`) — exactly the starts of lifts built from `N` (`startCompat_iff`); `Reform.Det` supplies it at every formed start. Sufficient for `lift_from`; NOT necessary for some outer history from that start to project onto the inner one (`ASIDyn.Dynamics15.Interp.Premises.from_X`) | `StartCompat`, `startCompat_iff`, `startCompat_of_det`, `lift_from` |
| **exact recovery of the outer witness's readings** from its projection | `Recv.Total`, `Reform.Det`, a bearer-preserving receiver segment law (`BearerKept`); the bearer is the start's | `visit_eq_completion`, `recover_eligible`, `recover_stepList` |
| **a receiver reading map** | the channel reads a completion as a function `ψ β r` of an IDENTIFIED bearer and the reference | `lift_reading`, `recover_reading` |

`proj_lift`: the constructed lift keeps the actual inner history, as data, together with its operation positions,
and every visited receiver present has the chosen bearer (`lift_bearer`).

**Projection is not recovery.**  For an arbitrary outer history the projection always exists; what the receiver did
is recovered only under the extra laws of the last rows, and then only up to the presents the six windows read
(visits, both sides of every occurrence, endpoints): the outer segment profiles off their intervals are not
determined.  `recover_eligible` therefore states equality of eligible presents, not of witnesses.  The interpreted
basin and `Interp/Premises` show each extra law doing work: two bearers give the same inner history and different
indications (`two_offsets`); a receiver without a completion at a later reference admits no outer history over a
given inner one (`narrow_no_lift`); without `Reform.Det` recovery fails already on the empty history (`det_needed`);
without `BearerKept` it fails at the `last` window of a one-segment history whose offset jumps (`kept_needed`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.Inquiry ASIMath.Dynamics.Readings ASIMath.TimedInput

noncomputable section

section Attach

variable {V₁ V₂ V₃ K₁ K₂ K₃ O B R K : Type} (S : Conn V₁ V₂ K₁ K₂ O) (κ : V₁ × V₂ → K) (out : K → R)
  (Rc : Recv V₃ K₃ B R)

/-! ## Sound projection: no premise -/

/-- **The projection map**: outer present to its inner present.  Its laws are the first clauses of outer
formation, of the outer segment law and of the outer event. -/
def recvProj : HistMap (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv S.dyn S.SEv where
  f := Prod.fst
  formed := fun _ hx => hx.1
  seg := fun _ hp => hp.1
  step := fun _ _ _ h => h.1

variable {S κ out Rc}

theorem proj_ops {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) :
    ((recvProj S κ out Rc).hist H).ops = H.ops :=
  (recvProj S κ out Rc).ops_hist H

theorem proj_stepList {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) :
    ((recvProj S κ out Rc).hist H).stepList = H.stepList.map (Step.map Prod.fst) :=
  (recvProj S κ out Rc).stepList_hist H

theorem proj_visits {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) (t : ℝ) (v : V₁ × V₂) :
    ((recvProj S κ out Rc).hist H).Visits t v ↔ ∃ V, H.Visits t V ∧ V.1 = v :=
  (recvProj S κ out Rc).visits_hist H t v

/-! ## Non-loading existence: `Recv.Total` -/

variable (N : Rc.Total)

/-- **The lift on a chosen bearer `β`**: every inner present paired with the completion of `β` at its output.  Its
laws are Dynamics11's `recvNest_lift_Φ`, `recvNest_lift_adm`, `recvNest_lift_sev`. -/
def recvLift (κ : V₁ × V₂ → K) (out : K → R) (N : Rc.Total) (β : B) : HistMap S.dyn S.SEv (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv where
  f := N.over κ out β
  formed := fun _ hx => recvNest_lift_Φ S κ out N β hx
  seg := fun hab hp => recvNest_lift_adm S κ out N β hab hp
  step := fun _ _ _ h => recvNest_lift_sev S κ out N β h

/-- **The lift keeps the actual inner history**, as data: its projection is the history lifted. -/
theorem proj_lift (β : B) : ∀ {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y),
    (recvProj S κ out Rc).hist ((recvLift κ out N β).hist h) = h
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := proj_lift β rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := proj_lift β rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl

/-- Every inner history is the projection of an outer history, on any bearer. -/
theorem lift_exists (β : B) {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y) :
    ∃ H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c
      (N.over κ out β x) (N.over κ out β y), (recvProj S κ out Rc).hist H = h :=
  ⟨(recvLift κ out N β).hist h, proj_lift N β h⟩

/-- The lift's occurrences: the inner ones, at the same positions, each side completed on `β`. -/
theorem lift_stepList (β : B) {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y) :
    ((recvLift κ out N β).hist h).stepList = h.stepList.map (Step.map (N.over κ out β)) :=
  (recvLift κ out N β).stepList_hist h

/-- The lift's visits: each inner visit with the completion of `β` at its output. -/
theorem lift_visits (β : B) {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y) (t : ℝ)
    (V : (V₁ × V₂) × V₃) : ((recvLift κ out N β).hist h).Visits t V ↔ ∃ v, h.Visits t v ∧ V = (v, N.cmp β (out (κ v))) := by
  rw [(recvLift κ out N β).visits_hist h t V]
  exact exists_congr fun v => and_congr_right' eq_comm

/-- **The chosen bearer is kept at every visited receiver present** of the lift. -/
theorem lift_bearer (β : B) {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y) {t : ℝ}
    {V : (V₁ × V₂) × V₃} (hV : ((recvLift κ out N β).hist h).Visits t V) : Rc.F.bearer V.2 = β := by
  obtain ⟨v, -, rfl⟩ := (lift_visits N β h t V).1 hV
  exact N.bearer β _

/-- **A receiver reading map, on the lift.**  A channel of the outer carrier that reads a completion as a function
`ψ β r` of its bearer and reference reads, through every window, exactly `ψ β (out k)` for the inner retained values
`k` (at `κ`) shown through that window. -/
theorem lift_reading {Sb : Type} (C : Channels.{0, 0, 0} Sb ((V₁ × V₂) × V₃)) (s : Sb) (ψ : B → R → C.Val s)
    (hψ : ∀ x β r, C.read s (x, N.cmp β r) = ψ β r) (β : B) {a c : ℝ} (h : HistCase S.dyn S.SEv a c)
    (win : Window ℝ) (val : C.Val s) :
    ((recvLift κ out N β).case h).Reading C ⟨s, win⟩ val ↔ ∃ k, (h.hist.retained κ).Sees win k ∧ ψ β (out k) = val := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨v, hv, rfl⟩ := ((recvLift κ out N β).eligible_hist h.hist win V).1 hV
    exact ⟨κ v, (Hist.sees_retained_iff κ h.hist win (κ v)).2 ⟨v, hv, rfl⟩, (hψ v β _).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (Hist.sees_retained_iff κ h.hist win k).1 hk
    exact ⟨N.over κ out β v, ((recvLift κ out N β).eligible_hist h.hist win _).2 ⟨v, hv, rfl⟩, hψ v β _⟩

/-! ## From a specified formed outer start -/

/-- **Start compatibility**: the outer start is the completion of its own bearer at its output. -/
def StartCompat (X : (V₁ × V₂) × V₃) : Prop := X.2 = N.cmp (Rc.F.bearer X.2) (out (κ X.1))

/-- Start compatibility is exactly "the start is a lifted present on some bearer". -/
theorem startCompat_iff (X : (V₁ × V₂) × V₃) : StartCompat (κ := κ) (out := out) N X ↔ ∃ β, N.over κ out β X.1 = X := by
  constructor
  · intro h
    exact ⟨Rc.F.bearer X.2, Prod.ext rfl h.symm⟩
  · rintro ⟨β, e⟩
    have e2 : N.cmp β (out (κ X.1)) = X.2 := congrArg Prod.snd e
    show X.2 = N.cmp (Rc.F.bearer X.2) (out (κ X.1))
    rw [← e2, N.bearer]

/-- **Determinate formation gives start compatibility at every formed outer present.** -/
theorem startCompat_of_det (hdet : Rc.F.Det Rc.D.Φ) {X : (V₁ × V₂) × V₃} (hX : (recvNest S κ out Rc).conn.Φ X) :
    StartCompat (κ := κ) (out := out) N X := by
  obtain ⟨-, h3, hr⟩ := ((recvNest S κ out Rc).Φ_iff X).1 hX
  exact hdet (N.cmp (Rc.F.bearer X.2) (out (κ X.1))) X.2 (N.formed _ _) h3 (N.bearer _ _).symm
    (hr.trans (N.ref _ _).symm)

/-- **The lift from a specified compatible outer start**: an outer history from `X` itself, projecting to the given
inner history, keeping `X`'s bearer at every visit. -/
theorem lift_from {X : (V₁ × V₂) × V₃} (hX : StartCompat (κ := κ) (out := out) N X) {a c : ℝ} {y : V₁ × V₂}
    (h : Hist S.dyn S.SEv a c X.1 y) :
    ∃ H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X
        (y, N.cmp (Rc.F.bearer X.2) (out (κ y))),
      (recvProj S κ out Rc).hist H = h ∧ H.ops = h.ops ∧
        ∀ t V, H.Visits t V ↔ ∃ v, h.Visits t v ∧ V = (v, N.cmp (Rc.F.bearer X.2) (out (κ v))) := by
  obtain ⟨x₁, x₃⟩ := X
  have e : x₃ = N.cmp (Rc.F.bearer x₃) (out (κ x₁)) := hX
  revert h
  generalize hβ : Rc.F.bearer x₃ = β
  intro h
  rw [hβ] at e
  subst e
  exact ⟨(recvLift κ out N β).hist h, proj_lift N β h, (recvLift κ out N β).ops_hist h, lift_visits N β h⟩

/-! ## Exact recovery of an arbitrary outer witness's readings -/

/-- **A bearer-preserving receiver segment law**: the bearer is constant on every admissible receiver segment. -/
def BearerKept (Rc : Recv V₃ K₃ B R) : Prop :=
  ∀ {a b : ℝ} {p : ℝ → V₃}, a ≤ b → Rc.D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b → Rc.F.bearer (p t) = Rc.F.bearer (p a)

/-- Along an outer history the receiver bearer of the start is kept at every visited present, when receiver
segments keep the bearer.  (Events keep it by the outer event's re-formation clause.) -/
theorem visit_bearer (hkeep : BearerKept Rc) {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) :
    ∀ t V, H.Visits t V → Rc.F.bearer V.2 = Rc.F.bearer X.2 :=
  Hist.maintains (D := (recvNest S κ out Rc).conn.dyn) (Ev := (recvNest S κ out Rc).conn.SEv)
    (Inv := fun _ V => Rc.F.bearer V.2 = Rc.F.bearer X.2)
    (fun {_ _ p} hab (hp : (recvNest S κ out Rc).conn.dyn.L.Adm _ _ p) h0 t h1 h2 =>
      (hkeep hab hp.2.1 t h1 h2).trans h0)
    (fun {_ _ x z} (hE : (recvNest S κ out Rc).conn.SEv _ x z) (h0 : Rc.F.bearer x.2 = Rc.F.bearer X.2) =>
      ((recvNest S κ out Rc).sev_bearer hE).trans h0) H rfl

/-- **Every visited outer present is the completion of the start's bearer at its output**, under determinate
receiver formation and a bearer-preserving receiver segment law. -/
theorem visit_eq_completion (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) {t : ℝ}
    {V : (V₁ × V₂) × V₃} (hV : H.Visits t V) : N.over κ out (Rc.F.bearer X.2) V.1 = V := by
  have hΦ : (recvNest S κ out Rc).conn.Φ V :=
    Hist.visits_formed (fun _ _ _ h => ⟨h.2.2.1, h.2.2.2⟩) H hV
  obtain ⟨-, h3, hr⟩ := ((recvNest S κ out Rc).Φ_iff V).1 hΦ
  have hb := visit_bearer hkeep H t V hV
  have e : V.2 = N.cmp (Rc.F.bearer X.2) (out (κ V.1)) :=
    hdet (N.cmp (Rc.F.bearer X.2) (out (κ V.1))) V.2 (N.formed _ _) h3 ((N.bearer _ _).trans hb.symm).symm
      (hr.trans (N.ref _ _).symm)
  exact Prod.ext rfl e.symm

/-- **The reconstruction from the projection**, on the start's bearer: project, then lift. -/
def recvRecover (β : B) :
    HistMap (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv
      (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv :=
  (recvProj S κ out Rc).comp (recvLift κ out N β)

/-- **Exact recovery, every window**: under `Reform.Det` and `BearerKept`, an arbitrary outer history and the lift of
its projection on the start's bearer have the same eligible presents through every window. -/
theorem recover_eligible (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {a c : ℝ}
    (H : HistCase (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c) (win : Window ℝ)
    (V : (V₁ × V₂) × V₃) :
    ((recvRecover N (Rc.F.bearer H.start.2)).hist H.hist).Eligible win V ↔ H.hist.Eligible win V := by
  have fix : ∀ V', H.hist.Eligible win V' → N.over κ out (Rc.F.bearer H.start.2) V'.1 = V' := fun V' hV' => by
    obtain ⟨t, ht⟩ := HistCase.eligible_visited H win hV'
    exact visit_eq_completion N hdet hkeep H.hist ht
  rw [(recvRecover N _).eligible_hist H.hist win V]
  constructor
  · rintro ⟨V', hV', e⟩
    have e' : N.over κ out (Rc.F.bearer H.start.2) V'.1 = V := e
    rw [← e', fix V' hV']
    exact hV'
  · intro hV
    exact ⟨V, hV, fix V hV⟩

/-- **Exact recovery of the occurrence list**: the same positions, operations and outer junction presents. -/
theorem recover_stepList (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) :
    ((recvRecover N (Rc.F.bearer X.2)).hist H).stepList = H.stepList := by
  rw [(recvRecover N _).stepList_hist H]
  conv_rhs => rw [← List.map_id H.stepList]
  refine List.map_congr_left fun s hs => ?_
  have hv := Hist.stepList_visits H hs
  show (⟨s.time, s.op, N.over κ out _ s.pre.1, N.over κ out _ s.post.1⟩ : Step ℝ O _) = s
  rw [visit_eq_completion N hdet hkeep H hv.1, visit_eq_completion N hdet hkeep H hv.2]

/-- **Exact recovery of receiver readings**: under `Reform.Det`, `BearerKept` and a channel that reads a completion
as `ψ β r`, every reading of an arbitrary outer history through every window is `ψ β₀ (out k)` for the start's
bearer `β₀` and an inner retained value `k` shown through that window by the PROJECTED history, and conversely. -/
theorem recover_reading (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {Sb : Type}
    (C : Channels.{0, 0, 0} Sb ((V₁ × V₂) × V₃)) (s : Sb) (ψ : B → R → C.Val s)
    (hψ : ∀ x β r, C.read s (x, N.cmp β r) = ψ β r) {a c : ℝ}
    (H : HistCase (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c) (win : Window ℝ)
    (val : C.Val s) :
    H.Reading C ⟨s, win⟩ val ↔
      ∃ k, (((recvProj S κ out Rc).hist H.hist).retained κ).Sees win k ∧ ψ (Rc.F.bearer H.start.2) (out k) = val := by
  have e := lift_reading (κ := κ) (out := out) N C s ψ hψ (Rc.F.bearer H.start.2) ((recvProj S κ out Rc).case H) win val
  have e' : ((recvLift κ out N (Rc.F.bearer H.start.2)).case ((recvProj S κ out Rc).case H)).Reading C ⟨s, win⟩ val ↔
      H.Reading C ⟨s, win⟩ val := by
    show (∃ V, ((recvLift κ out N _).hist ((recvProj S κ out Rc).hist H.hist)).Eligible win V ∧ _) ↔
      ∃ V, H.hist.Eligible win V ∧ _
    have hc := (recvProj S κ out Rc).hist_comp (recvLift κ out N (Rc.F.bearer H.start.2)) H.hist
    rw [← hc]
    exact exists_congr fun V => and_congr_left' (recover_eligible N hdet hkeep H win V)
  exact e'.symm.trans e

end Attach

end

end ASIMath.Dynamics
