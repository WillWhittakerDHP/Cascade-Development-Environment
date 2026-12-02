import ASIDyn.Dynamics17.Math.TimeTransport
import ASIDyn.Dynamics15.Math.Attach

/-!
# ASIDyn.Dynamics17.Math.TimeAttach — durations through an ideal non-loading receiver

STATUS: Private candidate of the isolated ASI extension (Dynamics17; not accepted, not promoted; Cascade unchanged).
Real time.  Generic over the Dynamics15 attachment `recvNest S κ out Rc` (outer pair `W`, inner pair `S`).

## Three different claims

| claim | premises | declaration |
|---|---|---|
| **projection, inner channel**: for EVERY outer history, time in an inner condition `P` is time of the projection in `P` | none | `proj_timeIn` |
| **lift on a chosen bearer `β`**: time of the lift in an outer condition `Q` is time of the inner history in the explicit pullback `v ↦ Q (v, N.cmp β (out (κ v)))` | `Recv.Total` (the lift exists) | `lift_timeIn`, `lift_timeIn_reading` |
| **receiver channel on an arbitrary outer history**, exact visit-level form | at the actual visits in the open window, `Q` agrees with a condition `Q'` of the inner component | `timeIn_of_visit_law` |
| **receiver channel on an arbitrary outer history**, from formation | `Recv.Total`, `Reform.Det`, `BearerKept`; the bearer is the start's | `recover_timeIn`, `recover_timeIn_reading` |

The second row is existence of one outer history (the lift) with a computed duration; it says nothing about other
outer histories over the same inner one.  The fourth row is about EVERY outer history: each visited outer present
is the completion of the start's bearer at its output (Dynamics15 `visit_eq_completion`), so its receiver
condition is the pullback at the identified bearer.

Two separate premises are at work and should not be confused.  (i) The **visit law** (or `Reform.Det` with
`BearerKept`) makes the receiver condition at each visit a function of the inner present and the start's bearer.
(ii) The **identity of that bearer** must be known to evaluate the pullback.  (i) is a premise about the model, not something a
history records; the projection does not retain (ii): the lifts of one inner history on two bearers have the same
projection, as data (`two_lifts_same_projection`), and their
times are those of two pullbacks.  Whether those pullbacks give different amounts depends on the model; the
interpreted basin, where (i) holds, gives `4` against `0` (`Interp/Basin.lean`, `offset_needed`), so there the
missing information is (ii).  Dynamics15's `det_needed` and `kept_needed` show (i) failing.  (Adopted from the separated
review, `REVIEW_DYN17_A`, F3.)

**Where the predicate comes from.**  A receiver condition read through a channel that reads a completion as `ψ β r`
pulls back to `v ↦ R (ψ β (out (κ v)))`: a retained inner channel (`κ`, `out`) supplies the reference, an
identified bearer `β` supplies the rest.  If either is missing, the pullback is not a condition on the inner history.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.Inquiry ASIMath.Dynamics.Readings ASIMath.TimedInput ASIMath.Duration

noncomputable section

section TimeAttach

variable {V₁ V₂ V₃ K₁ K₂ K₃ O B R K : Type} {S : Conn V₁ V₂ K₁ K₂ O} {κ : V₁ × V₂ → K} {out : K → R}
  {Rc : Recv V₃ K₃ B R}

/-! ## Projection: no premise -/

/-- **Every outer history spends in an inner condition what its projection spends.** -/
theorem proj_timeIn {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) (P : V₁ × V₂ → Prop)
    {s e d : ℝ} : ((recvProj S κ out Rc).hist H).TimeIn P s e d ↔ H.TimeIn (fun V => P V.1) s e d :=
  (recvProj S κ out Rc).timeIn_hist_iff H P

/-! ## The lift on a chosen bearer -/

variable (N : Rc.Total)

/-- **The lift's time in an outer condition is the inner history's time in the explicit pullback.** -/
theorem lift_timeIn (β : B) {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y)
    (Q : (V₁ × V₂) × V₃ → Prop) {s e d : ℝ} :
    ((recvLift κ out N β).hist h).TimeIn Q s e d ↔ h.TimeIn (fun v => Q (v, N.cmp β (out (κ v)))) s e d :=
  (recvLift κ out N β).timeIn_hist_iff h Q

/-- **The lift, read through a receiver channel** that reads a completion as `ψ β r`: the pullback is
`v ↦ R (ψ β (out (κ v)))`. -/
theorem lift_timeIn_reading {Sb : Type} (C : Channels.{0, 0, 0} Sb ((V₁ × V₂) × V₃)) (sb : Sb) (ψ : B → R → C.Val sb)
    (hψ : ∀ x β r, C.read sb (x, N.cmp β r) = ψ β r) (β : B) {a c : ℝ} {x y : V₁ × V₂}
    (h : Hist S.dyn S.SEv a c x y) (Rq : C.Val sb → Prop) {s e d : ℝ} :
    ((recvLift κ out N β).hist h).TimeIn (fun V => Rq (C.read sb V)) s e d ↔
      h.TimeIn (fun v => Rq (ψ β (out (κ v)))) s e d := by
  rw [lift_timeIn N β h]
  simp only [hψ]

/-- **The projection does not record the bearer**: the lifts of one inner history on any two bearers are outer
histories with the same projection (as data), and each one's time in an outer condition is the inner history's
time in the pullback at its own bearer.  This statement proves no difference (it holds with `β₁ = β₂`); a model
where the two pullbacks give different amounts is the interpreted basin (`offset_needed`). -/
theorem two_lifts_same_projection (β₁ β₂ : B) {a c : ℝ} {x y : V₁ × V₂} (h : Hist S.dyn S.SEv a c x y)
    (Q : (V₁ × V₂) × V₃ → Prop) {s e d₁ d₂ : ℝ} :
    (recvProj S κ out Rc).hist ((recvLift κ out N β₁).hist h) = (recvProj S κ out Rc).hist ((recvLift κ out N β₂).hist h) ∧
      (((recvLift κ out N β₁).hist h).TimeIn Q s e d₁ ↔ h.TimeIn (fun v => Q (v, N.cmp β₁ (out (κ v)))) s e d₁) ∧
      (((recvLift κ out N β₂).hist h).TimeIn Q s e d₂ ↔ h.TimeIn (fun v => Q (v, N.cmp β₂ (out (κ v)))) s e d₂) :=
  ⟨(proj_lift N β₁ h).trans (proj_lift N β₂ h).symm, lift_timeIn N β₁ h Q, lift_timeIn N β₂ h Q⟩

/-! ## A receiver channel on an arbitrary outer history -/

/-- **The exact visit-level condition.**  If, at every present an outer history actually visits in the open window,
the outer condition `Q` agrees with a condition `Q'` of the inner component, then the outer history's time in `Q` is
its projection's time in `Q'`. -/
theorem timeIn_of_visit_law {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y)
    (Q : (V₁ × V₂) × V₃ → Prop) (Q' : V₁ × V₂ → Prop) {s e d : ℝ}
    (hlaw : ∀ t V, s < t → t < e → H.Visits t V → (Q V ↔ Q' V.1)) :
    H.TimeIn Q s e d ↔ ((recvProj S κ out Rc).hist H).TimeIn Q' s e d := by
  rw [proj_timeIn H Q']
  have hc : ∀ t, s < t → t < e → (t ∈ H.timesAny Q ↔ t ∈ H.timesAny (fun V => Q' V.1)) := fun t h1 h2 =>
    ⟨fun ⟨V, hV, hq⟩ => ⟨V, hV, (hlaw t V h1 h2 hV).1 hq⟩, fun ⟨V, hV, hq⟩ => ⟨V, hV, (hlaw t V h1 h2 hV).2 hq⟩⟩
  exact ⟨fun hd => hd.congr hc, fun hd => hd.congr fun t h1 h2 => (hc t h1 h2).symm⟩

/-- **The visit law from formation**: under `Reform.Det` and `BearerKept`, every outer condition agrees at every
visit with its pullback at the start's bearer. -/
theorem visit_law_of_det (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y)
    (Q : (V₁ × V₂) × V₃ → Prop) :
    ∀ t V, H.Visits t V → (Q V ↔ Q (V.1, N.cmp (Rc.F.bearer X.2) (out (κ V.1)))) := fun _ V hV => by
  have e := visit_eq_completion N hdet hkeep H hV
  constructor
  · intro hq
    have : N.over κ out (Rc.F.bearer X.2) V.1 = V := e
    rw [← this] at hq
    exact hq
  · intro hq
    have : N.over κ out (Rc.F.bearer X.2) V.1 = V := e
    rw [← this]
    exact hq

/-- **Exact recovery of a receiver-condition duration** for an arbitrary outer history: its projection's time in
the pullback at the start's bearer. -/
theorem recover_timeIn (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y)
    (Q : (V₁ × V₂) × V₃ → Prop) {s e d : ℝ} :
    H.TimeIn Q s e d ↔
      ((recvProj S κ out Rc).hist H).TimeIn (fun v => Q (v, N.cmp (Rc.F.bearer X.2) (out (κ v)))) s e d :=
  timeIn_of_visit_law H Q _ fun t V _ _ hV => visit_law_of_det N hdet hkeep H Q t V hV

/-- **The same through a receiver channel** reading a completion as `ψ β r`: the pullback is
`v ↦ R (ψ β₀ (out (κ v)))` with `β₀` the start's bearer. -/
theorem recover_timeIn_reading (hdet : Rc.F.Det Rc.D.Φ) (hkeep : BearerKept Rc) {Sb : Type}
    (C : Channels.{0, 0, 0} Sb ((V₁ × V₂) × V₃)) (sb : Sb) (ψ : B → R → C.Val sb)
    (hψ : ∀ x β r, C.read sb (x, N.cmp β r) = ψ β r) {a c : ℝ} {X Y : (V₁ × V₂) × V₃}
    (H : Hist (recvNest S κ out Rc).conn.dyn (recvNest S κ out Rc).conn.SEv a c X Y) (Rq : C.Val sb → Prop)
    {s e d : ℝ} :
    H.TimeIn (fun V => Rq (C.read sb V)) s e d ↔
      ((recvProj S κ out Rc).hist H).TimeIn (fun v => Rq (ψ (Rc.F.bearer X.2) (out (κ v)))) s e d := by
  rw [recover_timeIn N hdet hkeep H]
  simp only [hψ]

end TimeAttach

end

end ASIMath.Dynamics
