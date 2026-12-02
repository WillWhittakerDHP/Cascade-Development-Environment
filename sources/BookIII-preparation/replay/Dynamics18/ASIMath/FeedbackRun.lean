import ASIMath.Feedback
import ASIMath.OptionalRealization

/-!
# ASIMath.FeedbackRun — the connected admission event, the external account, and runs

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-07 construction (event lifting `connEvFit` consolidated onto `Realization` in MathDev-08; the admission-event construction `exists_conn_attach'` still uses `ConnFits.exists_chan` directly and is not factored through `Driven`).  Real numbers via Mathlib (pinned `v4.35.0`); generic over an `Opt3Spec`
(a whole with one optional member) and a functional structure on it; no physics.

## What this file adds to `ASIMath.Feedback`

* `Opt3Spec.attach_cevent_iff'`: the **connected admission event, exactly**.  Between an organization-`false`
  and an organization-`true` present it holds iff both are formed, the **outer drive** is kept, members `0, 1`
  keep their installed data and member `2` enters with a datum meeting the admission premise.  (Compare
  `Opt3Spec.attach_event_iff'`, which keeps the inner reference.)  The inner reference and the shared
  assignment are re-established by formation against the kept drive and may jump.
* `connEvFit` (**event fitting in the connection class**; since MathDev-08 the common `Driven.evFit` of
  `ASIMath.Realization` for the feedback realizer, with `refEvFit` the same principle for the reference realizer): an admission event transfers to every formed
  present of the class with the same organization and drive.  The admitted member enters with a *given*
  datum `e` (premise `ini e`); the hypothesis `hent` says that attaching `e` keeps the bearer in the class —
  it is the explicit compatibility the connection requires of the entrant; the new connected channel exists
  by `ConnFits.exists_chan`.  No fixed entrant is assumed to be admissible: `hent` must be discharged.
* `extDyn`: the **external participant's own account** (its drive profile obeys a rate corridor and stays in
  the admissible set; its events keep the drive) and `conn_run_external`: every run of the connected context
  projects, through the drive, to a run of the external account.  Together with `agree_fnSeg` (member
  histories) this gives the maps from a connected joint history to its inner and external accounts.
* `conn_drive_separates`: a present pair with the same retained `(organization, reference)` but different
  shared assignment have different drives when `h ≠ 0` (a generic arithmetic lemma; the interpreted discriminator
  `ASIInterp.BearingFeedback.bearing_old_interface_insufficient` computes its pair directly and does not use it).

Scope.  Nothing here says the attachment is the only possible event; the event family is the supplied
`attachAllowed`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u

noncomputable section

namespace Opt3Spec

variable (P : Opt3Spec)

/-- **The connected admission event, exactly.** -/
theorem attach_cevent_iff' (ini : P.D → Prop) (u : OPres P.whole → ℝ) (x x' : P.X) (σ σ' : P.S)
    (a : Asg P.whole.St (P.whole.mem false)) (r : ∀ b, P.whole.mem false b → P.whole.V b)
    (a' : Asg P.whole.St (P.whole.mem true)) (r' : ∀ b, P.whole.mem true b → P.whole.V b) :
    CEvent (P.attachAllowed ini) u (⟨false, x, a, σ, r⟩ : OPres P.whole) ⟨true, x', a', σ', r'⟩ ↔
      OPres.Valid (W := P.whole) ⟨false, x, a, σ, r⟩ ∧
      OPres.Valid (W := P.whole) ⟨true, x', a', σ', r'⟩ ∧
      u ⟨true, x', a', σ', r'⟩ = u ⟨false, x, a, σ, r⟩ ∧
      a' 0 (memb_true 0) = a 0 (Or.inl fin3_ne_02) ∧ a' 1 (memb_true 1) = a 1 (Or.inl fin3_ne_12) ∧
      ini (a' 2 (memb_true 2)) := by
  constructor
  · rintro ⟨hp, hq, hu, m, ⟨_, _, hchg, hini⟩, t⟩
    refine ⟨hp, hq, hu, ?_, ?_, ?_⟩
    · exact ((hchg 0 _ _).1 (t.1 0 (Or.inl fin3_ne_02) (memb_true 0))).symm
    · exact ((hchg 1 _ _).1 (t.1 1 (Or.inl fin3_ne_12) (memb_true 1))).symm
    · exact (hini 2 _).1 (t.2 2 (memb_true 2) P.not_mem_false_two)
  · rintro ⟨hp, hq, hu, h0, h1, hi⟩
    refine ⟨hp, hq, hu, P.attachMv ini, ⟨rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
    · intro b hG hH
      exact fin3_cases (fun b => ∀ (hG : P.whole.mem false b) (hH : P.whole.mem true b),
          a b hG = a' b hH) (fun _ _ => h0.symm) (fun _ _ => h1.symm)
        (fun hG _ => absurd rfl ((memb_false_iff 2).1 hG)) b hG hH
    · intro b hH hn
      have hb2 : b = 2 := by
        by_cases h : b = 2
        · exact h
        · exact absurd ((memb_false_iff b).2 h) hn
      subst hb2
      exact hi

end Opt3Spec

/-! ## Event fitting in the connection class -/

section Event

variable {T : Type u} [LE T] [Std.IsLinearOrder T]

/-- **Existence of the connected admission event** from a present of the class: from a formed present of
organization `false` in the class (drive in `Dr`), attaching member `2` with datum `e` (`ini e`, and `hent`:
the attached bearer stays in the class) yields a formed present of organization `true`, in the class, with the
same drive, related to it by the connected event.  The new channel is the connected solution at the kept
drive (`ConnFits.exists_chan`); the inner reference is re-determined. -/
theorem exists_conn_attach (P : Opt3Spec) (F : Functional P.whole) {ex : P.X ≃ ℝ} {es : P.S ≃ ℝ}
    {κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop} {h m Λ : ℝ} {Dr : ℝ → Prop}
    (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) (ini : P.D → Prop) (e : P.D)
    (he : ini e)
    (hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩)
    (x1 : P.X) (a' : Asg P.whole.St (P.whole.mem false)) (σ' : P.S)
    (r' : ∀ b, P.whole.mem false b → P.whole.V b)
    (hx'v : OPres.Valid (W := P.whole) ⟨false, x1, a', σ', r'⟩)
    (hκx' : connClass ex es h κ Dr (⟨false, x1, a', σ', r'⟩ : OPres P.whole)) :
    ∃ y' : OPres P.whole, CEvent (P.attachAllowed ini) (driveOf ex es h)
        (⟨false, x1, a', σ', r'⟩ : OPres P.whole) y' ∧ connClass ex es h κ Dr y' ∧ y'.G = true ∧
      driveOf ex es h y' = driveOf ex es h (⟨false, x1, a', σ', r'⟩ : OPres P.whole) ∧
      y'.bearer = ⟨true, P.extend a' e⟩ := by
  have hκ'' : κ ⟨true, P.extend a' e⟩ := hent a' hκx'.1
  obtain ⟨c, hc, hcd⟩ := hfit.exists_chan hΛ hh hκ''
    (d := driveOf ex es h (⟨false, x1, a', σ', r'⟩ : OPres P.whole)) hκx'.2
  have hy'v : (F.assemble true (P.extend a' e) c).Valid := (F.valid_assemble_iff _ _ _).2 hc
  have hdy : driveOf ex es h (F.assemble true (P.extend a' e) c) =
      driveOf ex es h (⟨false, x1, a', σ', r'⟩ : OPres P.whole) := by
    simp only [driveOf, Functional.assemble]
    exact hcd
  have hev : CEvent (P.attachAllowed ini) (driveOf ex es h)
      (⟨false, x1, a', σ', r'⟩ : OPres P.whole) (F.assemble true (P.extend a' e) c) := by
    refine (Opt3Spec.attach_cevent_iff' P ini (driveOf ex es h) x1 c.x σ' c.σ a' r'
      (P.extend a' e) _).2 ⟨hx'v, hy'v, hdy, ?_, ?_, ?_⟩
    · simp [Opt3Spec.extend]
    · simp [Opt3Spec.extend]
    · simp [Opt3Spec.extend, he]
  refine ⟨F.assemble true (P.extend a' e) c, hev, ⟨hκ'', ?_⟩, rfl, hdy, rfl⟩
  rw [hdy]
  exact hκx'.2

/-- The same, for a present of organization `false` given as a bare present. -/
theorem exists_conn_attach' (P : Opt3Spec) (F : Functional P.whole) {ex : P.X ≃ ℝ} {es : P.S ≃ ℝ}
    {κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop} {h m Λ : ℝ} {Dr : ℝ → Prop}
    (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) (ini : P.D → Prop) (e : P.D)
    (he : ini e)
    (hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩)
    {x' : OPres P.whole} (hx'v : x'.Valid) (hG : x'.G = false)
    (hκx' : connClass ex es h κ Dr x') :
    ∃ y' : OPres P.whole, CEvent (P.attachAllowed ini) (driveOf ex es h) x' y' ∧
      connClass ex es h κ Dr y' ∧ y'.G = true ∧ driveOf ex es h y' = driveOf ex es h x' ∧
      ∀ a₀ : Asg P.whole.St (P.whole.mem false), x'.bearer = ⟨false, a₀⟩ →
        y'.bearer = ⟨true, P.extend a₀ e⟩ := by
  rcases x' with ⟨G', x1, a', σ', r'⟩
  simp only at hG
  subst hG
  obtain ⟨y', hev, hcl, hyG, hdy, hyb⟩ :=
    exists_conn_attach P F hfit hΛ hh ini e he hent x1 a' σ' r' hx'v hκx'
  refine ⟨y', hev, hcl, hyG, hdy, fun a₀ h0 => ?_⟩
  have h1 : a' = a₀ := eq_of_heq (Sigma.mk.inj h0).2
  subst h1
  exact hyb

/-- **Event fitting for a connected optional-member whole** — the common `Driven.evFit` for the feedback
realizer, with the attachment move's transport closure (`Opt3Spec.transportClosed`).  An admission event from
a present of the class, at a drive of `Dr`, transfers to every formed present of the class with the same
organization and drive: the admitted member enters with the datum `e` (`ini e`), members `0, 1` keep their data,
and the new connected channel is the realizer's solution at the kept drive.  The hypothesis `hent` —
attaching `e` keeps the bearer in the class — is the compatibility the entrant needs. -/
theorem connEvFit (P : Opt3Spec) (F : Functional P.whole) {ex : P.X ≃ ℝ} {es : P.S ≃ ℝ}
    {κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop} {h m Λ : ℝ} {Dr : ℝ → Prop}
    (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) (ini : P.D → Prop) (e : P.D)
    (he : ini e)
    (hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩)
    {Lreg : ILaw ℝ (OPres P.whole)} {hunit} {J : ILaw ℝ (OPres P.whole)} {hJ} :
    EvFit ((connDyn (P.attachAllowed ini) (driveOf ex es h) Lreg hunit).within
      (connClass ex es h κ Dr) J hJ) (fun p : OPres P.whole => (p.G, driveOf ex es h p)) :=
  (hfit.toDriven hΛ hh).evFit (P.transportClosed ini e he hent) (K := connClass ex es h κ Dr)
    (fun p hk => hk.1) (fun p _ hk => hk.2) (fun p q hp hq hd => ⟨hq, by have hd' : driveOf ex es h p = driveOf ex es h q := hd; exact hd' ▸ hp.2⟩)
    (Lreg := Lreg) (hunit := hunit) (J := J) (hJ := hJ)

end Event

/-! ## The external participant's account and the projection of runs -/

section External

variable {T : Type u} [LE T] [Std.IsLinearOrder T]

/-- **The external participant's own account.**  Its present is the drive `d ∈ Dr`; its segments keep the drive
in `Dr` and move it within the rate corridor `[lo, hi]` (`lo > 0` forces it to keep rising, forbidding rest);
its event keeps the drive. -/
def extDyn (lo hi : ℝ) (Dr : ℝ → Prop) : Dyn ℝ ℝ where
  L := ILaw.inf (CorridorLaw (V := ℝ) id lo hi) (Throughout Dr)
  Φ := Dr
  E := fun x y => y = x ∧ Dr x
  formed := fun h t h1 h2 => h.2 t h1 h2
  unit := fun a x hx => ⟨CorridorLaw.unit a x, (throughout_pt Dr a (fun _ => x)).2 hx⟩
  ev_valid := fun h => ⟨h.2, by rw [h.1]; exact h.2⟩

/-- **Projection to the external account.**  Every run of the connected context (the corridor law on the
drive) projects, through the drive readout, to a run of the external participant's account: the drive profile
of each segment is an external segment and each event keeps the drive. -/
theorem conn_run_external {W : OWhole} {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ} {h lo hi : ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {Dr : ℝ → Prop} {al : Allowed W}
    {Lreg : ILaw ℝ (OPres W)} {hunit} {hJ}
    {a c : ℝ} {x y : OPres W}
    (r : Run ((connDyn al (driveOf ex es h) Lreg hunit).within (connClass ex es h κ Dr)
      (CorridorLaw (driveOf ex es h) lo hi) hJ) a c x y) :
    Run (extDyn lo hi Dr) a c (driveOf ex es h x) (driveOf ex es h y) := by
  induction r with
  | @seg a b p hab hp =>
    exact Run.seg (p := fun t => driveOf ex es h (p t)) hab
      ⟨hp.2.2, fun t h1 h2 => (hp.2.1 t h1 h2).2⟩
  | @ev a x y hp =>
    exact Run.ev ⟨hp.1.2.2.1, hp.2.1.2⟩
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

end External

/-- **A generic arithmetic separation lemma (not used by the interpreted discriminator).**  Two presents with the same shared reference
but different shared assignment have different drives when the gain `h` is nonzero: the drive reads the
response, which the retained `(organization, reference)` forgets. -/
theorem conn_drive_separates {W : OWhole} (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) {h : ℝ} (hh : h ≠ 0)
    {p q : OPres W} (hx : p.x = q.x) (hσ : p.σ ≠ q.σ) :
    driveOf ex es h p ≠ driveOf ex es h q := by
  intro hd
  simp only [driveOf, hx] at hd
  have : h * es p.σ = h * es q.σ := by linarith
  exact hσ (es.injective (mul_left_cancel₀ hh this))

end

end ASIMath
