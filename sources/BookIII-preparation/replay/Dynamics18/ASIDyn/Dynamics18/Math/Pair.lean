import ASIDyn.Dynamics17.Math.Joint
import ASIMath.TimedInput.Joint

/-!
# ASIDyn.Dynamics18.Math.Pair — a joint history from two compatible component profiles

STATUS: Private candidate of the isolated ASI extension (Dynamics18; not accepted, not promoted; Cascade unchanged).
Real time.  Generic.  No physics.  Additive leaf: it changes no inherited declaration.

## What this leaf adds, and why

The inherited joint law `pairDyn D₁ D₂ π₁ π₂ C` (`ASIMath.TimedInput.Joint`) admits a joint segment when both
component segments are admissible AND the connector `C` holds at every instant of the interval (`pairL`).  The
Dynamics17 shared-witness theorem `timeIn_proj_overlap_iff_joint` reads a joint duration from two projections of
ONE actual history.  Nothing inherited supplies the two projections of a `pairDyn` history as `HistMap`s, or builds
the shared history from component profiles.  This leaf does both, and states the failure when the connector fails.

* `oneSeg D Ev p hab hp`: the one-segment actual history of an admissible segment (the history of
  `SegCase.toHist`, `oneSeg_toHist`).  `oneSeg_visits`, `oneSeg_timesAny`, `oneSeg_ops`.
* `pairFst hstep`, `pairSnd hstep`: the projections of a joint history to its components.  `hstep` is the one
  premise: every joint typed step is a step of that component (vacuous for an event-free joint, `O = Empty`).
* `pair_adm`, `pair_adm_iff`: a joint segment is exactly two component segments with the connector throughout.
* **`pairHist`**: the joint history built from component segments `p₁`, `p₂` and the connector at every instant.
  `pairFst_pairHist`, `pairSnd_pairHist` (by `rfl`): its projections ARE the component one-segment histories.
* **`pairHist_joint_dur`**: the common-clock joint duration of the two projections of `pairHist` equals the
  duration of `{t ∈ [a, b] | P (p₁ t) ∧ Q (p₂ t)}` (through Dynamics17 `timeIn_proj_overlap_iff_joint`).
* Adverse: `pair_visit_conn` (premise `hΦ`: every joint typed step relates formed joint presents; then every
  present a joint history visits satisfies the connector), and **`no_joint_of_conn_fail`** (premises `hΦ`,
  `hstep₁`, `hstep₂`): if at an instant `t` of the span the two projections of a joint history visit ONLY `u₁` and
  ONLY `u₂`, then `C (π₁ u₁) (π₂ u₂)`; so component values failing the connector at `t` are not what the
  projections of any joint history visit there.  `not_pair_adm_of_conn_fail` is the segment form.

## Scope

One supplied connector read on supplied keys; no scheduler, no feedback solver, no balance law.  The joint
duration result is for the projections of one actual joint history (the shared witness).  Separate component
histories on one clock are not a joint history; Dynamics17 `separate_same_joint_differs` (interpreted, in
`ASIDyn.Dynamics17.Interp.Basin`, outside the public entry) stays at its scope.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.TimedInput ASIMath.Duration

universe v z

/-! ## One-segment histories -/

section OneSeg
variable {V : Type v} {O : Type z}

/-- **The one-segment actual history** of an admissible segment `p` on `[a, b]`. -/
def oneSeg (D : Dyn ℝ V) (Ev : O → V → V → Prop) {a b : ℝ} (p : ℝ → V) (hab : a ≤ b) (hp : D.L.Adm a b p) :
    Hist D Ev a b (p a) (p b) :=
  Hist.seg p hab hp rfl (Hist.done b (p b) (D.formed hp b hab le_rfl))

variable {D : Dyn ℝ V} {Ev : O → V → V → Prop}

/-- The history of a segment case is the one-segment history of its profile. -/
theorem oneSeg_toHist {a b : ℝ} (hab : a ≤ b) (s : SegCase D.L a b) :
    (s.toHist (Ev := Ev) hab).hist = oneSeg D Ev s.path hab s.adm := rfl

/-- A one-segment history logs no operation. -/
theorem oneSeg_ops {a b : ℝ} (p : ℝ → V) (hab : a ≤ b) (hp : D.L.Adm a b p) :
    (oneSeg D Ev p hab hp).ops = [] := rfl

/-- **What a one-segment history visits**: exactly the profile on its closed interval. -/
theorem oneSeg_visits {a b : ℝ} (p : ℝ → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (t : ℝ) (v : V) :
    (oneSeg D Ev p hab hp).Visits t v ↔ a ≤ t ∧ t ≤ b ∧ v = p t := by
  show (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ (t = b ∧ v = p b) ↔ _
  constructor
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h
    · exact ⟨hab, le_rfl, rfl⟩
  · exact Or.inl

/-- **The any-side time set of a one-segment history.** -/
theorem oneSeg_timesAny {a b : ℝ} (p : ℝ → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (P : V → Prop) :
    (oneSeg D Ev p hab hp).timesAny P = {t | a ≤ t ∧ t ≤ b ∧ P (p t)} := by
  ext t
  constructor
  · rintro ⟨v, hv, hP⟩
    obtain ⟨h1, h2, rfl⟩ := (oneSeg_visits p hab hp t v).1 hv
    exact ⟨h1, h2, hP⟩
  · rintro ⟨h1, h2, hP⟩
    exact ⟨p t, (oneSeg_visits p hab hp t (p t)).2 ⟨h1, h2, rfl⟩, hP⟩

end OneSeg

/-! ## The joint law of two components and its projections -/

section Pair
variable {V₁ V₂ K₁ K₂ : Type} {O : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop} {Ev : O → V₁ × V₂ → V₁ × V₂ → Prop} {Ev₁ : O → V₁ → V₁ → Prop}
  {Ev₂ : O → V₂ → V₂ → Prop}

/-- **A joint segment is two component segments with the connector throughout.** -/
theorem pair_adm_iff {a b : ℝ} {q : ℝ → V₁ × V₂} :
    (pairDyn D₁ D₂ π₁ π₂ C).L.Adm a b q ↔
      D₁.L.Adm a b (fun t => (q t).1) ∧ D₂.L.Adm a b (fun t => (q t).2) ∧
        ∀ t, a ≤ t → t ≤ b → C (π₁ (q t).1) (π₂ (q t).2) := Iff.rfl

/-- Building a joint segment from component segments and the connector at every instant. -/
theorem pair_adm {a b : ℝ} {p₁ : ℝ → V₁} {p₂ : ℝ → V₂} (h₁ : D₁.L.Adm a b p₁) (h₂ : D₂.L.Adm a b p₂)
    (hc : ∀ t, a ≤ t → t ≤ b → C (π₁ (p₁ t)) (π₂ (p₂ t))) :
    (pairDyn D₁ D₂ π₁ π₂ C).L.Adm a b (fun t => (p₁ t, p₂ t)) :=
  ⟨h₁, h₂, hc⟩

/-- **The first projection** of a joint history.  Premise: each joint typed step is a step of component 1. -/
def pairFst (hstep : ∀ o x y, Ev o x y → Ev₁ o x.1 y.1) : HistMap (pairDyn D₁ D₂ π₁ π₂ C) Ev D₁ Ev₁ where
  f := Prod.fst
  formed := fun _ hx => hx.1
  seg := fun _ hp => hp.1
  step := hstep

/-- **The second projection** of a joint history.  Premise: each joint typed step is a step of component 2. -/
def pairSnd (hstep : ∀ o x y, Ev o x y → Ev₂ o x.2 y.2) : HistMap (pairDyn D₁ D₂ π₁ π₂ C) Ev D₂ Ev₂ where
  f := Prod.snd
  formed := fun _ hx => hx.2.1
  seg := fun _ hp => hp.2.1
  step := hstep

/-- **The joint history built from two compatible component profiles**: one joint segment on `[a, b]`. -/
def pairHist (Ev : O → V₁ × V₂ → V₁ × V₂ → Prop) {a b : ℝ} {p₁ : ℝ → V₁} {p₂ : ℝ → V₂} (hab : a ≤ b)
    (h₁ : D₁.L.Adm a b p₁) (h₂ : D₂.L.Adm a b p₂) (hc : ∀ t, a ≤ t → t ≤ b → C (π₁ (p₁ t)) (π₂ (p₂ t))) :
    Hist (pairDyn D₁ D₂ π₁ π₂ C) Ev a b (p₁ a, p₂ a) (p₁ b, p₂ b) :=
  oneSeg _ Ev (fun t => (p₁ t, p₂ t)) hab (pair_adm h₁ h₂ hc)

/-- **Its first projection is the component-1 one-segment history**, as data. -/
theorem pairFst_pairHist (hstep : ∀ o x y, Ev o x y → Ev₁ o x.1 y.1) {a b : ℝ} {p₁ : ℝ → V₁} {p₂ : ℝ → V₂}
    (hab : a ≤ b) (h₁ : D₁.L.Adm a b p₁) (h₂ : D₂.L.Adm a b p₂)
    (hc : ∀ t, a ≤ t → t ≤ b → C (π₁ (p₁ t)) (π₂ (p₂ t))) :
    (pairFst (D₂ := D₂) (π₁ := π₁) (π₂ := π₂) (C := C) hstep).hist (pairHist Ev hab h₁ h₂ hc) =
      oneSeg D₁ Ev₁ p₁ hab h₁ := rfl

/-- **Its second projection is the component-2 one-segment history**, as data. -/
theorem pairSnd_pairHist (hstep : ∀ o x y, Ev o x y → Ev₂ o x.2 y.2) {a b : ℝ} {p₁ : ℝ → V₁} {p₂ : ℝ → V₂}
    (hab : a ≤ b) (h₁ : D₁.L.Adm a b p₁) (h₂ : D₂.L.Adm a b p₂)
    (hc : ∀ t, a ≤ t → t ≤ b → C (π₁ (p₁ t)) (π₂ (p₂ t))) :
    (pairSnd (D₁ := D₁) (π₁ := π₁) (π₂ := π₂) (C := C) hstep).hist (pairHist Ev hab h₁ h₂ hc) =
      oneSeg D₂ Ev₂ p₂ hab h₂ := rfl

/-- **Joint duration from the shared witness.**  On every window, the common-clock joint time of the two projections
of `pairHist` is the time in `[a, b]` at which both component readings hold.  Route: Dynamics17
`timeIn_proj_overlap_iff_joint` (one shared history), then `oneSeg_timesAny`. -/
theorem pairHist_joint_dur (hstep₁ : ∀ o x y, Ev o x y → Ev₁ o x.1 y.1) (hstep₂ : ∀ o x y, Ev o x y → Ev₂ o x.2 y.2)
    {a b : ℝ} {p₁ : ℝ → V₁} {p₂ : ℝ → V₂} (hab : a ≤ b) (h₁ : D₁.L.Adm a b p₁) (h₂ : D₂.L.Adm a b p₂)
    (hc : ∀ t, a ≤ t → t ≤ b → C (π₁ (p₁ t)) (π₂ (p₂ t))) (P : V₁ → Prop) (Q : V₂ → Prop) {s e d : ℝ} :
    Dur (jointTimes ((pairFst (D₂ := D₂) (π₁ := π₁) (π₂ := π₂) (C := C) hstep₁).hist (pairHist Ev hab h₁ h₂ hc)) P
        ((pairSnd (D₁ := D₁) (π₁ := π₁) (π₂ := π₂) (C := C) hstep₂).hist (pairHist Ev hab h₁ h₂ hc)) Q) s e d ↔
      Dur {t | a ≤ t ∧ t ≤ b ∧ P (p₁ t) ∧ Q (p₂ t)} s e d := by
  rw [timeIn_proj_overlap_iff_joint]
  unfold Hist.TimeIn pairHist
  rw [oneSeg_timesAny]
  rfl

/-- **Every present a joint history visits satisfies the connector** (typed steps relate formed joint presents). -/
theorem pair_visit_conn (hΦ : ∀ o x z, Ev o x z → (pairDyn D₁ D₂ π₁ π₂ C).Φ x ∧ (pairDyn D₁ D₂ π₁ π₂ C).Φ z)
    {a c : ℝ} {x y : V₁ × V₂} (H : Hist (pairDyn D₁ D₂ π₁ π₂ C) Ev a c x y) {t : ℝ} {v : V₁ × V₂}
    (hv : H.Visits t v) : C (π₁ v.1) (π₂ v.2) :=
  (Hist.visits_formed hΦ H hv).2.2

/-- **No joint segment through a connector failure.** -/
theorem not_pair_adm_of_conn_fail {a b t : ℝ} {q : ℝ → V₁ × V₂} (h1 : a ≤ t) (h2 : t ≤ b)
    (hfail : ¬ C (π₁ (q t).1) (π₂ (q t).2)) : ¬ (pairDyn D₁ D₂ π₁ π₂ C).L.Adm a b q :=
  fun hq => hfail (hq.2.2 t h1 h2)

/-- **No joint history through a connector failure.**  If at an instant `t` of the span the projections of a joint
history `H` visit exactly the component presents `u₁` and `u₂`, those presents satisfy the connector.  So two
component profiles that fail the connector at `t` are not the projections of any joint history there. -/
theorem no_joint_of_conn_fail
    (hΦ : ∀ o x z, Ev o x z → (pairDyn D₁ D₂ π₁ π₂ C).Φ x ∧ (pairDyn D₁ D₂ π₁ π₂ C).Φ z)
    (hstep₁ : ∀ o x y, Ev o x y → Ev₁ o x.1 y.1) (hstep₂ : ∀ o x y, Ev o x y → Ev₂ o x.2 y.2)
    {a c : ℝ} {x y : V₁ × V₂} (H : Hist (pairDyn D₁ D₂ π₁ π₂ C) Ev a c x y) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ c)
    {u₁ : V₁} {u₂ : V₂} (hfail : ¬ C (π₁ u₁) (π₂ u₂))
    (hv₁ : ∀ w, ((pairFst (D₂ := D₂) (π₁ := π₁) (π₂ := π₂) (C := C) hstep₁).hist H).Visits t w → w = u₁)
    (hv₂ : ∀ w, ((pairSnd (D₁ := D₁) (π₁ := π₁) (π₂ := π₂) (C := C) hstep₂).hist H).Visits t w → w = u₂) :
    False := by
  obtain ⟨v, hv⟩ := Hist.visits_exists H h1 h2
  have e₁ := hv₁ v.1 (((pairFst hstep₁).visits_hist H t v.1).2 ⟨v, hv, rfl⟩)
  have e₂ := hv₂ v.2 (((pairSnd hstep₂).visits_hist H t v.2).2 ⟨v, hv, rfl⟩)
  exact hfail (e₁ ▸ e₂ ▸ pair_visit_conn hΦ H hv)

end Pair

end ASIMath.Inquiry
