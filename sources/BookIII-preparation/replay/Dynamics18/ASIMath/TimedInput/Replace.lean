import ASIMath.TimedInput.Joint

/-!
# ASIMath.TimedInput.Replace — contextual abstraction, component substitution and wired regrouping

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Real time; generic; no physics.

## Abstraction of one component inside a joint, the environment kept concrete

`pairR D₁ D₂` replaces the first component of `pairDyn D₁ D₂ π₁ π₂ C` by its inherited **trace machine**
`D₁.tmach π₁ hs₁` (presents: retained values; segments: traces of `D₁`-segments; events: projected events), and keeps
the second component — the environment — as it is.

* `pairR_sound` (projection, needs only `SegFit`): every joint run is a run of the abstracted joint through the
  first component's retained trace, with the SAME environment presents.
* `pairR_lift` (**chosen-start lifting keeping the environment's actual behavior**): a run of the abstracted joint
  lifts, from EVERY formed concrete first-component start with the right key, to a joint run with the SAME
  environment start and end presents (`SegFit`/`EvFit` of `D₁`; the environment's segments and events are reused).
* `pRun_iff_pairR` (**exact replacement**): the public relation *(first key, environment present)* of the concrete
  joint is exactly the run relation of the abstracted joint (both directions; fitting used).
* `pRun_substitute` (**component substitution**): two concrete first components whose trace machines have the same
  segments, formed values and events give the same public relation in every environment; `pRun_include` is the
  sound one-way inclusion when only an inclusion of trace machines is available.

`cutJoint_replace_trace` (inherited) is cut-level and has no environment; the results here are run-level and keep
the environment's presents.  Profile-level preservation of supplied pieces is `realizes_lift_left` (`Joint`).

## Contexts reading the shared boundary

`segFit_pair_within`, `evFit_pair_within`: point conditions and interval laws that read only the joint retained
boundary preserve joint fitting (through the inherited `segFit_within`/`evFit_within`); such contexts may forbid rest.

## Wired regrouping of three components

`left3`/`right3` are the two parenthesizations of three components with a FULL ternary compatibility `C₃` (the inner
pair carries no constraint of its own; the outer join reads all three boundaries).  `regroup_run_iff`: their runs
correspond through the explicit state map `assoc3` (same clock, same events, same intervals); `regroup_Φ_iff`:
formation, including the ternary witness, corresponds.  `run_map` is the generic transport of runs along a map of
presents.

Scope.  Fitting, keys and compatibility are supplied; no arbitrary all-context replacement, word recovery,
uniqueness or necessity is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath

noncomputable section

/-- **Transport of runs along a map of presents** that carries segments to segments and events to events. -/
theorem run_map {V W : Type} {D : Dyn ℝ V} {D' : Dyn ℝ W} (f : V → W)
    (hL : ∀ {a b : ℝ} {p : ℝ → V}, D.L.Adm a b p → D'.L.Adm a b (fun t => f (p t)))
    (hE : ∀ {x y : V}, D.E x y → D'.E (f x) (f y)) {a c : ℝ} {x y : V} (r : Run D a c x y) :
    Run D' a c (f x) (f y) := by
  induction r with
  | @seg a b p hab hp => exact Run.seg (p := fun t => f (p t)) hab (hL hp)
  | ev h => exact Run.ev (hE h)
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

section Abstract

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- The joint with the first component abstracted to its trace machine. -/
def pairR (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop)
    (hs₁ : SegFit D₁ π₁) : Dyn ℝ (K₁ × V₂) :=
  pairDyn (D₁.tmach π₁ hs₁) D₂ id π₂ C

/-- **Soundness of abstraction**: joint runs project through the first component's retained trace, environment
presents unchanged. -/
theorem pairR_sound (hs₁ : SegFit D₁ π₁) {a c : ℝ} {x y : V₁ × V₂}
    (r : Run (pairDyn D₁ D₂ π₁ π₂ C) a c x y) :
    Run (pairR D₁ D₂ π₁ π₂ C hs₁) a c (π₁ x.1, x.2) (π₁ y.1, y.2) := by
  refine run_map (D := pairDyn D₁ D₂ π₁ π₂ C) (fun z => (π₁ z.1, z.2)) ?_ ?_ r
  · intro a b p hp
    exact ⟨⟨fun t => (p t).1, hp.1, fun _ _ _ => rfl⟩, hp.2.1, hp.2.2⟩
  · intro x y h
    obtain ⟨hcase, hx, hy⟩ := h
    refine ⟨?_, ⟨⟨x.1, hx.1, rfl⟩, hx.2.1, hx.2.2⟩, ⟨⟨y.1, hy.1, rfl⟩, hy.2.1, hy.2.2⟩⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨x.1, y.1, h1, rfl, rfl⟩, h2⟩
    · exact Or.inr ⟨h1, by show π₁ y.1 = π₁ x.1; rw [h2]⟩

/-- **Chosen-start lifting with the environment kept.** -/
theorem pairR_lift (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) {a c : ℝ} {X Y : K₁ × V₂}
    (r : Run (pairR D₁ D₂ π₁ π₂ C hs₁) a c X Y) :
    ∀ x₁' : V₁, D₁.Φ x₁' → π₁ x₁' = X.1 →
      ∃ y₁' : V₁, Run (pairDyn D₁ D₂ π₁ π₂ C) a c (x₁', X.2) (y₁', Y.2) ∧ π₁ y₁' = Y.1 := by
  induction r with
  | @seg a b q hab hq =>
      intro x₁' hx' hπ
      obtain ⟨⟨p₁, hp₁, hag⟩, hq₂, hqc⟩ := hq
      have hπa : π₁ x₁' = π₁ (p₁ a) := hπ.trans (hag a (le_refl a) hab).symm
      obtain ⟨p₁', hp₁', e₁, g₁⟩ := hs₁ hab hp₁ x₁' hx' hπa
      have hjoint : (pairDyn D₁ D₂ π₁ π₂ C).L.Adm a b (fun t => (p₁' t, (q t).2)) := by
        refine ⟨hp₁', hq₂, fun t h1 h2 => ?_⟩
        have e : π₁ (p₁' t) = (q t).1 := (g₁ t h1 h2).trans (hag t h1 h2)
        show C (π₁ (p₁' t)) (π₂ (q t).2)
        rw [e]; exact hqc t h1 h2
      refine ⟨p₁' b, ?_, (g₁ b hab (le_refl b)).trans (hag b hab (le_refl b))⟩
      have := Run.seg hab hjoint
      simpa [e₁] using this
  | @ev a X Y h =>
      intro x₁' hx' hπ
      obtain ⟨hcase, hX, hY⟩ := h
      rcases hcase with ⟨⟨x, y, hE, hx, hy⟩, h2⟩ | ⟨hE, h2⟩
      · obtain ⟨y₁', hE', hy'⟩ := he₁ hE hx' (hπ.trans hx.symm)
        have c1 : C (π₁ x₁') (π₂ X.2) := by rw [hπ]; exact hX.2.2
        have c2 : C (π₁ y₁') (π₂ X.2) := by rw [hy'.trans hy, ← h2]; exact hY.2.2
        have hev : (pairDyn D₁ D₂ π₁ π₂ C).E (x₁', X.2) (y₁', X.2) :=
          ⟨Or.inl ⟨hE', rfl⟩, ⟨hx', hX.2.1, c1⟩, ⟨(D₁.ev_valid hE').2, hX.2.1, c2⟩⟩
        refine ⟨y₁', ?_, hy'.trans hy⟩
        rw [h2]
        exact Run.ev hev
      · refine ⟨x₁', Run.ev ⟨Or.inr ⟨hE, rfl⟩, ⟨hx', hX.2.1, ?_⟩, ⟨hx', hY.2.1, ?_⟩⟩,
          hπ.trans h2.symm⟩
        · show C (π₁ x₁') (π₂ X.2); rw [hπ]; exact hX.2.2
        · show C (π₁ x₁') (π₂ Y.2); rw [hπ, ← h2]; exact hY.2.2
  | @seq a b c X M Y r₁ r₂ ih₁ ih₂ =>
      intro x₁' hx' hπ
      obtain ⟨m₁, rm, hm⟩ := ih₁ x₁' hx' hπ
      obtain ⟨y₁', ry, hy⟩ := ih₂ m₁ (Run.valid rm).2.1 hm
      exact ⟨y₁', Run.seq rm ry, hy⟩

/-- The public relation of the concrete joint: first component's key and the environment's present. -/
def PRun (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop)
    (a c : ℝ) (X Y : K₁ × V₂) : Prop :=
  ∃ x₁ y₁ : V₁, π₁ x₁ = X.1 ∧ π₁ y₁ = Y.1 ∧ Run (pairDyn D₁ D₂ π₁ π₂ C) a c (x₁, X.2) (y₁, Y.2)

/-- **Exact replacement**: the public relation of the concrete joint is the run relation of the abstracted joint. -/
theorem pRun_iff_pairR (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) (a c : ℝ) (X Y : K₁ × V₂) :
    PRun D₁ D₂ π₁ π₂ C a c X Y ↔ Run (pairR D₁ D₂ π₁ π₂ C hs₁) a c X Y := by
  constructor
  · rintro ⟨x₁, y₁, hx, hy, r⟩
    have := pairR_sound (D₂ := D₂) (π₂ := π₂) (C := C) hs₁ r
    rw [hx, hy] at this
    exact this
  · intro r
    obtain ⟨x₁, hx₁, hk⟩ := (Run.valid r).1.1
    obtain ⟨y₁, ry, hy⟩ := pairR_lift hs₁ he₁ r x₁ hx₁ hk
    exact ⟨x₁, y₁, hk, hy, ry⟩

/-- **Sound inclusion** under an inclusion of trace machines (segments, formed values, events). -/
theorem pRun_include {V₁' : Type} {D₁' : Dyn ℝ V₁'} {π₁' : V₁' → K₁} (hs₁ : SegFit D₁ π₁)
    (hs₁' : SegFit D₁' π₁') (he₁' : EvFit D₁' π₁')
    (hL : ∀ {a b : ℝ} {q : ℝ → K₁}, (D₁.tmach π₁ hs₁).L.Adm a b q → (D₁'.tmach π₁' hs₁').L.Adm a b q)
    (hΦ : ∀ k, (D₁.tmach π₁ hs₁).Φ k → (D₁'.tmach π₁' hs₁').Φ k)
    (hE : ∀ k l, (D₁.tmach π₁ hs₁).E k l → (D₁'.tmach π₁' hs₁').E k l) {a c : ℝ} {X Y : K₁ × V₂}
    (h : PRun D₁ D₂ π₁ π₂ C a c X Y) : PRun D₁' D₂ π₁' π₂ C a c X Y := by
  obtain ⟨x₁, y₁, hx, hy, r⟩ := h
  have r' := pairR_sound (D₂ := D₂) (π₂ := π₂) (C := C) hs₁ r
  rw [hx, hy] at r'
  have r'' : Run (pairR D₁' D₂ π₁' π₂ C hs₁') a c X Y := by
    refine run_map (D := pairR D₁ D₂ π₁ π₂ C hs₁) id ?_ ?_ r'
    · intro a b p hp
      exact ⟨hL hp.1, hp.2.1, hp.2.2⟩
    · intro x y h
      obtain ⟨hcase, hx, hy⟩ := h
      refine ⟨?_, ⟨hΦ _ hx.1, hx.2.1, hx.2.2⟩, ⟨hΦ _ hy.1, hy.2.1, hy.2.2⟩⟩
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hE _ _ h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
  exact (pRun_iff_pairR hs₁' he₁' a c X Y).2 r''

/-- **Component substitution.**  Two concrete first components with the same trace machine (segments, formed values
and events of their retained descriptions) have the same public relation in every environment and compatibility. -/
theorem pRun_substitute {V₁' : Type} {D₁' : Dyn ℝ V₁'} {π₁' : V₁' → K₁} (hs₁ : SegFit D₁ π₁)
    (he₁ : EvFit D₁ π₁) (hs₁' : SegFit D₁' π₁') (he₁' : EvFit D₁' π₁')
    (hL : ∀ {a b : ℝ} {q : ℝ → K₁}, (D₁.tmach π₁ hs₁).L.Adm a b q ↔ (D₁'.tmach π₁' hs₁').L.Adm a b q)
    (hΦ : ∀ k, (D₁.tmach π₁ hs₁).Φ k ↔ (D₁'.tmach π₁' hs₁').Φ k)
    (hE : ∀ k l, (D₁.tmach π₁ hs₁).E k l ↔ (D₁'.tmach π₁' hs₁').E k l) (a c : ℝ) (X Y : K₁ × V₂) :
    PRun D₁ D₂ π₁ π₂ C a c X Y ↔ PRun D₁' D₂ π₁' π₂ C a c X Y :=
  ⟨pRun_include hs₁ hs₁' he₁' (fun h => hL.1 h) (fun k h => (hΦ k).1 h) (fun k l h => (hE k l).1 h),
    pRun_include hs₁' hs₁ he₁ (fun h => hL.2 h) (fun k h => (hΦ k).2 h) (fun k l h => (hE k l).2 h)⟩

/-! ## Contexts that read the joint retained boundary -/

/-- A point condition and interval law that read only the joint retained boundary keep joint segment fitting. -/
theorem segFit_pair_within (hs₁ : SegFit D₁ π₁) (hs₂ : SegFit D₂ π₂) {κ : V₁ × V₂ → Prop}
    {J : ILaw ℝ (V₁ × V₂)} {hJ}
    (hκ : ∀ x y : V₁ × V₂, pairKey π₁ π₂ x = pairKey π₁ π₂ y → κ x → κ y)
    (hJ' : ∀ {a c : ℝ} {p p' : ℝ → V₁ × V₂},
      Agree a c (fun t => pairKey π₁ π₂ (p' t)) (fun t => pairKey π₁ π₂ (p t)) → J.Adm a c p → J.Adm a c p') :
    SegFit ((pairDyn D₁ D₂ π₁ π₂ C).within κ J hJ) (pairKey π₁ π₂) :=
  segFit_within (segFit_pair hs₁ hs₂)
    (fun {a c p p'} _ hag hall _ t h1 h2 => hκ (p t) (p' t) (hag t h1 h2).symm (hall t h1 h2)) hJ'

theorem evFit_pair_within (he₁ : EvFit D₁ π₁) (he₂ : EvFit D₂ π₂) {κ : V₁ × V₂ → Prop}
    {J : ILaw ℝ (V₁ × V₂)} {hJ}
    (hκ : ∀ x y : V₁ × V₂, pairKey π₁ π₂ x = pairKey π₁ π₂ y → κ x → κ y) :
    EvFit ((pairDyn D₁ D₂ π₁ π₂ C).within κ J hJ) (pairKey π₁ π₂) :=
  evFit_within (evFit_pair he₁ he₂) (fun {x y} h hx => hκ x y h hx)

end Abstract

/-! ## Wired regrouping of three components -/

section Regroup

variable {V₁ V₂ V₃ K₁ K₂ K₃ : Type} (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (D₃ : Dyn ℝ V₃)
  (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (π₃ : V₃ → K₃) (C₃ : K₁ → K₂ → K₃ → Prop)

/-- `(1 2) 3` with the full ternary compatibility on the outer join. -/
def left3 : Dyn ℝ ((V₁ × V₂) × V₃) :=
  pairDyn (pairDyn D₁ D₂ π₁ π₂ (fun _ _ => True)) D₃ (pairKey π₁ π₂) π₃ (fun k k₃ => C₃ k.1 k.2 k₃)

/-- `1 (2 3)` with the full ternary compatibility on the outer join. -/
def right3 : Dyn ℝ (V₁ × (V₂ × V₃)) :=
  pairDyn D₁ (pairDyn D₂ D₃ π₂ π₃ (fun _ _ => True)) π₁ (pairKey π₂ π₃) (fun k₁ k => C₃ k₁ k.1 k.2)

/-- The explicit state map between the parenthesizations. -/
def assoc3 (x : (V₁ × V₂) × V₃) : V₁ × (V₂ × V₃) := (x.1.1, (x.1.2, x.2))

/-- Its inverse. -/
def unassoc3 (x : V₁ × (V₂ × V₃)) : (V₁ × V₂) × V₃ := ((x.1, x.2.1), x.2.2)

/-- **Formation, including the ternary witness, corresponds.** -/
theorem regroup_Φ_iff (x : (V₁ × V₂) × V₃) :
    (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).Φ x ↔ (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).Φ (assoc3 x) := by
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h3, hc⟩
    exact ⟨h1, ⟨h2, h3, trivial⟩, hc⟩
  · rintro ⟨h1, ⟨h2, h3, -⟩, hc⟩
    exact ⟨⟨h1, h2, trivial⟩, h3, hc⟩

theorem left_to_right_L {a b : ℝ} {p : ℝ → (V₁ × V₂) × V₃}
    (hp : (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).L.Adm a b p) :
    (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).L.Adm a b (fun t => assoc3 (p t)) :=
  ⟨hp.1.1, ⟨hp.1.2.1, hp.2.1, fun _ _ _ => trivial⟩, hp.2.2⟩

theorem right_to_left_L {a b : ℝ} {p : ℝ → V₁ × (V₂ × V₃)}
    (hp : (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).L.Adm a b p) :
    (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).L.Adm a b (fun t => unassoc3 (p t)) :=
  ⟨⟨hp.1, hp.2.1.1, fun _ _ _ => trivial⟩, hp.2.1.2.1, hp.2.2⟩

theorem left_to_right_E {x y : (V₁ × V₂) × V₃} (h : (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).E x y) :
    (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).E (assoc3 x) (assoc3 y) := by
  obtain ⟨hcase, hx, hy⟩ := h
  refine ⟨?_, (regroup_Φ_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ x).1 hx, (regroup_Φ_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ y).1 hy⟩
  rcases hcase with ⟨⟨hin, -, -⟩, h3⟩ | ⟨h3, h12⟩
  · rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by simp only [assoc3]; rw [h2, h3]⟩
    · refine Or.inr ⟨⟨Or.inl ⟨h1, h3⟩, ⟨hx.1.2.1, hx.2.1, trivial⟩, ⟨hy.1.2.1, hy.2.1, trivial⟩⟩, h2⟩
  · refine Or.inr ⟨⟨Or.inr ⟨h3, by simp only [assoc3]; rw [h12]⟩, ⟨hx.1.2.1, hx.2.1, trivial⟩,
      ⟨hy.1.2.1, hy.2.1, trivial⟩⟩, by simp only [assoc3]; rw [h12]⟩

theorem right_to_left_E {x y : V₁ × (V₂ × V₃)} (h : (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).E x y) :
    (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).E (unassoc3 x) (unassoc3 y) := by
  obtain ⟨hcase, hx, hy⟩ := h
  have hx' : (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).Φ (unassoc3 x) :=
    (regroup_Φ_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ (unassoc3 x)).2 hx
  have hy' : (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).Φ (unassoc3 y) :=
    (regroup_Φ_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ (unassoc3 y)).2 hy
  refine ⟨?_, hx', hy'⟩
  rcases hcase with ⟨h1, h23⟩ | ⟨⟨hin, -, -⟩, h1⟩
  · refine Or.inl ⟨⟨Or.inl ⟨h1, by simp only [unassoc3]; rw [h23]⟩, ⟨hx.1, hx.2.1.1, trivial⟩,
      ⟨hy.1, hy.2.1.1, trivial⟩⟩, by simp only [unassoc3]; rw [h23]⟩
  · rcases hin with ⟨h2, h3⟩ | ⟨h3, h2⟩
    · refine Or.inl ⟨⟨Or.inr ⟨h2, by simp only [unassoc3]; rw [h1]⟩, ⟨hx.1, hx.2.1.1, trivial⟩,
        ⟨hy.1, hy.2.1.1, trivial⟩⟩, by simp only [unassoc3]; rw [h3]⟩
    · exact Or.inr ⟨h3, by simp only [unassoc3]; rw [h1, h2]⟩

/-- **Timed wired regrouping.**  Runs of `(1 2) 3` and `1 (2 3)` correspond through `assoc3`: same clock, same
segment intervals and profiles (re-paired), same events in the same order, and the full ternary compatibility
throughout every interval. -/
theorem regroup_run_iff {a c : ℝ} (x y : (V₁ × V₂) × V₃) :
    Run (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) a c x y ↔
      Run (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) a c (assoc3 x) (assoc3 y) := by
  constructor
  · exact run_map assoc3 (fun hp => left_to_right_L D₁ D₂ D₃ π₁ π₂ π₃ C₃ hp)
      (fun h => left_to_right_E D₁ D₂ D₃ π₁ π₂ π₃ C₃ h)
  · intro r
    have := run_map unassoc3 (fun hp => right_to_left_L D₁ D₂ D₃ π₁ π₂ π₃ C₃ hp)
      (fun h => right_to_left_E D₁ D₂ D₃ π₁ π₂ π₃ C₃ h) r
    exact this

end Regroup

end

end ASIMath.TimedInput
