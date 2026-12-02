import ASIMath.TimedInput.JointWords
import ASIMath.TimedInput.Replace

/-!
# ASIMath.TimedInput.ContextRegroup — named boundary-reading contexts, exact replacement inside them; regrouping
#   at the realization level and three-component joint histories

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation (repair of review R3a findings C2, C4, D1).  Real time; generic; no physics.

## The outer context class

A **boundary-reading context** `BCtx K₁ K₂` is a point condition `κ` and a local interval law `J` on the JOINT RETAINED
BOUNDARY `(first key, second key)` (vacuous for constant boundaries at one instant).  It is applied to the concrete
joint (`ctxC`, through `pairKey`) and to the joint with the first component abstracted to its trace machine (`ctxA`,
through `(k, π₂ x₂)`).  `pairRC_sound`, `pairRC_lift`, `pRunC_iff` (**exact replacement inside every boundary-reading
context**): the public relation *(first key, environment present)* of the concrete joint IN the context is exactly the
run relation of the abstracted joint IN the context; lifting keeps the environment's start and end presents.
`pair_backAtTargets` connects the joint keyed trace to Cascade's formed-relative `StepsLiftAtTargets`.

Four preservation notions, kept apart:
1. *present question* — a question on the retained key at one instant (`π` equality);
2. *endpoint reachability* — `BRun`/`HRun`/`PRun` relations between boundary values;
3. *chosen-start continuation* — `pairR_lift`, `pairRC_lift`, `TReal.continue`, `pair_backAtTargets`;
4. *exact profile/event preservation* — `realizes_lift_left`, `joint_lift_words`, `krun_lift`.

## Regrouping at the realization level; three-component histories

`KPiece.map`, `realizes_map`: realizations transport along maps of presents and keys.  `regroup_realizes` and
`regroup_realizes_back`: realizations of supplied pieces of either parenthesization transport to the other through
`assoc3`/`assocK` and back through `unassoc3`/`unassocK` (two one-way transports; no round-trip identity is stated).  `triple_of_hists` (**three-component joint history**): three admissible scheduled component histories with
supplied alignments (first `1` with `2` under no constraint, then `(1 2)` with `3` under the full ternary `C₃`) are
realized from a formed compatible triple start as ONE realization and one run of `(1 2) 3`, and therefore of
`1 (2 3)`.  The continuous pair composition is NOT `RMoore.couple3`: no discrete cross-read slots or previous-readout
semantics are involved, and no correspondence with `couple3_nested` is claimed; the "wire" is the compatibility read on
retained boundaries.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

/-- An interval law pulled back along a map of presents. -/
def ILaw.comap {V W : Type} (f : V → W) (J : ILaw ℝ W) : ILaw ℝ V where
  Adm a b p := J.Adm a b (fun t => f (p t))
  ext := fun h hp => J.ext (fun t h1 h2 => by simp only [h t h1 h2]) hp
  glue := fun hab hbc h₁ h₂ => J.glue hab hbc h₁ h₂
  mono := fun h1 h2 h3 hp => J.mono h1 h2 h3 hp

/-- **A boundary-reading context**: a point condition and a local interval law on the joint retained boundary. -/
structure BCtx (K₁ K₂ : Type) where
  κ : K₁ × K₂ → Prop
  J : ILaw ℝ (K₁ × K₂)
  unit : ∀ (a : ℝ) (k : K₁ × K₂), κ k → J.Adm a a (fun _ => k)

section Ctx

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- The concrete joint in the context. -/
def ctxC (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop) (B : BCtx K₁ K₂) :
    Dyn ℝ (V₁ × V₂) :=
  (pairDyn D₁ D₂ π₁ π₂ C).within (fun x => B.κ (pairKey π₁ π₂ x)) (ILaw.comap (pairKey π₁ π₂) B.J)
    (fun a x _ hκ => B.unit a _ hκ)

/-- The abstracted joint in the context. -/
def ctxA (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (C : K₁ → K₂ → Prop) (hs₁ : SegFit D₁ π₁)
    (B : BCtx K₁ K₂) : Dyn ℝ (K₁ × V₂) :=
  (pairR D₁ D₂ π₁ π₂ C hs₁).within (fun X => B.κ (X.1, π₂ X.2)) (ILaw.comap (fun X : K₁ × V₂ => (X.1, π₂ X.2)) B.J)
    (fun a x _ hκ => B.unit a _ hκ)

/-- **Soundness of abstraction inside the context.** -/
theorem pairRC_sound (hs₁ : SegFit D₁ π₁) (B : BCtx K₁ K₂) {a c : ℝ} {x y : V₁ × V₂}
    (r : Run (ctxC D₁ D₂ π₁ π₂ C B) a c x y) :
    Run (ctxA D₁ D₂ π₁ π₂ C hs₁ B) a c (π₁ x.1, x.2) (π₁ y.1, y.2) := by
  refine run_map (D := ctxC D₁ D₂ π₁ π₂ C B) (fun z => (π₁ z.1, z.2)) ?_ ?_ r
  · intro a b p hp
    exact ⟨⟨⟨fun t => (p t).1, hp.1.1, fun _ _ _ => rfl⟩, hp.1.2.1, hp.1.2.2⟩, hp.2.1, hp.2.2⟩
  · intro x y h
    obtain ⟨⟨hcase, hx, hy⟩, hκx, hκy⟩ := h
    refine ⟨⟨?_, ⟨⟨x.1, hx.1, rfl⟩, hx.2.1, hx.2.2⟩, ⟨⟨y.1, hy.1, rfl⟩, hy.2.1, hy.2.2⟩⟩, hκx, hκy⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨x.1, y.1, h1, rfl, rfl⟩, h2⟩
    · exact Or.inr ⟨h1, by show π₁ y.1 = π₁ x.1; rw [h2]⟩

/-- **Chosen-start lifting inside the context, environment kept.** -/
theorem pairRC_lift (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) (B : BCtx K₁ K₂) {a c : ℝ} {X Y : K₁ × V₂}
    (r : Run (ctxA D₁ D₂ π₁ π₂ C hs₁ B) a c X Y) :
    ∀ x₁' : V₁, D₁.Φ x₁' → π₁ x₁' = X.1 →
      ∃ y₁' : V₁, Run (ctxC D₁ D₂ π₁ π₂ C B) a c (x₁', X.2) (y₁', Y.2) ∧ π₁ y₁' = Y.1 := by
  induction r with
  | @seg a b q hab hq =>
      intro x₁' hx' hπ
      obtain ⟨⟨⟨p₁, hp₁, hag⟩, hq₂, hqc⟩, hqκ, hqJ⟩ := hq
      have hπa : π₁ x₁' = π₁ (p₁ a) := hπ.trans (hag a (le_refl a) hab).symm
      obtain ⟨p₁', hp₁', e₁, g₁⟩ := hs₁ hab hp₁ x₁' hx' hπa
      have hk : ∀ t, a ≤ t → t ≤ b → π₁ (p₁' t) = (q t).1 := fun t h1 h2 => (g₁ t h1 h2).trans (hag t h1 h2)
      have hjoint : (ctxC D₁ D₂ π₁ π₂ C B).L.Adm a b (fun t => (p₁' t, (q t).2)) := by
        refine ⟨⟨hp₁', hq₂, fun t h1 h2 => ?_⟩, fun t h1 h2 => ?_, ?_⟩
        · show C (π₁ (p₁' t)) (π₂ (q t).2)
          rw [hk t h1 h2]; exact hqc t h1 h2
        · show B.κ (π₁ (p₁' t), π₂ (q t).2)
          rw [hk t h1 h2]; exact hqκ t h1 h2
        · refine B.J.ext (fun t h1 h2 => ?_) hqJ
          show ((q t).1, π₂ (q t).2) = (π₁ (p₁' t), π₂ (q t).2)
          rw [hk t h1 h2]
      refine ⟨p₁' b, ?_, hk b hab (le_refl b)⟩
      have := Run.seg hab hjoint
      simpa [e₁] using this
  | @ev a X Y h =>
      intro x₁' hx' hπ
      obtain ⟨⟨hcase, hX, hY⟩, hκX, hκY⟩ := h
      rcases hcase with ⟨⟨x, y, hE, hx, hy⟩, h2⟩ | ⟨hE, h2⟩
      · obtain ⟨y₁', hE', hy'⟩ := he₁ hE hx' (hπ.trans hx.symm)
        have hy1 : π₁ y₁' = Y.1 := hy'.trans hy
        have c1 : C (π₁ x₁') (π₂ X.2) := by rw [hπ]; exact hX.2.2
        have c2 : C (π₁ y₁') (π₂ X.2) := by rw [hy1, ← h2]; exact hY.2.2
        have k1 : B.κ (π₁ x₁', π₂ X.2) := by rw [hπ]; exact hκX
        have k2 : B.κ (π₁ y₁', π₂ X.2) := by rw [hy1, ← h2]; exact hκY
        have hev : (ctxC D₁ D₂ π₁ π₂ C B).E (x₁', X.2) (y₁', X.2) :=
          ⟨⟨Or.inl ⟨hE', rfl⟩, ⟨hx', hX.2.1, c1⟩, ⟨(D₁.ev_valid hE').2, hX.2.1, c2⟩⟩, k1, k2⟩
        refine ⟨y₁', ?_, hy1⟩
        rw [h2]
        exact Run.ev hev
      · have c1 : C (π₁ x₁') (π₂ X.2) := by rw [hπ]; exact hX.2.2
        have c2 : C (π₁ x₁') (π₂ Y.2) := by rw [hπ, ← h2]; exact hY.2.2
        have k1 : B.κ (π₁ x₁', π₂ X.2) := by rw [hπ]; exact hκX
        have k2 : B.κ (π₁ x₁', π₂ Y.2) := by rw [hπ, ← h2]; exact hκY
        exact ⟨x₁', Run.ev ⟨⟨Or.inr ⟨hE, rfl⟩, ⟨hx', hX.2.1, c1⟩, ⟨hx', hY.2.1, c2⟩⟩, k1, k2⟩,
          hπ.trans h2.symm⟩
  | @seq a b c X M Y r₁ r₂ ih₁ ih₂ =>
      intro x₁' hx' hπ
      obtain ⟨m₁, rm, hm⟩ := ih₁ x₁' hx' hπ
      obtain ⟨y₁', ry, hy⟩ := ih₂ m₁ (Run.valid rm).2.1.1 hm
      exact ⟨y₁', Run.seq rm ry, hy⟩

/-- **Exact replacement inside every boundary-reading context.** -/
theorem pRunC_iff (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) (B : BCtx K₁ K₂) (a c : ℝ) (X Y : K₁ × V₂) :
    (∃ x₁ y₁ : V₁, π₁ x₁ = X.1 ∧ π₁ y₁ = Y.1 ∧ Run (ctxC D₁ D₂ π₁ π₂ C B) a c (x₁, X.2) (y₁, Y.2)) ↔
      Run (ctxA D₁ D₂ π₁ π₂ C hs₁ B) a c X Y := by
  constructor
  · rintro ⟨x₁, y₁, hx, hy, r⟩
    have := pairRC_sound (D₂ := D₂) (π₂ := π₂) (C := C) hs₁ B r
    rw [hx, hy] at this
    exact this
  · intro r
    obtain ⟨x₁, hx₁, hk⟩ := (Run.valid r).1.1.1
    obtain ⟨y₁, ry, hy⟩ := pairRC_lift hs₁ he₁ B r x₁ hx₁ hk
    exact ⟨x₁, y₁, hk, hy, ry⟩

/-- **Cascade's formed-relative interface for the joint keyed trace.** -/
theorem pair_backAtTargets (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) (hs₂ : SegFit D₂ π₂) (he₂ : EvFit D₂ π₂) :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary (pairKey π₁ π₂))
      (RunRel (pairDyn D₁ D₂ π₁ π₂ C)) :=
  driven_backAtTargets (segFit_pair hs₁ hs₂) (evFit_pair he₁ he₂)

end Ctx

/-! ## Realizations along maps; regrouping at the realization level -/

/-- A supplied piece relabelled along a map of retained values. -/
def KPiece.map {K K' : Type} (g : K → K') : KPiece ℝ K → KPiece ℝ K'
  | KPiece.seg a b q => KPiece.seg a b (fun t => g (q t))
  | KPiece.evt a k l => KPiece.evt a (g k) (g l)

/-- **Realizations transport along maps** of presents and retained values that respect segments, events, formation
and the retained value. -/
theorem realizes_map {V W K K' : Type} {D : Dyn ℝ V} {D' : Dyn ℝ W} {π : V → K} {π' : W → K'} (f : V → W)
    (g : K → K') (hπ : ∀ v, π' (f v) = g (π v))
    (hL : ∀ {a b : ℝ} {p : ℝ → V}, D.L.Adm a b p → D'.L.Adm a b (fun t => f (p t)))
    (hE : ∀ {x y : V}, D.E x y → D'.E (f x) (f y)) (hΦ : ∀ {x : V}, D.Φ x → D'.Φ (f x)) :
    ∀ (ms : List (KPiece ℝ K)) (x y : V), Realizes D π ms x y →
      Realizes D' π' (ms.map (KPiece.map g)) (f x) (f y)
  | [], x, y, h => by
      obtain ⟨rfl, hx⟩ := h
      exact ⟨rfl, hΦ hx⟩
  | KPiece.seg a b q :: ms, x, y, h => by
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
      refine ⟨fun t => f (p t), hab, hL hp, by show f (p a) = f x; rw [hpa], fun t h1 h2 => ?_,
        realizes_map f g hπ hL hE hΦ ms (p b) y hR⟩
      have e : π (p t) = q t := hag t h1 h2
      show π' (f (p t)) = g (q t)
      rw [hπ, e]
  | KPiece.evt a k l :: ms, x, y, h => by
      obtain ⟨z, hE', hk, hl, hR⟩ := h
      exact ⟨f z, hE hE', by rw [hπ, hk], by rw [hπ, hl], realizes_map f g hπ hL hE hΦ ms z y hR⟩

section Regroup

variable {V₁ V₂ V₃ K₁ K₂ K₃ : Type} (D₁ : Dyn ℝ V₁) (D₂ : Dyn ℝ V₂) (D₃ : Dyn ℝ V₃)
  (π₁ : V₁ → K₁) (π₂ : V₂ → K₂) (π₃ : V₃ → K₃) (C₃ : K₁ → K₂ → K₃ → Prop)

/-- The key map between the parenthesizations. -/
def assocK (k : (K₁ × K₂) × K₃) : K₁ × (K₂ × K₃) := (k.1.1, (k.1.2, k.2))

def unassocK (k : K₁ × (K₂ × K₃)) : (K₁ × K₂) × K₃ := ((k.1, k.2.1), k.2.2)

/-- **Regrouping at the realization level**: the realizations of supplied pieces of `(1 2) 3` are those of `1 (2 3)`
through `assoc3` and `assocK` (both directions). -/
theorem regroup_realizes {ms : List (KPiece ℝ ((K₁ × K₂) × K₃))} {x y : (V₁ × V₂) × V₃}
    (h : Realizes (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (pairKey (pairKey π₁ π₂) π₃) ms x y) :
    Realizes (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (pairKey π₁ (pairKey π₂ π₃)) (ms.map (KPiece.map assocK))
      (assoc3 x) (assoc3 y) :=
  realizes_map (D := left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (D' := right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃)
    (π := pairKey (pairKey π₁ π₂) π₃) (π' := pairKey π₁ (pairKey π₂ π₃)) assoc3 assocK (fun _ => rfl) (fun hp => left_to_right_L D₁ D₂ D₃ π₁ π₂ π₃ C₃ hp)
    (fun h => left_to_right_E D₁ D₂ D₃ π₁ π₂ π₃ C₃ h)
    (fun {x} hx => (regroup_Φ_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ x).1 hx) ms x y h

theorem regroup_realizes_back {ms : List (KPiece ℝ (K₁ × (K₂ × K₃)))} {x y : V₁ × (V₂ × V₃)}
    (h : Realizes (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (pairKey π₁ (pairKey π₂ π₃)) ms x y) :
    Realizes (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (pairKey (pairKey π₁ π₂) π₃) (ms.map (KPiece.map unassocK))
      (unassoc3 x) (unassoc3 y) :=
  realizes_map (D := right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (D' := left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃)
    (π := pairKey π₁ (pairKey π₂ π₃)) (π' := pairKey (pairKey π₁ π₂) π₃) unassoc3 unassocK (fun _ => rfl) (fun hp => right_to_left_L D₁ D₂ D₃ π₁ π₂ π₃ C₃ hp)
    (fun h => right_to_left_E D₁ D₂ D₃ π₁ π₂ π₃ C₃ h)
    (fun {x} hx => (regroup_Φ_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ (unassoc3 x)).2 hx) ms x y h

theorem jcompat_true {K₁ K₂ : Type} : ∀ m : List (KPiece ℝ (K₁ × K₂)), JCompat (fun _ _ => True) m
  | [] => trivial
  | KPiece.seg _ _ _ :: m => ⟨fun _ _ _ => trivial, jcompat_true m⟩
  | KPiece.evt _ _ _ :: m => ⟨trivial, trivial, jcompat_true m⟩

variable {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type} {A₁ : RMoore X₁ Y₁} {A₂ : RMoore X₂ Y₂} {A₃ : RMoore X₃ Y₃}
  {D₁ D₂ D₃ π₁ π₂ π₃ C₃}

/-- **A three-component joint history.**  Three admissible scheduled component histories over the same span, with
supplied alignments — `1` with `2` (no constraint of its own), then `(1 2)` with `3` under the FULL ternary
compatibility `C₃` — are realized from a formed compatible triple start as ONE realization and one run of `(1 2) 3`,
and (regrouped) of `1 (2 3)`; each component's word is realized. -/
theorem triple_of_hists (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂) (P₃ : Plan A₃ D₃ π₃)
    (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) (hs₂ : SegFit D₂ π₂) (he₂ : EvFit D₂ π₂)
    (hs₃ : SegFit D₃ π₃) (he₃ : EvFit D₃ π₃)
    {r₁ : List (X₁ × A₁.S)} {r₂ : List (X₂ × A₂.S)} {r₃ : List (X₃ × A₃.S)} {ds₁ ds₂ ds₃ : List ℝ} {t : ℝ}
    {s₁ : A₁.S} {s₂ : A₂.S} {s₃ : A₃.S} (hh₁ : Hist A₁ s₁ r₁) (hh₂ : Hist A₂ s₂ r₂) (hh₃ : Hist A₃ s₃ r₃)
    (hsch₁ : Sched P₁ t s₁ r₁ ds₁) (hsch₂ : Sched P₂ t s₂ r₂ ds₂) (hsch₃ : Sched P₃ t s₃ r₃ ds₃)
    (hspan₂ : ds₁.sum = ds₂.sum) (hspan₃ : ds₁.sum = ds₃.sum)
    {m₁₂ : List (KPiece ℝ (K₁ × K₂))} {m : List (KPiece ℝ ((K₁ × K₂) × K₃))}
    (hal₁₂ : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m₁₂)
    (hal : Align (P₁.enc s₁, P₂.enc s₂) (P₃.enc s₃) (P₁.enc (endOf s₁ r₁), P₂.enc (endOf s₂ r₂))
      (P₃.enc (endOf s₃ r₃)) m₁₂ (flat P₃ t s₃ r₃ ds₃) m)
    (hc : JCompat (fun k k₃ => C₃ k.1 k.2 k₃) m) (x : (V₁ × V₂) × V₃)
    (hx : (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃).Φ x) (hk₁ : π₁ x.1.1 = P₁.enc s₁) (hk₂ : π₂ x.1.2 = P₂.enc s₂)
    (hk₃ : π₃ x.2 = P₃.enc s₃) :
    ∃ y : (V₁ × V₂) × V₃, TReal P₁ t s₁ r₁ ds₁ x.1.1 y.1.1 ∧ TReal P₂ t s₂ r₂ ds₂ x.1.2 y.1.2 ∧
      TReal P₃ t s₃ r₃ ds₃ x.2 y.2 ∧
      Realizes (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) (pairKey (pairKey π₁ π₂) π₃) m x y ∧
      Run (left3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) t (t + ds₁.sum) x y ∧
      Run (right3 D₁ D₂ D₃ π₁ π₂ π₃ C₃) t (t + ds₁.sum) (assoc3 x) (assoc3 y) := by
  obtain ⟨y₁, t₁⟩ := treal_of_hist P₁ hs₁ he₁ r₁ ds₁ t s₁ hh₁ hsch₁ x.1.1 hx.1.1 hk₁
  obtain ⟨y₂, t₂⟩ := treal_of_hist P₂ hs₂ he₂ r₂ ds₂ t s₂ hh₂ hsch₂ x.1.2 hx.1.2.1 hk₂
  obtain ⟨y₃, t₃⟩ := treal_of_hist P₃ hs₃ he₃ r₃ ds₃ t s₃ hh₃ hsch₃ x.2 hx.2.1 hk₃
  have h12 : Realizes (pairDyn D₁ D₂ π₁ π₂ (fun _ _ => True)) (pairKey π₁ π₂) m₁₂ x.1 (y₁, y₂) :=
    pair_assemble hal₁₂ (jcompat_true m₁₂) (TReal.realizes_flat P₁ t₁) (TReal.realizes_flat P₂ t₂) hk₁ hk₂
      trivial
  have hC : C₃ (P₁.enc s₁) (P₂.enc s₂) (P₃.enc s₃) := by rw [← hk₁, ← hk₂, ← hk₃]; exact hx.2.2
  have hJ := pair_assemble (D₁ := pairDyn D₁ D₂ π₁ π₂ (fun _ _ => True)) (π₁ := pairKey π₁ π₂)
    (C := fun k k₃ => C₃ k.1 k.2 k₃) hal hc h12 (TReal.realizes_flat P₃ t₃)
    (show pairKey π₁ π₂ x.1 = (P₁.enc s₁, P₂.enc s₂) from Prod.ext hk₁ hk₂) hk₃ hC
  have hch12 : KChain t m₁₂ (t + ds₁.sum) :=
    align_chain hal₁₂ (flat_chain P₁ hsch₁) (by rw [hspan₂]; exact flat_chain P₂ hsch₂)
  have hch : KChain t m (t + ds₁.sum) := align_chain hal hch12 (by rw [hspan₃]; exact flat_chain P₃ hsch₃)
  have hr := realizes_run m t (t + ds₁.sum) x ((y₁, y₂), y₃) hch hJ
  exact ⟨((y₁, y₂), y₃), t₁, t₂, t₃, hJ, hr, (regroup_run_iff D₁ D₂ D₃ π₁ π₂ π₃ C₃ _ _).1 hr⟩

end Regroup

end

end ASIMath.TimedInput
