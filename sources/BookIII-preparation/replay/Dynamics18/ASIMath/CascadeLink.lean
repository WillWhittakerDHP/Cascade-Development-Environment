import Cascade
import ASIMath.Assembly
import ASIMath.Interface

/-!
# ASIMath.CascadeLink — the abstract assembly account *is* Cascade's keyed reconstruction

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Imports the read-only reference `Cascade` (3.0.0) and states exact correspondences; nothing in Cascade
is modified.

* `mixingClosed_iff_keyedMixingClosed`: `ASIMath.MixingClosed` is, definitionally, Cascade's
  `Cascade.Reconstruction.KeyedMixingClosed` with occurrences = presents of the larger account and
  the boundary key `b₁ ∘ π₁`.
* `keyedNoSpurious_of_reconstructs`: a reconstruction (shared-witness) property of matching
  readings gives Cascade's `KeyedNoSpurious` at the boundary key, hence Cascade's unkeyed
  `NoSpurious`.
* `reconstructs_of_keyedMixingClosed`: with reads matching and BOTH readings onto, Cascade's keyed
  mixing closure gives reconstruction (the forward direction is `keyedNoSpurious_of_reconstructs`).
(Boundary-answerable queries and `Determines`/`HasAnswerKey` are linked in `ASIInterp.Link`.)
-/

set_option autoImplicit false

namespace ASIMath

universe u v w x

section Link
variable {Wh : Type x} {X₁ : Type u} {X₂ : Type v} {K : Type w}

/-- Definitional identity with Cascade's keyed mixing closure. -/
theorem mixingClosed_iff_keyedMixingClosed (key : Wh → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) :
    MixingClosed key π₁ π₂ ↔ Cascade.Reconstruction.KeyedMixingClosed key π₁ π₂ := Iff.rfl

/-- Reconstruction gives Cascade's keyed no-spurious-rejoin property at the boundary key. -/
theorem keyedNoSpurious_of_reconstructs {b₁ : X₁ → K} {b₂ : X₂ → K} {π₁ : Wh → X₁} {π₂ : Wh → X₂}
    (hm : ReadsMatch b₁ b₂ π₁ π₂) (hr : Reconstructs b₁ b₂ π₁ π₂) :
    Cascade.Reconstruction.KeyedNoSpurious (fun w => b₁ (π₁ w)) π₁ π₂ :=
  (Cascade.Reconstruction.keyedNoSpurious_iff_keyedMixingClosed _ _ _).2
    (mixingClosed_of_reconstructs hm hr)

/-- ... and Cascade's unkeyed `NoSpurious` as well. -/
theorem noSpurious_of_reconstructs {b₁ : X₁ → K} {b₂ : X₂ → K} {π₁ : Wh → X₁} {π₂ : Wh → X₂}
    (hm : ReadsMatch b₁ b₂ π₁ π₂) (hr : Reconstructs b₁ b₂ π₁ π₂) :
    Cascade.Reconstruction.NoSpurious (fun w => b₁ (π₁ w)) π₁ π₂ :=
  Cascade.Reconstruction.noSpurious_of_keyedNoSpurious _ _ _ (keyedNoSpurious_of_reconstructs hm hr)

/-- The converse direction (needs the readings to be onto, as in `reconstructs_iff_mixingClosed`):
Cascade's keyed mixing closure gives reconstruction. -/
theorem reconstructs_of_keyedMixingClosed {b₁ : X₁ → K} {b₂ : X₂ → K} {π₁ : Wh → X₁} {π₂ : Wh → X₂}
    (hm : ReadsMatch b₁ b₂ π₁ π₂)
    (h₁ : ∀ x₁, ∃ w, π₁ w = x₁) (h₂ : ∀ x₂, ∃ w, π₂ w = x₂)
    (hk : Cascade.Reconstruction.KeyedMixingClosed (fun w => b₁ (π₁ w)) π₁ π₂) :
    Reconstructs b₁ b₂ π₁ π₂ := by
  exact reconstructs_of_mixingClosed hm h₁ h₂ hk

end Link

/-! ## Hiding and temporal interfaces in Cascade's vocabulary

* `img_iff_hide`: the static boundary image `Img` *is* the image `b '' Set.univ` of the family of all
  presents (V2 `Grain.Hide b (fun _ => True)`, replaced in Cascade 3.0.0 by the mathlib image), so Cascade's verdict-preservation theorems for images are the Boolean
  consequences of equal images at one instant — and no more.
* `bRun_iff_push`: the boundary run relation is the pushforward `Relation.Map (RunRel D) tb tb` of
  the run relation on timed presents `T × V` along the timed boundary `tb : (t, x) ↦ (t, b x)` (V2
  `Coarsening.Push tb (RunRel D)`).
* `contSufficientAll_iff_back`: the **unrestricted** `ContSufficientAll` (formed or not) is exactly
  Cascade's `Coarsening.StepsLift` (V2 `Back`; zig-zag / bounded-morphism condition) for that map.
  The working **formed-relative** `ContSufficient` is a different, weaker condition: it is Cascade's
  `RestrictedStepsLift.StepsLiftAtTargets` (V2 `RestrictedBack.BackAtTargets`) (`ASIMath.contSufficient_iff_backAtTargets`, in `ASIMath.Formed`);
  the two agree exactly when every present is formed (`contSufficientAll_iff_contSufficient_of_total`).
* `routeLifting_of_contSufficient`: with the boundary onto at every time, `ContSufficientAll`
  (that is `StepsLift`) gives Cascade's `RoutesLift` (V2 `RouteLifting`): every chain of boundary-level run steps is the image
  of one chain of actual runs through shared intermediate presents (the shared-witness property over
  time).  Without `StepsLift` this fails (`ASIMath.not_bRun_comp`).  The formed-relative analogues are
  `ASIMath.routeLifting_of_contSufficient_surj` and the anchored form
  `ASIMath.contSufficient_iff_anchoredLifting`.
-/

section Temporal
variable {T : Type u} {V : Type u} {K : Type u} [LE T] [Std.IsLinearOrder T]

/-- `Img b` is the image `b '' Set.univ` (V2 `Cascade.Grain.Hide b (fun _ => True)`). -/
theorem img_iff_hide {X : Type u} (b : X → K) (k : K) :
    Img b k ↔ k ∈ b '' Set.univ :=
  ⟨fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩

/-- The run relation on timed presents. -/
def RunRel (D : Dyn T V) (p p' : T × V) : Prop := Run D p.1 p'.1 p.2 p'.2

/-- The timed boundary map. -/
def timedBoundary (b : V → K) (p : T × V) : T × K := (p.1, b p.2)

/-- The boundary run relation is the pushforward `Relation.Map` of the run relation along the timed
boundary (at the pairs `((a,k),(c,l))`). -/
theorem bRun_iff_push (D : Dyn T V) (b : V → K) (a c : T) (k l : K) :
    BRun D b a c k l ↔
      Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b) (a, k) (c, l) := by
  constructor
  · rintro ⟨x, y, hx, hy, r⟩
    refine ⟨(a, x), (c, y), r, ?_, ?_⟩
    · simp [timedBoundary, hx]
    · simp [timedBoundary, hy]
  · rintro ⟨⟨a', x⟩, ⟨c', y⟩, r, h1, h2⟩
    simp only [timedBoundary, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, hx⟩ := h1
    obtain ⟨rfl, hy⟩ := h2
    exact ⟨x, y, hx, hy, r⟩

/-- **The unrestricted continuation-sufficient boundary is exactly Cascade's `StepsLift` condition** for the
timed boundary map on `T × V` (all presents, formed or not).  For the formed-relative
`ContSufficient` this is one direction only (`ContSufficientAll.toSufficient`), and the two agree when
every present is formed (`contSufficientAll_iff_contSufficient_of_total`). -/
theorem contSufficientAll_iff_back (D : Dyn T V) (b : V → K) :
    ContSufficientAll D b ↔
      Cascade.Coarsening.StepsLift (timedBoundary b) (RunRel D) := by
  constructor
  · intro h
    rintro ⟨a, x⟩ ⟨c, k'⟩ hp
    obtain ⟨⟨a₀, x₀⟩, ⟨c₀, y₀⟩, r, h1, h2⟩ := hp
    simp only [timedBoundary, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, hx⟩ := h1
    obtain ⟨rfl, hk⟩ := h2
    obtain ⟨y, ry, hy⟩ := h a₀ c₀ x₀ x y₀ hx r
    exact ⟨(c₀, y), ry, by simp [timedBoundary, hy, hk]⟩
  · intro h a c x x' y hb r
    have hp : Relation.Map (RunRel D) (timedBoundary b) (timedBoundary b) (timedBoundary b (a, x'))
        (c, b y) := ⟨(a, x), (c, y), r, by simp [timedBoundary, hb], rfl⟩
    obtain ⟨⟨c', y'⟩, ry, ey⟩ := h (a, x') (c, b y) hp
    simp only [timedBoundary, Prod.mk.injEq] at ey
    obtain ⟨rfl, hy⟩ := ey
    exact ⟨y', ry, hy⟩

/-- **Route lifting over time.**  If the boundary is (unrestrictedly) continuation-sufficient and onto the boundary
values at every time, every route of boundary-level run steps lifts to a route of actual runs,
consecutive runs sharing their intermediate presents. -/
theorem routeLifting_of_contSufficient (D : Dyn T V) (b : V → K) (hs : ContSufficientAll D b)
    (hsurj : ∀ (t : T) (k : K), ∃ x, b x = k) :
    Cascade.Coarsening.RoutesLift (timedBoundary b) (RunRel D) := by
  apply Cascade.Coarsening.routesLift_of_stepsLift_of_surj ((contSufficientAll_iff_back D b).1 hs)
  rintro ⟨t, k⟩
  obtain ⟨x, hx⟩ := hsurj t k
  exact ⟨(t, x), by simp [timedBoundary, hx]⟩

/-- When every present is formed the two notions coincide. -/
theorem contSufficientAll_iff_contSufficient_of_total (D : Dyn T V) (b : V → K)
    (h : ∀ x, D.Φ x) : ContSufficientAll D b ↔ ContSufficient D b :=
  ⟨ContSufficientAll.toSufficient, fun hs a c x x' y hb r => hs a c x x' y (h x') hb r⟩

end Temporal

end ASIMath
