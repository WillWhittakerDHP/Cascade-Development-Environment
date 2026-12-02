import ASIMath.ChannelFit
import ASIMath.ChannelSeg
import ASIMath.Corridor
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# ASIMath.Feedback — a response-sensitive connection: an external drive that reads the shared response

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-07 construction.  Real numbers via Mathlib (pinned `v4.35.0`); generic over a functional organized
whole (`ASIMath.Functional`) whose exogenous reference and shared assignment are real (through equivalences);
no physics.

## The question

`ASIMath.ChannelFit` fixes the inner reference `x` as the exogenous profile: the retained trace is
`(organization, x)`, installed data and the shared assignment `σ` are forgotten, and the context reads `x`
only.  An environment that reads the *response* (the shared assignment) and thereby constrains which
reference is possible cannot be fitted that way: two inner realizations with the same `(organization, x)` and
different `σ` are the same retained value but different to a `σ`-reading law (`bearing_old_interface_insufficient`
in the interpretations).

## The connection (a restricted family, supplied)

An outer participant has its own state `u` (the **drive**: genuinely exogenous, supplied as a profile).
The connection is the affine negative-feedback relation

    ex x + h · es σ = u        (h > 0 the feedback gain)

so the inner reference `x` is **endogenous**: it is `u − hσ`, and `σ` is jointly determined with it.  What is
held fixed along a fitted realization is the outer drive profile (together with the organization); what is
member-carried is the installed data; what is jointly determined is `(x, σ)` and the member responses; what is
installed by the surroundings is `h` and the admissible drive set `Dr`.

## What is proved (all generic)

* `feed_solve`, `feed_unique`, `feed_lip_rate` (**the derived joint solver**): given the pooled response
  (slope `≥ m`), a monotone `Λ`-Lipschitz target and a drive in the admissible set, the coupled pooled equation
  `pool s = tgt (u − h s)` has a solution with `s ≥ s₀` and `h s ≤ u` (intermediate value theorem on
  `pool s − tgt (u − h s)`, which again has slope `≥ m` because the target is monotone), it is unique, and
  `m |s − s'| ≤ Λ |u − u'|` (so a drive-drift bound `ρu` with `Λ ρu ≤ m ρσ` gives the rate bound `ρσ`).  The
  coupled equation is *not* assumed solvable: its solvability is derived from the member-level pooled data,
  the monotone target and the bracket hypotheses of `ConnFits`.
* `ConnFits`: the per-bearer compatibility structure of the coupled problem (the `Fits` structure of
  `ChannelFit` plus: target monotone, and a bracket for the drive set `Dr`).
* `ConnFits.exists_chan`, `ConnFits.chan_unique`: the connected channel (`x`, `σ`) of a bearer in the class
  at a drive of `Dr` exists and is unique.
* `exists_conn_seg`, `conn_unique`: a joint history with a prescribed drive profile exists (and its
  endogenous reference and shared assignment are derived with the rate bound derived) and is determined by
  bearer and drive.
* `connDyn`, `CEvent`: the connected dynamics.  Its segments are those of `orgDyn`; its event keeps the
  **drive** (not the inner reference) and re-establishes `(x, σ)` by formation, so the inner reference can
  jump across an event while the outer drive does not.
* `connSegFit` (**profile-preserving fitting in the connection class**): in the class `κ`-with-`Dr` and a
  context whose law reads only the drive trace, every segment and every formed start of the class with the
  same retained value `(organization, drive)` admit a segment with the same drive profile.  Different
  installed data give different `x` and `σ` and the same retained profile.
* `connEvFit` (optional member, `Opt3Spec`): the corresponding event fitting, with an explicit admission
  datum `e` and the explicit compatibility `hent` (the admitted bearer must stay in the class).
* (in `FeedbackRun`) `extDyn`, `conn_run_external`: the external participant's own account and the projection of
  every run of the connected context onto it (soundness only: no converse that every external run lifts).

Scope.  The family is: affine negative-feedback coupling, monotone Lipschitz target, class and drive set
supplied and discharged in the interpretations.  Nothing is claimed about positive feedback, nonmonotone
targets, a context that reads `σ` other than through the drive, arbitrary rewiring, or that `ConnFits` is
necessary.  The rate premise `Λ ρu ≤ m ρσ` is a sufficient condition.  *Qualifications of "derived"*: solvability
is derived from the pointwise bracket and slope data of `ConnFits`, which a consumer discharges from its member
laws (the bracket is also necessary for a solution with `0 ≤ ex x` — shown in a reviewer probe, not a theorem of this source — so it is not slack); the rate bound is derived
for the *constructed* histories (the rate law remains an admissibility condition of `connDyn`), and `feed_rate` is not
sharp.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u v

noncomputable section

/-! ## The real core: the coupled pooled equation -/

section Core

variable {pool tgt : ℝ → ℝ} {m Λ h s₀ : ℝ}

theorem lipschitz_continuous (hΛ : 0 ≤ Λ) (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) :
    Continuous tgt := by
  have : LipschitzWith ⟨Λ, hΛ⟩ tgt := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact hL x y)
  exact this.continuous

/-- The coupled balance function at the drive `u`: the pooled response minus the target read at the
endogenous reference `u − h s`. -/
def feedG (pool tgt : ℝ → ℝ) (h u : ℝ) : ℝ → ℝ := fun s => pool s - tgt (u - h * s)

/-- **The coupled balance keeps the pooled slope** when the target is monotone: raising `s` lowers the
endogenous reference `u − h s`, hence the target. -/
theorem feedG_slope (hS : SlopeAgg pool m) (hm : Monotone tgt) (hΛ : 0 ≤ Λ)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h) (u : ℝ) :
    SlopeAgg (feedG pool tgt h u) m where
  pos := hS.pos
  cont := hS.cont.sub ((lipschitz_continuous hΛ hL).comp
    (continuous_const.sub (continuous_const.mul continuous_id)))
  slope := fun s t hst => by
    have h1 := hS.slope s t hst
    have h3 : h * s ≤ h * t := mul_le_mul_of_nonneg_left hst hh.le
    have h2 : tgt (u - h * t) ≤ tgt (u - h * s) := hm (by linarith)
    simp only [feedG]
    linarith

/-- **Existence of the connected solution** (intermediate value theorem on the coupled balance): for a drive
whose bracket conditions hold there is `s ≥ s₀` with `h s ≤ u` and `pool s = tgt (u − h s)`. -/
theorem feed_solve (hS : SlopeAgg pool m) (hm : Monotone tgt) (hΛ : 0 ≤ Λ)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h)
    (hC : ∀ y, 0 ≤ y → pool s₀ ≤ tgt y) {u : ℝ} (hu1 : h * s₀ ≤ u) (hu2 : tgt 0 ≤ pool (u / h)) :
    ∃ s, s₀ ≤ s ∧ h * s ≤ u ∧ pool s = tgt (u - h * s) := by
  have hG := feedG_slope hS hm hΛ hL hh u
  have h0 : feedG pool tgt h u s₀ ≤ 0 := by
    have := hC (u - h * s₀) (by linarith)
    simp only [feedG]
    linarith
  obtain ⟨s, hs0, hs⟩ := hG.exists_solve (s₀ := s₀) (y := 0) h0
  simp only [feedG] at hs
  have hup : s ≤ u / h := by
    by_contra hlt
    push_neg at hlt
    have h4 := mul_lt_mul_of_pos_left hlt hh
    rw [mul_div_cancel₀ _ hh.ne'] at h4
    have h1 : tgt (u - h * s) ≤ tgt 0 := hm (by linarith)
    have h2 : pool (u / h) < pool s := hS.strictMono hlt
    linarith
  refine ⟨s, hs0, ?_, by linarith⟩
  have := (le_div_iff₀ hh).1 hup
  linarith

/-- **Uniqueness of the connected solution.** -/
theorem feed_unique (hS : SlopeAgg pool m) (hm : Monotone tgt) (hΛ : 0 ≤ Λ)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h) {u s s' : ℝ}
    (hs : pool s = tgt (u - h * s)) (hs' : pool s' = tgt (u - h * s')) : s = s' :=
  (feedG_slope hS hm hΛ hL hh u).unique (s := s) (t := s') (by simp only [feedG]; linarith)

/-- **Lipschitz dependence of the connected solution on the drive**: `m |s − s'| ≤ Λ |u − u'|`. -/
theorem feed_rate (hS : SlopeAgg pool m) (hm : Monotone tgt)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h) {u u' s s' : ℝ}
    (hs : pool s = tgt (u - h * s)) (hs' : pool s' = tgt (u' - h * s')) :
    m * |s - s'| ≤ Λ * |u - u'| := by
  rcases le_total s s' with hle | hle
  · have h1 := hS.slope s s' hle
    have h3 : h * s ≤ h * s' := mul_le_mul_of_nonneg_left hle hh.le
    have h2 : tgt (u' - h * s') ≤ tgt (u' - h * s) := hm (by linarith)
    have h5 := hL (u' - h * s) (u - h * s)
    have h4 : (u' - h * s) - (u - h * s) = u' - u := by ring
    rw [h4, abs_sub_comm u' u] at h5
    have h6 := le_abs_self (tgt (u' - h * s) - tgt (u - h * s))
    rw [abs_of_nonpos (by linarith : s - s' ≤ 0)]
    nlinarith
  · have h1 := hS.slope s' s hle
    have h3 : h * s' ≤ h * s := mul_le_mul_of_nonneg_left hle hh.le
    have h2 : tgt (u - h * s) ≤ tgt (u - h * s') := hm (by linarith)
    have h5 := hL (u - h * s') (u' - h * s')
    have h4 : (u - h * s') - (u' - h * s') = u - u' := by ring
    rw [h4] at h5
    have h6 := le_abs_self (tgt (u - h * s') - tgt (u' - h * s'))
    rw [abs_of_nonneg (by linarith : 0 ≤ s - s')]
    nlinarith

/-- **A drive-drift bound becomes a shared-assignment drift bound.** -/
theorem feed_lip_rate (hS : SlopeAgg pool m) (hm : Monotone tgt) (hΛ : 0 ≤ Λ)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h) {u u' s s' ρ ρσ d : ℝ}
    (hs : pool s = tgt (u - h * s)) (hs' : pool s' = tgt (u' - h * s'))
    (hρ : Λ * ρ ≤ m * ρσ) (hd : 0 ≤ d) (hu : |u - u'| ≤ ρ * d) : |s - s'| ≤ ρσ * d := by
  have h1 := feed_rate hS hm hL hh hs hs'
  have h2 : Λ * |u - u'| ≤ Λ * (ρ * d) := mul_le_mul_of_nonneg_left hu hΛ
  have h3 : Λ * (ρ * d) ≤ m * ρσ * d := by
    have := mul_le_mul_of_nonneg_right hρ hd
    linarith
  have h4 : m * |s - s'| ≤ m * (ρσ * d) := by nlinarith
  exact le_of_mul_le_mul_left h4 hS.pos

end Core

/-! ## The drive readout and the compatibility structure -/

/-- **The external drive read from a present**: `ex x + h · es σ` — the reference plus the feedback gain times
the shared assignment.  The connection says this is the exogenous quantity of the surroundings. -/
def driveOf {W : OWhole} (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) (h : ℝ) (p : OPres W) : ℝ :=
  ex p.x + h * es p.σ

/-- At gain zero the drive readout is the reference readout `ex ∘ x`: the response `σ` is not read. -/
theorem driveOf_zero {W : OWhole} (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) (p : OPres W) :
    driveOf ex es 0 p = ex p.x := by
  simp [driveOf]

/-- **The reference account's event is the driver-preserving event at gain zero**: `OEvent` keeps the inner
reference, `CEvent (driveOf · · 0)` keeps `ex x + 0 · es σ = ex x`.  (This is a statement about readouts and
events; it does not claim `ConnFits` at `h = 0`, whose solver divides by `h`.) -/
theorem cevent_driveOf_zero_iff {W : OWhole} (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) (al : Allowed W)
    (p q : OPres W) : CEvent al (driveOf ex es 0) p q ↔ OEvent al p q := by
  have e : driveOf ex es 0 = fun r : OPres W => ex r.x := funext (driveOf_zero ex es)
  rw [e]
  exact (oevent_iff_cevent (ex := ex) al p q).symm

namespace Functional

variable {W : OWhole} (F : Functional W)

/-- **The per-bearer compatibility structure of the coupled problem.**  For every bearer of the class `κ`
the channel condition is the pooled equation `pool σ = tgt x` (as in `Fits`) with, in addition, a *monotone*
target and a bracket for the admissible drive set `Dr`: `h s₀ ≤ u` and `tgt 0 ≤ pool (u / h)`.  The bracket
is what makes the endogenous reference `u − h σ` stay in the domain `0 ≤ ex x`. -/
def ConnFits (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) (κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop)
    (h m Λ : ℝ) (Dr : ℝ → Prop) : Prop :=
  ∀ b : (Σ G : W.O, Asg W.St (W.mem G)), κ b → ∃ (pool tgt : ℝ → ℝ) (s₀ : ℝ),
    SlopeAgg pool m ∧ (∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) ∧ Monotone tgt ∧
    (∀ x σ, F.ChanOk b.1 b.2 ⟨x, σ⟩ → 0 ≤ ex x ∧ pool (es σ) = tgt (ex x)) ∧
    (∀ x σ, 0 ≤ ex x → s₀ ≤ es σ → pool (es σ) = tgt (ex x) → F.ChanOk b.1 b.2 ⟨x, σ⟩) ∧
    (∀ y, 0 ≤ y → pool s₀ ≤ tgt y) ∧
    (∀ d, Dr d → h * s₀ ≤ d ∧ tgt 0 ≤ pool (d / h))

variable {F}
variable {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ} {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop}
  {h m Λ : ℝ} {Dr : ℝ → Prop}

/-- **Existence of the connected channel**: a bearer of the class at a drive of `Dr` has a channel `(x, σ)`
that is formed against its installed data and satisfies the connection `ex x + h es σ = u`. -/
theorem ConnFits.exists_chan (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h)
    {b : Σ G : W.O, Asg W.St (W.mem G)} (hκ : κ b) {d : ℝ} (hd : Dr d) :
    ∃ c : OChan W, F.ChanOk b.1 b.2 c ∧ ex c.x + h * es c.σ = d := by
  obtain ⟨pool, tgt, s₀, hS, hL, hm, _, h2, hC, hbr⟩ := hfit b hκ
  obtain ⟨hb1, hb2⟩ := hbr d hd
  obtain ⟨s, hs0, hsu, hs⟩ := feed_solve hS hm hΛ hL hh hC hb1 hb2
  refine ⟨⟨ex.symm (d - h * s), es.symm s⟩, ?_, ?_⟩
  · refine h2 _ _ ?_ ?_ ?_
    · simpa only [Equiv.apply_symm_apply] using (by linarith : 0 ≤ d - h * s)
    · simpa only [Equiv.apply_symm_apply] using hs0
    · simpa only [Equiv.apply_symm_apply] using hs
  · simp only [Equiv.apply_symm_apply]
    ring

/-- **Uniqueness of the connected channel**: two channels of a bearer of the class that are formed against its
data and have the same drive are equal. -/
theorem ConnFits.chan_unique (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h)
    {b : Σ G : W.O, Asg W.St (W.mem G)} (hκ : κ b) {c c' : OChan W} (hc : F.ChanOk b.1 b.2 c)
    (hc' : F.ChanOk b.1 b.2 c') (hd : ex c.x + h * es c.σ = ex c'.x + h * es c'.σ) : c = c' := by
  obtain ⟨pool, tgt, s₀, hS, hL, hm, h1, _, _, _⟩ := hfit b hκ
  rcases c with ⟨cx, cσ⟩
  rcases c' with ⟨cx', cσ'⟩
  have e1 := (h1 cx cσ hc).2
  have e2 := (h1 cx' cσ' hc').2
  simp only at hd
  have hx1 : ex cx = (ex cx + h * es cσ) - h * es cσ := by ring
  have hx2 : ex cx' = (ex cx + h * es cσ) - h * es cσ' := by rw [hd]; ring
  have hσ : es cσ = es cσ' := by
    refine feed_unique hS hm hΛ hL hh (u := ex cx + h * es cσ) ?_ ?_
    · rw [← hx1]; exact e1
    · rw [← hx2]; exact e2
  have hσ' : cσ = cσ' := es.injective hσ
  have hx : cx = cx' := by
    apply ex.injective
    rw [hσ] at hd
    linarith
  subst hσ' hx
  rfl

/-- **`ConnFits` refines `Fits`**: the pooled clauses of the coupled structure are exactly those of the
reference structure; the coupled structure adds a monotone target and the drive bracket.  So every bearer
of a connected class is also a bearer of the reference-driven account, where the inner reference `x` (rather than
the drive) is the driver. -/
theorem ConnFits.toFits (hfit : F.ConnFits ex es κ h m Λ Dr) : F.Fits ex es κ m Λ := by
  intro b hκ
  obtain ⟨pool, tgt, s₀, hS, hL, _, h1, h2, hC, _⟩ := hfit b hκ
  exact ⟨pool, tgt, s₀, hS, hL, h1, h2, hC⟩

/-- **The feedback instance of the common realization structure.**  A `ConnFits` structure with a positive
gain is a `Driven` structure for the driver readout `ex x + h es σ`, regularity readout `es σ` and the supplied
drive set `Dr`: at a drive `d ∈ Dr` the formed channel has `σ` the solution of the coupled equation
`pool σ = tgt (d − h σ)` (`feed_solve`, which needs the monotone target and the bracket of `Dr`) and
`ex x = d − h σ`; formed channels are determined by their drive (`ConnFits.chan_unique`); and
`m |Δσ| ≤ Λ |Δd|` (`feed_rate`).  The monotone target, the bracket and `h > 0` are used here and only here;
the reference instance (`Fits.toDriven`) does not use them. -/
theorem ConnFits.toDriven (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) :
    F.Driven (fun c : OChan W => ex c.x + h * es c.σ) (fun c : OChan W => es c.σ) κ Dr m Λ := by
  classical
  intro b hκ
  obtain ⟨pool, tgt, s₀, hS, hL, hm, h1, h2, hC, hbr⟩ := hfit b hκ
  let σr : ℝ → ℝ := fun dv =>
    if hd : Dr dv then
      Classical.choose (feed_solve hS hm hΛ hL hh hC (hbr dv hd).1 (hbr dv hd).2)
    else s₀
  have hσr : ∀ dv, Dr dv → s₀ ≤ σr dv ∧ h * σr dv ≤ dv ∧ pool (σr dv) = tgt (dv - h * σr dv) := by
    intro dv hd
    simp only [σr, dif_pos hd]
    exact Classical.choose_spec (feed_solve hS hm hΛ hL hh hC (hbr dv hd).1 (hbr dv hd).2)
  refine ⟨⟨fun d => ⟨ex.symm (d - h * σr d), es.symm (σr d)⟩, hS.pos, ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    have hs := hσr d hd
    refine h2 _ _ ?_ ?_ ?_
    · simpa only [Equiv.apply_symm_apply] using (by linarith [hs.2.1] : 0 ≤ d - h * σr d)
    · simpa only [Equiv.apply_symm_apply] using hs.1
    · simpa only [Equiv.apply_symm_apply] using hs.2.2
  · intro d _
    simp only [Equiv.apply_symm_apply]
    ring
  · intro c c' hc hc' hd
    exact hfit.chan_unique hΛ hh hκ hc hc' hd
  · intro d d' hd hd'
    have := feed_rate hS hm hL hh (hσr d hd).2.2 (hσr d' hd').2.2
    simp only [Equiv.apply_symm_apply]
    exact this

end Functional

/-! ## Joint segments with a prescribed drive profile -/

namespace Functional

variable {W : OWhole} (F : Functional W)

/-- **A joint history built from member data and a drive profile** — the common `Driven.exists_seg` for the
feedback realizer `ConnFits.toDriven`.  For every bearer of the class and every drive profile with values in
`Dr` and drift at most `ρu` (with `Λ ρu ≤ m ρσ`) there is a segment of the organized dynamics whose drive trace
is the profile.  The inner reference `x = u − hσ` and the shared assignment are derived at each instant and the
rate regularity of `σ` is derived from the realizer's rate bound. -/
theorem exists_conn_seg {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {h m Λ ρσ ρu : ℝ} {Dr : ℝ → Prop}
    (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) (hρ : Λ * ρu ≤ m * ρσ)
    {al : Allowed W}
    (hunit : ∀ (a : ℝ) (p : OPres W), p.Valid →
      (RBoundLaw (fun p : OPres W => es p.σ) ρσ).Adm a a (fun _ => p))
    (b : Σ G : W.O, Asg W.St (W.mem G)) (hκ : κ b) {a c : ℝ} (d : ℝ → ℝ)
    (hDr : ∀ t, a ≤ t → t ≤ c → Dr (d t))
    (hdr : ∀ s t, a ≤ s → s ≤ t → t ≤ c → |d t - d s| ≤ ρu * (t - s)) :
    ∃ p : ℝ → OPres W,
      (orgDyn al (RBoundLaw (fun p : OPres W => es p.σ) ρσ) hunit).L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → (p t).bearer = b ∧ driveOf ex es h (p t) = d t :=
  (hfit.toDriven hΛ hh).exists_seg hΛ hρ (al := al) hunit b hκ d hDr hdr

/-- **Determination by bearer and drive** — the common `Driven.unique` for the feedback realizer: formed
presents of a bearer of the class with the same drive are equal. -/
theorem conn_unique {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {h m Λ : ℝ} {Dr : ℝ → Prop}
    (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) {q q' : OPres W}
    (hq : q.Valid) (hq' : q'.Valid) (hb : q.bearer = q'.bearer) (hκ : κ q.bearer)
    (hd : driveOf ex es h q = driveOf ex es h q') : q = q' :=
  (hfit.toDriven hΛ hh).unique hq hq' hb hκ hd

end Functional

/-! ## The connected dynamics

`CEvent` (the driver-preserving event) and `connDyn` (the segments of `orgDyn` with that event) are defined
once in `ASIMath.Realization`: the reference account's `OEvent` is `CEvent` read at `ex ∘ x`, and this
account's event is `CEvent` read at `driveOf ex es h`.  For gain zero the two readouts coincide
(`driveOf_zero`, `cevent_driveOf_zero_iff`). -/

/-! ## The class, the context and fitting -/

section Fitting

variable {W : OWhole} (F : Functional W)

/-- The point condition of the connected context: the bearer is in the class and the drive is in `Dr`. -/
def connClass (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) (h : ℝ) (κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop)
    (Dr : ℝ → Prop) (p : OPres W) : Prop :=
  κ p.bearer ∧ Dr (driveOf ex es h p)

/-- **Profile-preserving fitting in the connection class.**  In the connected dynamics restricted to the class
(and the drive set) and a context `J` that reads only the retained trace `(organization, drive)`, with the drive
drift bounded by `ρu` and `Λ ρu ≤ m ρσ`: every segment `p` and every formed start `x'` of the class with the
same retained value `(organization, drive)` admit a segment from `x'` with the same drive profile.  The
transferred segment is built from the starting present's own installed data and the drive profile; its inner
reference and shared assignment are derived. -/
theorem connSegFit {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {h m Λ ρσ ρu : ℝ} {Dr : ℝ → Prop}
    (hfit : F.ConnFits ex es κ h m Λ Dr) (hΛ : 0 ≤ Λ) (hh : 0 < h) (hρ : Λ * ρu ≤ m * ρσ)
    {al : Allowed W}
    {hunit : ∀ (a : ℝ) (p : OPres W), p.Valid →
      (RBoundLaw (fun p : OPres W => es p.σ) ρσ).Adm a a (fun _ => p)}
    {J : ILaw ℝ (OPres W)} {hJ}
    (hJ' : ∀ {a c : ℝ} {p p' : ℝ → OPres W},
      Agree a c (fun t => ((p' t).G, driveOf ex es h (p' t))) (fun t => ((p t).G, driveOf ex es h (p t))) →
        J.Adm a c p → J.Adm a c p')
    (hdrift : ∀ {a c : ℝ} {p : ℝ → OPres W}, J.Adm a c p → ∀ s t, a ≤ s → s ≤ t → t ≤ c →
      |driveOf ex es h (p t) - driveOf ex es h (p s)| ≤ ρu * (t - s)) :
    SegFit ((connDyn al (driveOf ex es h) (RBoundLaw (fun p : OPres W => es p.σ) ρσ) hunit).within
      (connClass ex es h κ Dr) J hJ) (fun p : OPres W => (p.G, driveOf ex es h p)) :=
  (hfit.toDriven hΛ hh).segFit (al := al) (hunit := hunit) (K := connClass ex es h κ Dr) hΛ hρ
    (fun p hk => hk.1) (fun p _ hk => hk.2)
    (fun p q hp hq hd => ⟨hq, by have hd' : driveOf ex es h p = driveOf ex es h q := hd; exact hd' ▸ hp.2⟩) (J := J) (hJ := hJ) hJ' hdrift

end Fitting

end

end ASIMath
