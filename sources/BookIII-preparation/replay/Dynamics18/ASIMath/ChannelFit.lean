import ASIMath.Realization

/-!
# ASIMath.ChannelFit — specified-trace fitting for a functional whole with a slope-bounded pooled balance

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-06 construction.  Real numbers via Mathlib (pinned `v4.35.0`); generic over a functional organized
whole (`ASIMath.Functional`) whose exogenous reference and shared assignment are real (through equivalences);
no physics.

## What is proved

`Fits F ex es κ m Λ` is a **per-bearer compatibility structure**: for every bearer (organization and
installed data) in the class `κ`, the channel condition `ChanOk` reduces to a pooled equation
`pool σ = tgt x` on the reals, where the pooled response `pool` has slope at least `m > 0`
(`ASIMath.SlopeAgg`), the target `tgt` is `Λ`-Lipschitz in the reference, and a solution at or above a
floor `s₀` exists for every admissible reference (`pool s₀ ≤ tgt x` for `0 ≤ x`).  The member laws enter
only through `pool`, `tgt`, the floor and the reduction.

`segFit_pooled` (**profile-preserving fitting from member data**): in the dynamics of the organized whole
with regularity `σ` rate-bounded by `ρσ`, restricted to the class `κ` and to a context `J` that reads the
reference trace (with a reference drift bound `ρx`, `Λ ρx ≤ m ρσ`), every segment `p` and every formed
start `x'` of the class with the same retained value `(organization, reference)` admit a segment from `x'`
whose retained trace — the whole organization-and-reference *profile*, changing — equals that of `p`.  The
transferred segment is **built from the starting present's own installed data and the reference
profile**: at each instant the shared assignment is the (unique, by `SlopeAgg.unique`) solution of the
pooled equation (existence by `SlopeAgg.exists_solve`), and its rate regularity is *derived*
(`SlopeAgg.lip_rate'`), not assumed.  Different installed data may give different `σ`; they give the same
retained profile.

## MathDev-08 consolidation

`Fits` is the **reference-driven instance of the common realization structure** of `ASIMath.Realization`:
`Fits.toDriven` constructs, for each bearer of the class, a pointwise realizer whose driver readout is the
inner reference `ex x`, whose admissible driver values are `[0, ∞)` (no bracket, no gain) and whose quantitative
bound is `m |Δσ| ≤ Λ |Δ(ex x)|`, from the pooled data alone.  `segFit_pooled` is then the generic
`Driven.segFit` for that realizer, restated for the retained trace `(organization, x)` (`ex` is injective):
the proof of fitting is not repeated here.  Nothing feedback-specific (monotone target, bracket, positive gain)
is used.

Scope.  `Fits` is a hypothesis discharged in the interpretations from the actual member laws.  The context
hypotheses `hJ'` (trace-reading) and `hdrift` (reference drift) are supplied.  Nothing here covers a
context that reads `σ` or installed data; those are not retained by `π`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

noncomputable section

namespace Functional

variable {W : OWhole} (F : Functional W)

/-- **The per-bearer pooled compatibility structure** (see the module header). -/
def Fits (ex : W.X ≃ ℝ) (es : W.S ≃ ℝ) (κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop) (m Λ : ℝ) : Prop :=
  ∀ b : (Σ G : W.O, Asg W.St (W.mem G)), κ b → ∃ (pool tgt : ℝ → ℝ) (s₀ : ℝ),
    SlopeAgg pool m ∧ (∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) ∧
    (∀ x σ, F.ChanOk b.1 b.2 ⟨x, σ⟩ → 0 ≤ ex x ∧ pool (es σ) = tgt (ex x)) ∧
    (∀ x σ, 0 ≤ ex x → s₀ ≤ es σ → pool (es σ) = tgt (ex x) → F.ChanOk b.1 b.2 ⟨x, σ⟩) ∧
    (∀ y, 0 ≤ y → pool s₀ ≤ tgt y)

/-- **The reference-driven instance of the common realization structure.**  A `Fits` structure is a `Driven`
structure for the driver readout `ex x`, regularity readout `es σ`, driver values `[0, ∞)`: at a driver value
`d ≥ 0` the formed channel of a bearer is the unique solution of the pooled equation `pool σ = tgt d` at or above
the floor (intermediate value theorem, `SlopeAgg.exists_solve`), formed channels are determined by their
reference (`SlopeAgg.unique`), and `m |Δσ| ≤ |Δ tgt| ≤ Λ |Δ d|` (`SlopeAgg.lip`). -/
theorem Fits.toDriven {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {m Λ : ℝ} (hfit : F.Fits ex es κ m Λ) :
    F.Driven (fun c : OChan W => ex c.x) (fun c : OChan W => es c.σ) κ (fun d => 0 ≤ d) m Λ := by
  classical
  intro b hκ
  obtain ⟨pool, tgt, s₀, hS, hL, h1, h2, h3⟩ := hfit b hκ
  let σr : ℝ → ℝ := fun yv =>
    if h : 0 ≤ yv then Classical.choose (hS.exists_solve (s₀ := s₀) (y := tgt yv) (h3 yv h)) else s₀
  have hσr : ∀ yv, 0 ≤ yv → s₀ ≤ σr yv ∧ pool (σr yv) = tgt yv := by
    intro yv h
    simp only [σr, dif_pos h]
    exact Classical.choose_spec (hS.exists_solve (s₀ := s₀) (y := tgt yv) (h3 yv h))
  refine ⟨⟨fun d => ⟨ex.symm d, es.symm (σr d)⟩, hS.pos, ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    refine h2 _ _ ?_ ?_ ?_
    · simpa only [Equiv.apply_symm_apply] using hd
    · simpa only [Equiv.apply_symm_apply] using (hσr d hd).1
    · simpa only [Equiv.apply_symm_apply] using (hσr d hd).2
  · intro d _
    exact Equiv.apply_symm_apply ex d
  · intro c c' hc hc' hx
    have e1 := (h1 c.x c.σ hc).2
    have e2 := (h1 c'.x c'.σ hc').2
    have hx' : ex c.x = ex c'.x := hx
    rw [hx'] at e1
    have hσ : c.σ = c'.σ := es.injective (hS.unique (e1.trans e2.symm))
    rcases c with ⟨cx, cσ⟩
    rcases c' with ⟨cx', cσ'⟩
    simp only at hσ hx'
    rw [hσ, ex.injective hx']
  · intro d d' hd hd'
    have := hS.lip (hσr d hd).2 (hσr d' hd').2
    simp only [Equiv.apply_symm_apply]
    exact this.trans (by simpa using hL d d')

/-- **Profile-preserving fitting of a functional whole with a slope-bounded pooled balance.**  This is the
common `Driven.segFit` for the reference-driven realizer `Fits.toDriven`, with the retained trace
`(organization, x)`; the point condition is bearer-class membership (a formed present of a class bearer has
`0 ≤ ex x` by `Fits`). -/
theorem segFit_pooled {ex : W.X ≃ ℝ} {es : W.S ≃ ℝ}
    {κ : (Σ G : W.O, Asg W.St (W.mem G)) → Prop} {m Λ ρσ ρx : ℝ}
    (hfit : F.Fits ex es κ m Λ) (hΛ : 0 ≤ Λ) (hρ : Λ * ρx ≤ m * ρσ)
    {al : Allowed W}
    {hunit : ∀ (a : ℝ) (p : OPres W), p.Valid →
      (RBoundLaw (fun p : OPres W => es p.σ) ρσ).Adm a a (fun _ => p)}
    {J : ILaw ℝ (OPres W)} {hJ}
    (hJ' : ∀ {a c : ℝ} {p p' : ℝ → OPres W},
      Agree a c (fun t => ((p' t).G, (p' t).x)) (fun t => ((p t).G, (p t).x)) →
        J.Adm a c p → J.Adm a c p')
    (hdrift : ∀ {a c : ℝ} {p : ℝ → OPres W}, J.Adm a c p → ∀ s t, a ≤ s → s ≤ t → t ≤ c →
      |ex (p t).x - ex (p s).x| ≤ ρx * (t - s)) :
    SegFit ((orgDyn al (RBoundLaw (fun p : OPres W => es p.σ) ρσ) hunit).within
      (fun p => κ p.bearer) J hJ) (fun p : OPres W => (p.G, p.x)) := by
  apply segFit_of_comp (g := fun k : W.O × W.X => (k.1, ex k.2))
    (by
      rintro ⟨o, x⟩ ⟨o', x'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hx⟩ := h
      exact congrArg _ (ex.injective hx))
  refine hfit.toDriven.segFit (al := al) (hunit := hunit) (K := fun p => κ p.bearer) hΛ hρ
    (fun p h => h) ?_ (fun p q hp hq _ => hq) (J := J) (hJ := hJ) ?_ ?_
  · intro p hv hk
    obtain ⟨_, _, _, _, _, h1, _, _⟩ := hfit p.bearer hk
    exact (h1 p.x p.σ (F.chanOk_of_valid hv)).1
  · intro a c p p' hag h
    refine hJ' (fun t h1 h2 => ?_) h
    have := hag t h1 h2
    change ((p' t).G, ex (p' t).x) = ((p t).G, ex (p t).x) at this
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (ex.injective this.2)
  · intro a c p h s t hs hst ht
    exact hdrift h s t hs hst ht

end Functional

end

end ASIMath
