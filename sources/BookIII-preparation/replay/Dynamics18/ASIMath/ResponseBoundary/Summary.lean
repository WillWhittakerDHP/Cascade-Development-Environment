import ASIMath.ResponseBoundary.Refine
import ASIMath.TimedInput.Profile

/-!
# ASIMath.ResponseBoundary.Summary — the response interface of the selected class: an effective constitutive summary

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Sections B and C (generic layer).  Real time; generic over an optional-member whole `Opt3Spec` with ANY
`DSetup` (both inherited realizer adapters); no physics.

## The missing middle

MathDev17 exposed two boundaries of the selected whole.  The driver key `(organization, driver)` supports replay
but not response-reading contexts; the bearer key `(bearer, driver)` supports them because, in the class, it
determines the whole present (`DSetup.ctx_determined`) — so it hides nothing.  The interface built here sits between:
it keeps organization, driver and the shared response, plus an **effective constitutive summary** of the installed
member data — a static object derived from the member laws — and nothing else.

## Objects

`RSum S` (a response summary for the setup `S`) consists of

* `E`, `sm : bearer → E` — the summary of the installed member data of a bearer (an effective law of the whole,
  not a record of future histories);
* `upd : E → D → E`, `hupd` — the **admission update**: the summary after attaching an entrant with datum `d` is a
  function of the summary before and `d` (the entrant's own law is added);
* `hentD` — the class admits every entrant allowed by the admission premise `ini` (closure of the class, as the
  inherited `hent` for the fixed `e`, but for the ACTUAL entrant of an event);
* `resp` — the **response factorization**: formed class presents of the same organization with the same driver and
  the same summary have the same shared response.  This is a property of the constitutive equations; the consumers
  DERIVE it from their member laws (`ASIInterp.ResponseBoundaryThermal/Bearing`).

The response key is `rkey p = ((organization, driver), summary, response)`.  Its projection `toKey` is the old driver
key.  The response is part of the key but is not a free coordinate: by `resp` it is fixed by the other three on
formed presents (`rkey_resp`).

## Results (all proved here from the fields)

* `ctx_bearer`: segments of the context keep the bearer, hence the summary (segment stability of the effective data).
* `event_bearer`: an admission event's successor bearer IS the predecessor's data extended by the event's own entrant
  datum; so the summary is updated by `upd` (`event_sm`), the driver is kept and the organization changes; the response
  may jump (it does in both consumers; no general jump theorem is claimed).
* `RSum.segFit`, `RSum.evFit`: specified-trace fitting at the response key.  Segments are the inherited
  `Driven.segFit` segments (built from the new start's own bearer); the event is CONSTRUCTED from the new start's own
  data with the original event's entrant datum and the realizer at the kept driver value.
* `RSum.contSufficient`, `RSum.backAtTargets`: the formed-relative Cascade continuation (`StepsLiftAtTargets`).
* `RSum.word_lift`: word- and schedule-preserving chosen-start replacement keeping the whole response-key trace.
* `RSum.segFit_within`, `RSum.evFit_within`: any context reading only the response key (e.g. a bound on the
  response) keeps fitting — the response questions the driver key cannot carry.
* `RSum.pRunC_iff` (**exact replacement, both directions**): inside every boundary-reading joint context `B` on
  *(response key, environment key)*, the public relation *(response key, environment present)* of the concrete joint is
  exactly the run relation of the joint with the whole abstracted to its response-key trace machine (an instance of the
  inherited `pRunC_iff` at `R.segFit`, `R.evFit`).  The weaker, one-way guarantees are kept separate: `contSufficient` /
  `backAtTargets` (sufficiency), `bRun_proj` (projection to the old key is sound, not complete).

## What the generic structure does and does not force

`RSum` admits the faithful bearer summary (`sm := id`) as an instance whenever the class is closed under admissible
entrants; information loss and derivation of the summary from member laws are therefore properties of the chosen
INSTANCE, established per interpretation (`thermal_info_loss`, `bearing_info_loss`), not of the structure.  On formed
presents the response key factors through the bearer key (`DSetup.ctx_determined`): it is coarser-or-equal.
`hentD` is an added class premise: the context's events admit EVERY `ini` entrant, so fitting with the actual entrant
needs closure under all of them — strictly more than the inherited `DSetup.hent` for the fixed `e`, and equal to it when
`ini = (· = e)`.  The C-join at the response key is the instance of `ctx_lift_words_refined` with
`(g, hg, hs₁, he₁) := (R.toKey, R.key_proj, R.segFit, R.evFit)`; the unrefined `ctx_lift_words` is its `g = id` case.
* `exists_seg_from`, `exists_admit_with`: constructive segments from a given formed start and admissions with a
  chosen admissible entrant, used by the consumers to build explicit histories.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.ResponseBoundary

open ASIMath ASIMath.Move ASIMath.RMoore ASIMath.TimedInput

noncomputable section

/-- The bearers of an optional-member whole. -/
abbrev OBearer (P : Opt3Spec) : Type := Σ G : Bool, Asg P.whole.St (P.whole.mem G)

/-- **A response summary for the selected class.** -/
structure RSum {P : Opt3Spec} (S : DSetup P) where
  /-- the summary type -/
  E : Type
  /-- the effective constitutive summary of the installed member data -/
  sm : OBearer P → E
  /-- the admission update: the entrant's own law is added -/
  upd : E → P.D → E
  hupd : ∀ (a : Asg P.whole.St (P.whole.mem false)) (d : P.D), sm ⟨true, P.extend a d⟩ = upd (sm ⟨false, a⟩) d
  /-- the class admits every entrant allowed by the admission premise -/
  hentD : ∀ (a : Asg P.whole.St (P.whole.mem false)) (d : P.D), S.κ ⟨false, a⟩ → S.ini d →
    S.κ ⟨true, P.extend a d⟩
  /-- response factorization: same organization, driver and summary give the same response -/
  resp : ∀ p q : OPres P.whole, p.Valid → q.Valid → S.κ p.bearer → S.κ q.bearer → p.G = q.G →
    S.u p = S.u q → sm p.bearer = sm q.bearer → S.sg p.chan = S.sg q.chan

variable {P : Opt3Spec} {S : DSetup P}

namespace RSum

variable (R : RSum S)

/-- **The response key**: organization and driver, effective summary, shared response. -/
def key (p : OPres P.whole) : ((Bool × ℝ) × R.E) × ℝ := ((S.key p, R.sm p.bearer), S.sg p.chan)

/-- The projection to the old driver key. -/
def toKey (k : ((Bool × ℝ) × R.E) × ℝ) : Bool × ℝ := k.1.1

theorem key_proj (p : OPres P.whole) : S.key p = R.toKey (R.key p) := rfl

/-- On formed class presents, the response coordinate of the key is fixed by the other three. -/
theorem rkey_resp {p q : OPres P.whole} (hp : S.ctx.Φ p) (hq : S.ctx.Φ q) (h : (R.key p).1 = (R.key q).1) :
    R.key p = R.key q := by
  have hk : S.key p = S.key q := congrArg Prod.fst h
  have hs : R.sm p.bearer = R.sm q.bearer := congrArg Prod.snd h
  have hσ := R.resp p q hp.1 hq.1 (S.hK1 _ hp.2) (S.hK1 _ hq.2) (congrArg Prod.fst hk) (congrArg Prod.snd hk) hs
  show ((S.key p, R.sm p.bearer), S.sg p.chan) = ((S.key q, R.sm q.bearer), S.sg q.chan)
  rw [hk, hs, hσ]

end RSum

/-! ## The members of an extended bearer -/

theorem _root_.ASIMath.Opt3Spec.extend_zero (P : Opt3Spec) (a : Asg P.whole.St (P.whole.mem false)) (d : P.D) :
    P.extend a d 0 (Opt3Spec.memb_true 0) = a 0 (Or.inl Opt3Spec.fin3_ne_02) := by
  simp [Opt3Spec.extend]

theorem _root_.ASIMath.Opt3Spec.extend_one (P : Opt3Spec) (a : Asg P.whole.St (P.whole.mem false)) (d : P.D) :
    P.extend a d 1 (Opt3Spec.memb_true 1) = a 1 (Or.inl Opt3Spec.fin3_ne_12) := by
  simp [Opt3Spec.extend]

theorem _root_.ASIMath.Opt3Spec.extend_two (P : Opt3Spec) (a : Asg P.whole.St (P.whole.mem false)) (d : P.D) :
    P.extend a d 2 (Opt3Spec.memb_true 2) = d := by
  simp [Opt3Spec.extend]

/-! ## Segments keep the bearer; events extend it by the actual entrant -/

theorem ctx_bearer {a c : ℝ} {p : ℝ → OPres P.whole} (hp : S.ctx.L.Adm a c p) :
    ∀ t, a ≤ t → t ≤ c → (p t).bearer = (p a).bearer :=
  fun t h1 h2 => hp.1.2.1 t h1 h2

/-- The attachment transports any installed data to its extension by an admissible datum. -/
theorem tr_extend (m : Mv P.whole.os P.whole.St false true) (hm : P.attachAllowed S.ini false true m)
    (a : Asg P.whole.St (P.whole.mem false)) {d : P.D} (hd : S.ini d) : Tr m a (P.extend a d) := by
  obtain ⟨-, -, hchg, hini⟩ := hm
  refine ⟨fun b hG hH => (hchg b _ _).2 ?_, fun b hH hn => ?_⟩
  · exact Opt3Spec.fin3_cases (fun b => ∀ (hG : P.whole.mem false b) (hH : P.whole.mem true b),
      a b hG = P.extend a d b hH)
      (fun _ _ => by simp [Opt3Spec.extend]) (fun _ _ => by simp [Opt3Spec.extend])
      (fun hG _ => absurd rfl ((Opt3Spec.memb_false_iff 2).1 hG)) b hG hH
  · have hb2 : b = 2 := by
      by_cases h : b = 2
      · exact h
      · exact absurd ((Opt3Spec.memb_false_iff b).2 h) hn
    subst hb2
    refine (hini 2 _).2 ?_
    simpa [Opt3Spec.extend] using hd

/-- **The successor data of an attachment are the predecessor data extended by the entrant's own datum.** -/
theorem tr_eq_extend (m : Mv P.whole.os P.whole.St false true) (hm : P.attachAllowed S.ini false true m)
    (a : Asg P.whole.St (P.whole.mem false)) (a' : Asg P.whole.St (P.whole.mem true)) (h : Tr m a a') :
    a' = P.extend a (a' 2 (Opt3Spec.memb_true 2)) ∧ S.ini (a' 2 (Opt3Spec.memb_true 2)) := by
  obtain ⟨-, -, hchg, hini⟩ := hm
  refine ⟨?_, (hini 2 _).1 (h.2 2 (Opt3Spec.memb_true 2) P.not_mem_false_two)⟩
  funext b hb
  exact Opt3Spec.fin3_cases (fun b => ∀ hb : P.whole.mem true b,
      a' b hb = P.extend a (a' 2 (Opt3Spec.memb_true 2)) b hb)
    (fun hb => by
      simp only [Opt3Spec.extend, if_pos rfl]
      exact ((hchg 0 _ _).1 (h.1 0 (Or.inl Opt3Spec.fin3_ne_02) hb)).symm)
    (fun hb => by
      simp only [Opt3Spec.extend, if_neg Opt3Spec.fin3_ne_12.symm, if_pos rfl]
      exact ((hchg 1 _ _).1 (h.1 1 (Or.inl Opt3Spec.fin3_ne_12) hb)).symm)
    (fun hb => by simp [Opt3Spec.extend]) b hb

/-- **Event structure in the context**: an event goes from organization `false` to `true`, keeps the driver, and its
successor bearer is the predecessor's installed data extended by the event's own entrant datum `d` (with `ini d`). -/
theorem event_bearer {x y : OPres P.whole} (hE : S.ctx.E x y) :
    ∃ (a : Asg P.whole.St (P.whole.mem false)) (d : P.D), x.bearer = ⟨false, a⟩ ∧
      y.bearer = ⟨true, P.extend a d⟩ ∧ S.ini d ∧ S.u y = S.u x := by
  obtain ⟨⟨-, -, hdy, m, hm, tr⟩, -, -⟩ := hE
  rcases x with ⟨G, x1, a, σ, r⟩
  rcases y with ⟨H, y1, a', σ', r'⟩
  have hG : G = false := hm.1
  have hH : H = true := hm.2.1
  subst hG hH
  obtain ⟨he, hd⟩ := tr_eq_extend m hm a a' tr
  exact ⟨a, a' 2 (Opt3Spec.memb_true 2), rfl, congrArg (fun a'' => (⟨true, a''⟩ : OBearer P)) he, hd, hdy⟩

namespace RSum

variable (R : RSum S)

/-- The summary after an event is the update of the summary before by the event's own entrant. -/
theorem event_sm {x y : OPres P.whole} (hE : S.ctx.E x y) :
    ∃ d : P.D, S.ini d ∧ R.sm y.bearer = R.upd (R.sm x.bearer) d ∧ S.u y = S.u x ∧ x.G = false ∧ y.G = true := by
  obtain ⟨a, d, hx, hy, hd, hu⟩ := event_bearer hE
  refine ⟨d, hd, by rw [hx, hy, R.hupd], hu, congrArg Sigma.fst hx, congrArg Sigma.fst hy⟩

/-! ## Fitting at the response key -/

/-- **Segment fitting at the response key.**  The transferred segment is the inherited one built from the new
start's own bearer (`DSetup.segFit`); its summary is constant (bearer kept) and equal to the original's; the response
then agrees at every instant by the response factorization. -/
theorem segFit : SegFit S.ctx R.key := by
  intro a c p hac hp x' hx' hπ
  have hk : S.key x' = S.key (p a) := congrArg (fun k => k.1.1) hπ
  have hsm : R.sm x'.bearer = R.sm (p a).bearer := congrArg (fun k => k.1.2) hπ
  obtain ⟨p', hp', hpa, hag⟩ := S.segFit hac hp x' hx' hk
  refine ⟨p', hp', hpa, fun t h1 h2 => ?_⟩
  have hkt : S.key (p' t) = S.key (p t) := hag t h1 h2
  have hst : R.sm (p' t).bearer = R.sm (p t).bearer := by
    rw [ctx_bearer hp' t h1 h2, ctx_bearer hp t h1 h2, hpa, hsm]
  exact R.rkey_resp (S.ctx.formed hp' t h1 h2) (S.ctx.formed hp t h1 h2) (Prod.ext hkt hst)

/-- **Event fitting at the response key.**  From the new start's own installed data, the SAME entrant datum as the
given event, and the realizer at the kept driver value, an event is constructed; its successor has the same
organization, driver, summary (`upd` of equal summaries by the same entrant) and therefore response. -/
theorem evFit : EvFit S.ctx R.key := by
  intro x y x' hE hx' hπ
  obtain ⟨d, hd, hsy, huy, hxG, hyG⟩ := R.event_sm hE
  obtain ⟨⟨hxv, hyv, hdy, m, hm, tr⟩, hKx, hKy⟩ := hE
  obtain ⟨hx'v, hKx'⟩ := hx'
  have hk : S.key x' = S.key x := congrArg (fun k => k.1.1) hπ
  have hsm : R.sm x'.bearer = R.sm x.bearer := congrArg (fun k => k.1.2) hπ
  have hG' : x'.G = false := (congrArg Prod.fst hk).trans hxG
  have hu' : S.u x' = S.u x := congrArg Prod.snd hk
  rcases x' with ⟨G', x1, a', σ', r'⟩
  simp only at hG'
  subst hG'
  have hκ' : S.κ ⟨true, P.extend a' d⟩ := R.hentD a' d (S.hK1 _ hKx') hd
  obtain ⟨Rz⟩ := S.drv ⟨true, P.extend a' d⟩ hκ'
  have hDr : S.Dr (S.u (⟨false, x1, a', σ', r'⟩ : OPres P.whole)) := S.hK2 _ hx'v hKx'
  set y' := S.F.assemble true (P.extend a' d) (Rz.chan (S.u (⟨false, x1, a', σ', r'⟩ : OPres P.whole)))
    with hy'
  have hy'v : y'.Valid := (S.F.valid_assemble_iff _ _ _).2 (Rz.formed _ hDr)
  have hy'd : S.u y' = S.u (⟨false, x1, a', σ', r'⟩ : OPres P.whole) := Rz.reads _ hDr
  have hy'K : S.K y' := S.hK3 _ _ hKx' hκ' hy'd.symm
  -- the attachment move of the given event, applied to the new start's own data
  have hmG : x.G = false := hxG
  have hmH : y.G = true := hyG
  rcases x with ⟨Gx, xx, ax, σx, rx⟩
  rcases y with ⟨Gy, yy, ay, σy, ry⟩
  simp only at hmG hmH
  subst hmG hmH
  have tr' : Tr m a' (P.extend a' d) := tr_extend m hm a' hd
  have hev : S.ctx.E ⟨false, x1, a', σ', r'⟩ y' := ⟨⟨hx'v, hy'v, hy'd, m, hm, tr'⟩, hKx', hy'K⟩
  refine ⟨y', hev, R.rkey_resp ⟨hy'v, hy'K⟩ ⟨hyv, hKy⟩ (Prod.ext (Prod.ext rfl ?_) ?_)⟩
  · show S.u y' = S.u (⟨true, yy, ay, σy, ry⟩ : OPres P.whole)
    rw [hy'd, hu']
    exact huy.symm
  · show R.sm ⟨true, P.extend a' d⟩ = R.sm (⟨true, yy, ay, σy, ry⟩ : OPres P.whole).bearer
    rw [R.hupd, hsy]
    exact congrArg (fun e => R.upd e d) hsm

/-- **Continuation sufficiency of the response key** (sufficiency only). -/
theorem contSufficient : ContSufficient S.ctx R.key := traceFit_contSufficient R.segFit R.evFit

/-- **Cascade's formed-relative continuation interface for the response key.** -/
theorem backAtTargets :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary R.key) (RunRel S.ctx) :=
  driven_backAtTargets R.segFit R.evFit

/-- **Soundness of the projection to the old key** for boundary runs. -/
theorem bRun_proj {a c : ℝ} {k l : ((Bool × ℝ) × R.E) × ℝ} (h : BRun S.ctx R.key a c k l) :
    BRun S.ctx S.key a c (R.toKey k) (R.toKey l) := by
  obtain ⟨x, y, hx, hy, r⟩ := h
  exact ⟨x, y, by rw [← hx]; rfl, by rw [← hy]; rfl, r⟩

/-! ## Contexts reading the response key -/

/-- The context restricted by a point condition and an interval law on the response key. -/
def within (κ : ((Bool × ℝ) × R.E) × ℝ → Prop) (J : ILaw ℝ (((Bool × ℝ) × R.E) × ℝ))
    (hJ : ∀ (a : ℝ) (k : ((Bool × ℝ) × R.E) × ℝ), κ k → J.Adm a a (fun _ => k)) : Dyn ℝ (OPres P.whole) :=
  S.ctx.within (fun p => κ (R.key p)) (ILaw.comap R.key J) (fun a x _ hκ => hJ a _ hκ)

/-- **A context reading only the response key keeps segment fitting**, with no rest premise. -/
theorem segFit_within (κ : ((Bool × ℝ) × R.E) × ℝ → Prop) (J : ILaw ℝ (((Bool × ℝ) × R.E) × ℝ)) (hJ) :
    SegFit (R.within κ J hJ) R.key :=
  ASIMath.segFit_within R.segFit
    (fun {a c p p'} _ hag hκ hκa t h1 h2 => by
      show κ (R.key (p' t))
      rw [show R.key (p' t) = R.key (p t) from hag t h1 h2]
      exact hκ t h1 h2)
    (fun {a c p p'} hag hJp => J.ext (fun t h1 h2 => (hag t h1 h2).symm) hJp)

theorem evFit_within (κ : ((Bool × ℝ) × R.E) × ℝ → Prop) (J : ILaw ℝ (((Bool × ℝ) × R.E) × ℝ)) (hJ) :
    EvFit (R.within κ J hJ) R.key :=
  ASIMath.evFit_within R.evFit (fun {x y} h hκ => by
    show κ (R.key y)
    rw [← h]
    exact hκ)

/-- **Exact replacement inside every boundary-reading joint context at the response key** (both directions): the
public relation *(response key, environment present)* of the concrete joint in the context is exactly the run relation
of the joint with the whole abstracted to its response-key trace machine, in the same context. -/
theorem pRunC_iff {V₂ K₂ : Type} {D₂ : Dyn ℝ V₂} {π₂ : V₂ → K₂} {C : (((Bool × ℝ) × R.E) × ℝ) → K₂ → Prop}
    (B : BCtx (((Bool × ℝ) × R.E) × ℝ) K₂) (a c : ℝ) (X Y : (((Bool × ℝ) × R.E) × ℝ) × V₂) :
    (∃ x₁ y₁ : OPres P.whole, R.key x₁ = X.1 ∧ R.key y₁ = Y.1 ∧
        Run (ctxC S.ctx D₂ R.key π₂ C B) a c (x₁, X.2) (y₁, Y.2)) ↔
      Run (ctxA S.ctx D₂ R.key π₂ C R.segFit B) a c X Y :=
  ASIMath.TimedInput.pRunC_iff R.segFit R.evFit B a c X Y

/-! ## Words: replacement keeping the whole response-key trace -/

/-- **Word- and schedule-preserving chosen-start replacement at the response key.**  A timed realization of an
admissible profile word (driver commands and the admission) from `x`, and any formed class start `x'` with the same
organization, driver, summary and response: the SAME word and schedule are realized from `x'`, realizing the SAME
response-key pieces as the original (response profile on every segment, both sides of the admission), ending at the
same response-key value, as an actual run over the span. -/
theorem word_lift {r : List (DSetup.PCmd × (Bool × ℝ))} {ds : List ℝ} {t : ℝ} {s : Bool × ℝ}
    (hh : Hist (DSetup.profAcc S.Dr) s r) (hsch : Sched S.plan t s r ds) {x y : OPres P.whole}
    (hR : TReal S.plan t s r ds x y) (x' : OPres P.whole) (hx' : S.ctx.Φ x') (hρ : R.key x' = R.key x) :
    ∃ (ms : List (KPiece ℝ (((Bool × ℝ) × R.E) × ℝ))) (y' : OPres P.whole),
      PAgree (ms.map (KPiece.map R.toKey)) (flat S.plan t s r ds) ∧
      Realizes S.ctx R.key ms x y ∧ Realizes S.ctx R.key ms x' y' ∧ TReal S.plan t s r ds x' y' ∧
      R.key y' = R.key y ∧ Run S.ctx t (t + ds.sum) x' y' :=
  treal_refine_lift S.plan R.toKey R.key_proj R.segFit R.evFit hh hsch hR x' hx' hρ

end RSum

/-! ## Constructive segments and admissions from a given start -/

/-- **A segment from a given formed start** with a prescribed admissible driver profile; the bearer is kept. -/
theorem exists_seg_from {x : OPres P.whole} (hx : S.ctx.Φ x) {a c : ℝ} (hac : a ≤ c) (dprof : ℝ → ℝ)
    (h0 : dprof a = S.u x) (hDr : ∀ τ, a ≤ τ → τ ≤ c → S.Dr (dprof τ))
    (hcor : ∀ s τ, a ≤ s → s ≤ τ → τ ≤ c →
      S.lo * (τ - s) ≤ dprof τ - dprof s ∧ dprof τ - dprof s ≤ S.hi * (τ - s)) :
    ∃ p : ℝ → OPres P.whole, S.ctx.L.Adm a c p ∧ p a = x ∧
      ∀ τ, a ≤ τ → τ ≤ c → (p τ).bearer = x.bearer ∧ S.u (p τ) = dprof τ := by
  obtain ⟨p, hp, hpb⟩ := S.exists_seg_bearer x.bearer (S.hK1 _ hx.2) dprof hDr hcor
  have hpa : p a = x := S.ctx_determined hx (S.ctx.formed hp a (le_refl a) hac)
    (Prod.ext (hpb a (le_refl a) hac).1 ((hpb a (le_refl a) hac).2.trans h0))
  exact ⟨p, hp, hpa, hpb⟩

/-- **An admission with a chosen admissible entrant** from a formed start of organization `false`: the successor
bearer is the start's data extended by that entrant; the driver is kept. -/
theorem exists_admit_with (R : RSum S) {x : OPres P.whole} (hx : S.ctx.Φ x)
    (a : Asg P.whole.St (P.whole.mem false)) (hb : x.bearer = ⟨false, a⟩) {d : P.D} (hd : S.ini d) :
    ∃ y : OPres P.whole, S.ctx.E x y ∧ y.bearer = ⟨true, P.extend a d⟩ ∧ S.u y = S.u x := by
  obtain ⟨hxv, hxK⟩ := hx
  have hκa : S.κ ⟨false, a⟩ := by rw [← hb]; exact S.hK1 _ hxK
  have hκ' : S.κ ⟨true, P.extend a d⟩ := R.hentD a d hκa hd
  obtain ⟨Rz⟩ := S.drv ⟨true, P.extend a d⟩ hκ'
  have hDr : S.Dr (S.u x) := S.hK2 _ hxv hxK
  have hyv : (S.F.assemble true (P.extend a d) (Rz.chan (S.u x))).Valid :=
    (S.F.valid_assemble_iff _ _ _).2 (Rz.formed _ hDr)
  have hyd : S.u (S.F.assemble true (P.extend a d) (Rz.chan (S.u x))) = S.u x := Rz.reads _ hDr
  rcases x with ⟨G, x1, a₀, σ, r⟩
  simp only [OPres.bearer, Sigma.mk.injEq] at hb
  obtain ⟨rfl, ha⟩ := hb
  have ha := eq_of_heq ha
  subst ha
  have hm : P.attachAllowed S.ini false true (P.attachMv S.ini) :=
    ⟨rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  refine ⟨S.F.assemble true (P.extend a₀ d) (Rz.chan (S.u ⟨false, x1, a₀, σ, r⟩)),
    ⟨⟨hxv, hyv, hyd, P.attachMv S.ini, hm, tr_extend _ hm a₀ hd⟩, hxK, S.hK3 _ _ hxK hκ' hyd.symm⟩, rfl, hyd⟩

end

end ASIMath.ResponseBoundary
