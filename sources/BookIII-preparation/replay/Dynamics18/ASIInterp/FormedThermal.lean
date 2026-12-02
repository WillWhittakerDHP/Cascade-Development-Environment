import ASIMath.Formed
import ASIInterp.ThermalR

/-!
# ASIInterp.FormedThermal — the formed-continuation interface for the thermal admission whole

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
MathDev-03 interpreted consumer of `ASIMath.Formed`.  Real numbers via Mathlib (pinned), through
`ASIInterp.ThermalR`.  Quasi-static; physical premises are the supplied laws of `ThermalR`; no
actual-house warrant is claimed.

## What is shown, at the scope of the thermal whole `ThermalR.thDyn`

Three interfaces are compared on the *same* dynamics, and the four claims are kept apart:

| interface | present question `σ < 3` | continuation | outer composition at cuts |
|---|---|---|---|
| `bearer` (organization + installed data) | **not** determined (`B3_not_factors_bearer`) | sufficient (`thermal_bearer_contSufficient`) | exact (`thermal_cutJoint_replace`) |
| `retain` (bearer + hot end) | determined (`B3_factors_retain`) | sufficient, *faithful* (`thermal_retain_contSufficient`) | sufficient |
| `B3` (the Boolean answer itself) | determined, trivially | **not** sufficient, positive duration (`not_contSufficient_B3`) | boundary-run composition HOLDS (`B3_bRun_comp`); `CutJoint` at ≥ 3 cuts not claimed either way |

* `bearer` is information-losing: it forgets the hot end, the interface temperature and the flows; its
  continuation sufficiency rests on rest being permitted and on transferability of admission events
  along the bearer (`thermal_xfer`), whose proof constructs the *jointly formed* successor (one
  shared interface temperature satisfying every member's law and the balance).
* `retain` is a faithful reparameterization: unique completion (`thermal_completionUnique`) makes it
  injective on formed presents, so the interface temperature and flows are reconstructed.
* The Boolean answer alone is not a continuation interface: two presents with the same answer
  `σ < 3` differ in how fast a run can leave the safe side (the rate bound `2`, via
  `thermal_maintains`).  This is a positive-duration hidden-state obstruction.

`B3_bRun_comp` (found by the separated review) shows that continuation sufficiency is *sufficient, not
necessary* for composition of boundary runs: the Boolean boundary composes by resting and by the fact that
a `Prop` has two values, although it is not continuation-sufficient.  So the four claims are genuinely
distinct: composition at the level of `BRun` does not give anchored lifting from every formed start.
`thermal_not_contSufficientAll` proves the earlier prose claim that the unrestricted form fails here.

`thermal_cuts_contract`, `thermal_cutJoint` exercise the existing segment ; admission ; segment run
`thermal_run` at bearer cuts with its own actual witnesses (no continuation hypothesis needed);
`thermal_from_any` is the consequence that needs `ContSufficient`: every formed present with the bearer
of family 1 starts such a run (constant rest segments and the event; the hot end is kept by the event,
only the interface temperature and flows are re-formed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalR

open ASIMath ASIMath.Move

noncomputable section

/-! ## Premises of the bearer interface: rest and transferable admission -/

/-- Rest is a permitted segment for the rate-bounded law. -/
theorem th_rest (a c : ℝ) (p : OPres spec.whole) (_ : p.Valid) (_hac : a ≤ c) :
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)).Adm a c (fun _ => p) := by
  intro s t _ hst _
  have : 0 ≤ t - s := by linarith
  constructor <;> simp <;> linarith

/-- The arithmetic of the jointly formed completion: the weighted mean balances the flows. -/
theorem bal_arith (g0 g1 g2 u0 u1 u2 : ℝ) (hS : 0 < g0 + g1 + g2) :
    g0 * (u0 - (g0 * u0 + g1 * u1 + g2 * u2) / (g0 + g1 + g2)) +
      g1 * (u1 - (g0 * u0 + g1 * u1 + g2 * u2) / (g0 + g1 + g2)) +
      g2 * (u2 - (g0 * u0 + g1 * u1 + g2 * u2) / (g0 + g1 + g2)) = 0 := by
  have : g0 + g1 + g2 ≠ 0 := ne_of_gt hS
  field_simp
  ring

/-- **Admission is transferable along the bearer.**  If an admission event takes `p` to `q`, then every
valid `p'` with the bearer of `p` is taken by an admission event to a present with the bearer of `q`.
The successor is *jointly* formed: its shared interface temperature is the single value
`(Σ gᵢ uᵢ)/(Σ gᵢ)` that makes every member's conduction law hold and the flows balance. -/
theorem thermal_xfer (p q p' : OPres spec.whole) (hev : OEvent (spec.attachAllowed ini) p q)
    (hp' : p'.Valid) (hb : p'.bearer = p.bearer) :
    ∃ q' : OPres spec.whole, OEvent (spec.attachAllowed ini) p' q' ∧ q'.bearer = q.bearer := by
  obtain ⟨hp, hq, hx, m, hm, t⟩ := hev
  have hm0 := hm
  obtain ⟨hG, hH, _, _⟩ := hm
  rcases p with ⟨G, x, a, σ, r⟩
  rcases q with ⟨G', x', a', σ', r'⟩
  rcases p' with ⟨G'', x'', a'', σ'', r''⟩
  simp only at hG hH hx t hp hq hp' hb hm0 ⊢
  subst hG hH
  simp only [OPres.bearer, Sigma.mk.inj_iff] at hb
  obtain ⟨rfl, hh⟩ := hb
  have haa := eq_of_heq hh
  subst haa
  have hq' := (Opt3Spec.valid_true_iff' spec x' σ' a' r').1 hq
  have hp'' := (Opt3Spec.valid_false_iff' spec x'' σ'' a'' r'').1 hp'
  obtain ⟨⟨hg0, he0, _⟩, ⟨hg1, he1, _⟩, ⟨hg2, he2, _⟩, _⟩ := hq'
  obtain ⟨⟨_, _, hx0, _⟩, _, _⟩ := hp''
  have hS : 0 < (a' 0 (Opt3Spec.memb_true 0)).1 + (a' 1 (Opt3Spec.memb_true 1)).1 +
      (a' 2 (Opt3Spec.memb_true 2)).1 := by linarith
  let σn : ℝ := ((a' 0 (Opt3Spec.memb_true 0)).1 * x'' + (a' 1 (Opt3Spec.memb_true 1)).1 *
      (a' 1 (Opt3Spec.memb_true 1)).2 + (a' 2 (Opt3Spec.memb_true 2)).1 *
      (a' 2 (Opt3Spec.memb_true 2)).2) /
    ((a' 0 (Opt3Spec.memb_true 0)).1 + (a' 1 (Opt3Spec.memb_true 1)).1 +
      (a' 2 (Opt3Spec.memb_true 2)).1)
  let rn : ∀ b, spec.whole.mem true b → spec.whole.V b := fun b _ =>
    (a' b (Opt3Spec.memb_true b)).1 *
      ((if b = 0 then x'' else (a' b (Opt3Spec.memb_true b)).2) - σn)
  have hval : OPres.Valid (W := spec.whole) ⟨true, x'', a', σn, rn⟩ := by
    refine (Opt3Spec.valid_true_iff' spec x'' σn a' rn).2 ?_
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    refine ⟨⟨hg0, he0, hx0, ?_⟩, ⟨hg1, he1, ?_⟩, ⟨hg2, he2, ?_⟩, ?_⟩
    · simp [rn]
    · simp [rn, h10]
    · simp [rn, h20]
    · simp only [spec, rn, h10, h20, ite_true, ite_false]
      exact bal_arith _ _ _ _ _ _ hS
  exact ⟨⟨true, x'', a', σn, rn⟩, ⟨hp', hval, rfl, m, hm0, t⟩, rfl⟩

/-- The bearer is a continuation-sufficient interface of the thermal whole. -/
theorem thermal_bearer_contSufficient : ContSufficient thDyn OPres.bearer :=
  orgDyn_contSufficient_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    th_rest thermal_xfer

/-! ## Unique completion and the faithful interface -/

theorem uniq_lin (S c σ σ' : ℝ) (hS : 0 < S) (h : c = S * σ) (h' : c = S * σ') : σ = σ' :=
  mul_left_cancel₀ hS.ne' (h.symm.trans h')

/-- **Unique completion for the thermal whole**: valid presents with the same bearer and hot end are
equal.  The interface temperature and the flows are *derived*, not independent parts of the present. -/
theorem thermal_completionUnique : CompletionUnique spec.whole := by
  intro p p' hp hp' hb hx
  rcases p with ⟨G, x, a, σ, r⟩
  rcases p' with ⟨G', x', a', σ', r'⟩
  simp only [OPres.bearer, Sigma.mk.inj_iff] at hb hx
  obtain ⟨rfl, hh⟩ := hb
  have haa := eq_of_heq hh
  subst haa
  subst hx
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  cases G with
  | false =>
    have q1 := (Opt3Spec.valid_false_iff' spec x σ a r).1 hp
    have q2 := (Opt3Spec.valid_false_iff' spec x σ' a r').1 hp'
    obtain ⟨⟨hg0, _, _, hr0⟩, ⟨hg1, _, hr1⟩, hb1⟩ := q1
    obtain ⟨⟨_, _, _, hr0'⟩, ⟨_, _, hr1'⟩, hb1'⟩ := q2
    simp only [h10, ite_false] at hr1 hr1' hb1 hb1'
    have hσ : σ = σ' := by
      refine uniq_lin ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 + (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1)
        ((a 0 (Or.inl Opt3Spec.fin3_ne_02)).1 * x +
          (a 1 (Or.inl Opt3Spec.fin3_ne_12)).1 * (a 1 (Or.inl Opt3Spec.fin3_ne_12)).2) σ σ'
        (by linarith) ?_ ?_
      · rw [hr0, hr1] at hb1; linarith
      · rw [hr0', hr1'] at hb1'; linarith
    subst hσ
    have hrr : r = r' := by
      funext b hb
      refine Opt3Spec.fin3_cases (fun b => ∀ hb : spec.whole.mem false b, r b hb = r' b hb)
        (fun hb => ?_) (fun hb => ?_) (fun hb => ?_) b hb
      · exact hr0.trans hr0'.symm
      · exact hr1.trans hr1'.symm
      · exact absurd rfl ((Opt3Spec.memb_false_iff 2).1 hb)
    subst hrr
    rfl
  | true =>
    have q1 := (Opt3Spec.valid_true_iff' spec x σ a r).1 hp
    have q2 := (Opt3Spec.valid_true_iff' spec x σ' a r').1 hp'
    obtain ⟨⟨hg0, _, _, hr0⟩, ⟨hg1, _, hr1⟩, ⟨hg2, _, hr2⟩, hb1⟩ := q1
    obtain ⟨⟨_, _, _, hr0'⟩, ⟨_, _, hr1'⟩, ⟨_, _, hr2'⟩, hb1'⟩ := q2
    simp only [h10, h20, ite_false] at hr1 hr1' hr2 hr2' hb1 hb1'
    have hσ : σ = σ' := by
      refine uniq_lin ((a 0 (Opt3Spec.memb_true 0)).1 + (a 1 (Opt3Spec.memb_true 1)).1 +
        (a 2 (Opt3Spec.memb_true 2)).1)
        ((a 0 (Opt3Spec.memb_true 0)).1 * x + (a 1 (Opt3Spec.memb_true 1)).1 *
          (a 1 (Opt3Spec.memb_true 1)).2 + (a 2 (Opt3Spec.memb_true 2)).1 *
          (a 2 (Opt3Spec.memb_true 2)).2) σ σ'
        (by linarith [‹0 < (a 1 (Opt3Spec.memb_true 1)).1›]) ?_ ?_
      · rw [hr0, hr1, hr2] at hb1; linarith
      · rw [hr0', hr1', hr2'] at hb1'; linarith
    subst hσ
    have hrr : r = r' := by
      funext b hb
      refine Opt3Spec.fin3_cases (fun b => ∀ hb : spec.whole.mem true b, r b hb = r' b hb)
        (fun hb => ?_) (fun hb => ?_) (fun hb => ?_) b hb
      · exact hr0.trans hr0'.symm
      · exact hr1.trans hr1'.symm
      · exact hr2.trans hr2'.symm
    subst hrr
    rfl

/-- **The faithful retention (bearer and hot end) is continuation-sufficient.** -/
theorem thermal_retain_contSufficient : ContSufficient thDyn OPres.retain :=
  contSufficient_retain thermal_completionUnique thDyn (fun _ hx => hx)

/-! ## The Boolean answer is not a continuation interface (positive duration) -/

/-- The Boolean question of `ThermalR`: the interface temperature is below `3`. -/
def B3 (p : OPres spec.whole) : Prop := p.σ < 3

/-- A formed present at rest at hot end `0`: interface temperature `0`, all flows `0`. -/
def x0 : OPres spec.whole := spec.pres false dat1 0 0 (fun _ => 0)

theorem x0_valid : x0.Valid := by
  unfold x0
  rw [Opt3Spec.valid_false_iff]
  simp only [spec, dat1]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩ <;> simp

/-- **The Boolean answer `σ < 3` is not a continuation-sufficient boundary** — an obstruction at
positive duration, from the supplied rate bound.  `seg1 1` (`σ = 5/2`) and `x0` (`σ = 0`) are formed
and give the same answer, and a run of length `1` takes `seg1 1` to `seg1 2` (`σ = 4`, answer
changed).  Every run from `x0` of length `1` ends with `σ ≤ 2` (`thermal_maintains`), so the answer
cannot change.  A boundary that answers a Boolean question is not thereby a *continuation* interface
(it may still compose at the level of boundary runs: `B3_bRun_comp`). -/
theorem not_contSufficient_B3 : ¬ ContSufficient thDyn B3 := by
  intro h
  have r : Run thDyn 1 2 (seg1 1) (seg1 2) :=
    Run.seg (by norm_num) (seg1_adm (by norm_num) (le_refl 2))
  have hb : B3 (seg1 1) = B3 x0 := by
    apply propext
    unfold B3 x0 seg1
    simp only [Opt3Spec.pres]
    constructor <;> intro _ <;> norm_num
  obtain ⟨y', r', hy'⟩ := h 1 2 (seg1 1) x0 (seg1 2) x0_valid hb r
  have hm := thermal_maintains r' (-2) (by simp [x0, Opt3Spec.pres])
  have h1 : B3 y' := by
    unfold B3
    linarith
  have h2 : B3 (seg1 2) := hy' ▸ h1
  unfold B3 seg1 at h2
  simp only [Opt3Spec.pres] at h2
  norm_num at h2

/-- The same answer is determined by the faithful interface: present-question sufficiency of
`retain` over formed presents. -/
theorem B3_factors_retain {p p' : OPres spec.whole} (hp : p.Valid) (hp' : p'.Valid)
    (h : p.retain = p'.retain) : B3 p ↔ B3 p' := by
  have := retain_injOn thermal_completionUnique hp hp' h
  subst this
  exact Iff.rfl

/-- ... but not by the bearer: two formed presents with the same bearer give different answers.  The
bearer is continuation-sufficient (`thermal_bearer_contSufficient`) without answering the question. -/
theorem B3_not_factors_bearer :
    ¬ ∀ p p' : OPres spec.whole, p.Valid → p'.Valid → p.bearer = p'.bearer → (B3 p ↔ B3 p') := by
  intro h
  have := (h x0 (seg1 2) x0_valid (seg1_valid 2) rfl).1
  unfold B3 x0 seg1 at this
  simp only [Opt3Spec.pres] at this
  norm_num at this

/-! ## The existing segment ; admission ; segment construction, at bearer cuts -/

/-- The bearer of family 1 (admission premise not yet exercised): organization `false`, data `dat1`. -/
def B0 : Bearer spec.whole := (seg1 0).bearer

/-- The bearer of family 2: organization `true`, data `dat1`. -/
def B1 : Bearer spec.whole := (seg2 2).bearer

/-- The declared cuts: the start of family 1, its end at the admission instant, the admission's
result at the same instant, and the end of family 2. -/
def cuts : List (ℝ × Bearer spec.whole) := [(0, B0), (2, B0), (2, B1), (3, B1)]

/-- **The contract at the cuts** is met by the actual segments and the actual admission event of
`thermal_run`: positive-duration segments `[0,2]` and `[2,3]`, and the event at `2`. -/
theorem thermal_cuts_contract : BRoute thDyn OPres.bearer cuts := by
  show List.IsChain _ [(0, B0), (2, B0), (2, B1), (3, B1)]
  exact .cons_cons ⟨(0, seg1 0), (2, seg1 2),
      Run.seg (by norm_num) (seg1_adm (le_refl 0) (le_refl 2)), rfl, rfl⟩
    (.cons_cons ⟨(2, seg1 2), (2, seg2 2), Run.ev (a := 2) event_12, rfl, rfl⟩
    (.cons_cons ⟨(2, seg2 2), (3, seg2 3),
      Run.seg (by norm_num) (seg2_adm (by norm_num) (le_refl 3)), rfl, rfl⟩ (.singleton _)))

/-- **CutJoint realization at the cuts** (outer relation trivial, outer presents are the cuts
themselves): ONE route of actual runs through jointly formed presents whose bearers are the declared
ones.  The witnesses are exactly the presents of the existing `thermal_run` (`seg1 0`, `seg1 2`,
`seg2 2`, `seg2 3`); no continuation-sufficiency hypothesis is used here. -/
theorem thermal_cutJoint :
    CutJoint thDyn OPres.bearer (Y := ℝ × Bearer spec.whole) (fun _ _ => True) id cuts :=
  ⟨show List.IsChain _ [(0, B0), (2, B0), (2, B1), (3, B1)] from
      .cons_cons trivial (.cons_cons trivial (.cons_cons trivial (.singleton _))),
    [(0, seg1 0), (2, seg1 2), (2, seg2 2), (3, seg2 3)],
    .cons_cons (Run.seg (by norm_num) (seg1_adm (le_refl 0) (le_refl 2)))
      (.cons_cons (Run.ev (a := 2) event_12)
      (.cons_cons (Run.seg (by norm_num) (seg2_adm (by norm_num) (le_refl 3))) (.singleton _))), rfl⟩

/-- **Generality of the start.**  Every formed present with the bearer of family 1, at time `0`, is
the start of an actual run over `[0,3]` (constant rest segments and the admission event) that ends
with the bearer of family 2.  Here this needs `ContSufficient`.  The hot end is kept by the event
(`OEvent` keeps the exogenous reference); the interface temperature and flows of the start are
irrelevant to the contract: formation re-forms them at the new organization.  The run obtained for
`x = seg1 0` rests at `seg1 0` and applies the event there; it is not `thermal_run`, which passes
through the drifting `seg1 2`.  This is a modest consequence (the admission can be performed from any
formed present of that bearer); its content is `thermal_xfer`, a jointly formed successor. -/
theorem thermal_from_any {x : OPres spec.whole} (hx : x.Valid) (hb : x.bearer = B0) :
    ∃ y, Run thDyn 0 3 x y ∧ y.bearer = B1 := by
  have hr : BRoute thDyn OPres.bearer ((0, x.bearer) :: [(2, B0), (2, B1), (3, B1)]) := by
    rw [hb]
    exact thermal_cuts_contract
  obtain ⟨y, ry, hy⟩ := contract_realized thermal_bearer_contSufficient hx hr
  exact ⟨y, by simpa [lastOf] using ry, by simpa [lastOf] using hy⟩

/-- A concrete instance with a hot end far from that of family 1: a present with hot end `100`
(interface temperature `50`) at the bearer of family 1. -/
def xHot : OPres spec.whole :=
  spec.pres false dat1 100 50 (fun b => if b = 0 then 50 else if b = 1 then -50 else 0)

theorem xHot_valid : xHot.Valid := by
  unfold xHot
  rw [Opt3Spec.valid_false_iff]
  simp only [spec, dat1]
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩ <;> simp <;> norm_num

theorem thermal_from_hot : ∃ y, Run thDyn 0 3 xHot y ∧ y.bearer = B1 :=
  thermal_from_any xHot_valid rfl

/-- **Exact replacement by the bearer-level machine, instantiated.**  In every outer context with at
least one step and any number of cuts, the thermal whole may be replaced by the reorganization
machine on bearers. -/
theorem thermal_cutJoint_replace {Y : Type} (Ro : Y → Y → Prop) (at' : Y → ℝ × Bearer spec.whole)
    (o₀ o₁ : Y) (os : List Y) :
    CutJoint thDyn OPres.bearer Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint (bearerDyn (T := ℝ) (spec.attachAllowed ini)) (fun β => β) Ro at' (o₀ :: o₁ :: os) :=
  cutJoint_replace_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    th_rest thermal_bearer_contSufficient Ro at' o₀ o₁ os

/-- **Present answers at the cuts are reconstructed from the faithful interface.**  Before the
admission (`σ = 4`) the answer to `σ < 3` is *no*, after it (`σ = 8/3`) *yes*, at the same time
`2`: every formed present with the retained interface of the actual cut presents agrees. -/
theorem thermal_cut_answers :
    (∀ p : OPres spec.whole, p.Valid → p.retain = (seg1 2).retain → ¬ B3 p) ∧
    (∀ p : OPres spec.whole, p.Valid → p.retain = (seg2 2).retain → B3 p) := by
  constructor
  · intro p hp h hB
    have := (B3_factors_retain hp (seg1_valid 2) h).1 hB
    unfold B3 seg1 at this
    simp only [Opt3Spec.pres] at this
    norm_num at this
  · intro p hp h
    refine (B3_factors_retain hp (seg2_valid 2) h).2 ?_
    unfold B3 seg2
    simp only [Opt3Spec.pres]
    norm_num

/-! ## Added after the separated review: composition without continuation sufficiency; the unrestricted form fails -/

/-- Rest as a run (any formed present, any `a ≤ c`). -/
theorem rest_run {a c : ℝ} (hac : a ≤ c) {x : OPres spec.whole} (hx : x.Valid) : Run thDyn a c x x :=
  Run.seg (p := fun _ => x) hac ⟨fun _ _ _ => hx, ⟨fun _ _ _ => rfl, th_rest a c x hx hac⟩⟩

/-- **Boundary runs of the Boolean answer compose although it is not continuation-sufficient.**
(Proof supplied by the separated reviewer as a probe and rechecked here.)  If the two legs have
`k = l`, rest at the start of the second leg; if `l = m`, rest at the end of the first; otherwise
`k = m` because a `Prop` has two values, and rest suffices.  So `ContSufficient` is a *sufficient*
condition for `bRun_comp_of_sufficient`, not a necessary one, and composition at the level of `BRun`
does not give anchored lifting from every formed start (`not_contSufficient_B3`). -/
theorem B3_bRun_comp {a t c : ℝ} {k l m : Prop} (h₁ : BRun thDyn B3 a t k l)
    (h₂ : BRun thDyn B3 t c l m) : BRun thDyn B3 a c k m := by
  obtain ⟨x, y, hx, hy, r₁⟩ := h₁
  obtain ⟨x', z, hx', hz, r₂⟩ := h₂
  have hat := r₁.le
  have htc := r₂.le
  by_cases hkl : k = l
  · refine ⟨x', z, ?_, hz, ?_⟩
    · rw [hx', ← hkl]
    · exact Run.seq (rest_run hat (Run.valid r₂).1) r₂
  · by_cases hlm : l = m
    · refine ⟨x, y, hx, ?_, Run.seq r₁ (rest_run htc (Run.valid r₁).2)⟩
      rw [hy, hlm]
    · have hkm : k = m := by
        by_cases hk : k <;> by_cases hl : l <;> by_cases hm : m <;> simp_all
      refine ⟨x, x, hx, ?_, ?_⟩
      · rw [hx, hkm]
      · exact rest_run (le_trans hat htc) (Run.valid r₁).1

/-- **The unrestricted continuation form fails for the thermal whole**, as the inherited header
asserted without a theorem.  `ContSufficientAll.sat` would make every present with the bearer of a
formed present formed; `y` has the bearer of `x0` but violates member 0's conduction law. -/
theorem thermal_not_contSufficientAll : ¬ ContSufficientAll thDyn OPres.bearer := by
  intro h
  have hv : (spec.pres false dat1 0 1 (fun _ => 0)).Valid :=
    h.sat 0 (x := x0) x0_valid rfl
  rw [Opt3Spec.valid_false_iff] at hv
  simp only [spec, dat1] at hv
  obtain ⟨⟨_, _, _, h0⟩, _⟩ := hv
  norm_num at h0

end

end ASIInterp.ThermalR
