import ASIMath.Formed
import ASIMath.Connected
import ASIMath.Optional

/-!
# ASIMath.Contextual — an outer context that reads changing inner VALUES; what an interface must retain

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-05 construction.  Verification and review scope: the MathDev-05 account.  The read-only `Cascade` 3.0.0 reference (through
`ASIMath.Formed`; Cascade imports Mathlib); no direct Mathlib import.

## The question

`ASIMath.Formed` gives an interface that is *continuation-sufficient* from every formed start, and
`ASIMath.Connected` an interval constraint `J` that reads a segment only through the interface trace
(`Dyn.restrict`, `contSufficient_restrict`).  Two things were missing: (a) a **value-reading** context
— one that constrains *changing inner values inside an interval and at the cuts* (an interface
temperature that must stay below a bound, a settlement that must stay above a contact) — and (b) an
account of **which interface is enough** for such a context.

## Context and contextual formation

A **context** is a *point condition* `κ` on presents together with an *interval law* `J`.
`D.within κ J` is the dynamics `D` **in the context**:

* formation is `D.Φ ∧ κ` (**contextual formation** — still point-wise: a present is formed in the
  context when it is formed and meets the context's point condition at that instant);
* a segment is a `D`-segment on which `κ` holds at *every* instant (`Throughout κ`) and `J` holds;
* an event is a `D`-event whose two presents both satisfy `κ`.

This replaces the unit premise of `Dyn.restrict` (`J` must hold at *every* formed unit present).  A
genuine value condition excludes some formed presents; here that is allowed: the excluded presents are
simply not formed in the context, the unit/zero-length law is required only of the context-formed ones
(`hJ` mentions `κ x`), and the question "is `κ` true of this formed present?" (an *attributed*
question) is kept distinct from "is it formed in this context?" (`within_Φ`).  `Dyn.restrict D J` is
the case `κ = True` (`restrict_runs_iff_within`).

## What an interface must retain — four distinct claims

For the boundary `b` and a context (κ, J), `ContSufficient (D.within κ J) b` is *continuation from every
context-formed start*.  It is proved at four different levels, which are not interchangeable:

1. **Lossy sufficiency (a sufficient condition only; not shown necessary).**  `contSufficient_within_of_rest`: `b` constant on segments, rest
   admitted in the context, and events *transferable along `b` within the context* (a
   context-formed `x'` with the boundary of `x` has an event whose result is context-formed with the
   boundary of the result).  For an organized whole and the bearer: `orgDyn_within_contSufficient_bearer`.
   Sufficient, not claimed necessary.  The bearer forgets the reference, shared assignment and
   responses — the context reads them anyway, through the premises (rest in the context; event
   transfer within the context), which the *interpretation* must discharge.
2. **Exact replacement at declared cuts** by the context-relative machine that keeps only `b`
   (`Dyn.bmach`, `bRun_bmach_iff`, `cutJoint_replace_bmach`): under the premises of 1, the
   context-constrained whole and the machine have the same boundary runs, hence are exchangeable in
   every outer context with at least one step (the class of outer contexts is the stated one, `CutJoint`).
   Without sufficiency only *soundness* holds (`run_bmach`): every run of the whole projects to a run of
   the machine; the converse (realization, `bmach_realized`) needs 1.  **Which outer relations are covered:**
   the replacement quantifies over outer relations `Ro` on *bearer cuts* `(time, bearer)` of the
   context-constrained whole; the constraining context `(κ, J)` and the outer observer `Ro` are different
   things.  An outer relation that reads `σ` or the reference at a cut is not covered by `bmach`; for such
   readouts only the faithful `retain` is available (item 3, continuation sufficiency; `retain` is not constant
   on segments, so the machine construction does not apply to it).
3. **Faithful retention.**  Under unique completion the retained description
   `OPres.retain` (bearer and exogenous reference) is injective on formed presents, so it is
   continuation-sufficient for the dynamics in *every* context (`contSufficient_within_retain`) — the
   baseline; it keeps strictly more than the bearer and is no evidence that anything smaller works.
4. **Non-fit** (two kinds, kept apart).  (a) *Event-transfer non-fit (zero duration)*: a point condition that
   admission does not respect defeats the bearer while the faithful interface still works
   (`ASIInterp.ThermalR.thermal_lower_not_bearer`, `ASIInterp.BearingR.bearing_engaged_not_bearer`; the failing
   run is a single admission event, so this reads a forgotten value at a cut).  (b) *Positive-duration,
   rest-forbidding non-fit*: an interval law that forces change defeats the bearer over a positive-duration
   segment (`ASIInterp.ThermalR.thermal_forced_not_bearer`: the forcing interval law on the reference plus the
   end-cut bound `σ ≤ 5`; the interior of σ is not what defeats the bearer; rest is not available, so the premise
   `hrest` of item 1 fails — an explanation, not a necessity result).

**Where the interval interior enters (and where it does not).**  The sufficiency theorem of item 1 never reads the
interior of a segment: it continues by resting (`hrest`) and uses only that `b` is constant.  The interior enters
only (i) through *which segments exist* in the context (`Throughout κ` and `J` exclude segments; the
`*_interior_bite` theorems exhibit admissible segments with matching endpoint values that the context rejects, so a
cut-only reading cannot replace the context) and (ii) through the non-fit (b), where a forcing `J` makes rest
unavailable.  The positive theorem therefore applies to the class of *rest-admitting, event-transfer-safe*
contexts; contexts that forbid rest are outside it, and (b) shows they can defeat the bearer.  The slack contexts
used for the inherited runs (`thermal_run_ctx`, `bearing_run_ctx`) establish nonemptiness at positive duration
with a later admission event, not that the context shapes that run.

Scope.  Everything is conditional on the supplied laws and premises.  No claim is made that the
premises of 1 are *necessary*.  `Connected.restrict_not_contSufficient` is the adverse generic case for a
hidden-interior constraint.  Theorems stated for every bound (`thermal_le_contSufficient`, …) are vacuous for
contexts with an empty formed family; nonemptiness at positive duration is shown only at the scopes of the
`*_run_ctx` theorems.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u v w

/-! ## 1. Contextual formation -/

section Within
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v}

/-- **The dynamics `D` in the context `(κ, J)`** (contextual formation; see the module header). -/
def Dyn.within (D : Dyn T V) (κ : V → Prop) (J : ILaw T V)
    (hJ : ∀ (a : T) (x : V), D.Φ x → κ x → J.Adm a a (fun _ => x)) : Dyn T V where
  L := ILaw.inf D.L (ILaw.inf (Throughout κ) J)
  Φ := fun x => D.Φ x ∧ κ x
  E := fun x y => D.E x y ∧ κ x ∧ κ y
  formed := fun h t h1 h2 => ⟨D.formed h.1 t h1 h2, h.2.1 t h1 h2⟩
  unit := fun a x hx => ⟨D.unit a x hx.1, (throughout_pt κ a (fun _ => x)).2 hx.2, hJ a x hx.1 hx.2⟩
  ev_valid := fun h => ⟨⟨(D.ev_valid h.1).1, h.2.1⟩, ⟨(D.ev_valid h.1).2, h.2.2⟩⟩

/-- **Formation in the context is formation with the point condition**; the attributed question `κ`
of a `D`-formed present is a separate conjunct. -/
theorem within_Φ (D : Dyn T V) (κ : V → Prop) (J : ILaw T V) {hJ} (x : V) :
    (D.within κ J hJ).Φ x ↔ D.Φ x ∧ κ x := Iff.rfl

/-- A segment in the context is a `D`-segment on which `κ` holds at every instant and `J` holds. -/
theorem within_adm (D : Dyn T V) (κ : V → Prop) (J : ILaw T V) {hJ} (a c : T) (p : T → V) :
    (D.within κ J hJ).L.Adm a c p ↔
      D.L.Adm a c p ∧ (∀ t, a ≤ t → t ≤ c → κ (p t)) ∧ J.Adm a c p := Iff.rfl

/-- Runs map along a dynamics inclusion. -/
theorem Run.map_dyn {D D' : Dyn T V}
    (hL : ∀ {a b : T} {p : T → V}, D.L.Adm a b p → D'.L.Adm a b p)
    (hE : ∀ {x y : V}, D.E x y → D'.E x y) {a c : T} {x y : V} (r : Run D a c x y) :
    Run D' a c x y := by
  induction r with
  | seg hab h => exact Run.seg hab (hL h)
  | ev h => exact Run.ev (hE h)
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Soundness**: a run in the context is a run of `D`. -/
theorem run_of_within {D : Dyn T V} {κ : V → Prop} {J : ILaw T V} {hJ} {a c : T} {x y : V}
    (r : Run (D.within κ J hJ) a c x y) : Run D a c x y :=
  Run.map_dyn (D := D.within κ J hJ) (D' := D) (fun h => h.1) (fun h => h.1) r

/-- The endpoints of a run in the context satisfy the point condition. -/
theorem within_run_kappa {D : Dyn T V} {κ : V → Prop} {J : ILaw T V} {hJ} {a c : T} {x y : V}
    (r : Run (D.within κ J hJ) a c x y) : κ x ∧ κ y :=
  ⟨(Run.valid r).1.2, (Run.valid r).2.2⟩

/-- `Dyn.restrict D J` is `D.within True J`: same runs. -/
theorem restrict_runs_iff_within {D : Dyn T V} {J : ILaw T V}
    {hJ : ∀ (a : T) (x : V), D.Φ x → J.Adm a a (fun _ => x)} {a c : T} {x y : V} :
    Run (D.restrict J hJ) a c x y ↔
      Run (D.within (fun _ => True) J (fun a x hx _ => hJ a x hx)) a c x y := by
  constructor
  · intro r
    exact Run.map_dyn (D := D.restrict J hJ)
      (D' := D.within (fun _ => True) J (fun a x hx _ => hJ a x hx))
      (fun h => ⟨h.1, fun _ _ _ => trivial, h.2⟩) (fun h => ⟨h, trivial, trivial⟩) r
  · intro r
    exact Run.map_dyn (D := D.within (fun _ => True) J (fun a x hx _ => hJ a x hx))
      (D' := D.restrict J hJ) (fun h => ⟨h.1, h.2.2⟩) (fun h => h.1) r

end Within

/-! ## 2. When a lossy boundary stays continuation-sufficient in the context -/

section Sufficient
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {K : Type w}

/-- **A lossy boundary stays continuation-sufficient in a context** (a sufficient condition only: this is a
sufficiency result, not a soundness result, and its converse is not claimed).

Premises (all must be discharged by the interpretation):
* `hconst`: `b` is constant along every `D`-segment (for an organized whole: the bearer);
* `hrest`: in the context, standing still is permitted — a context-formed `x'` rests, in `D`
  and in `J`, over any forward interval (`κ` then holds trivially: the behaviour is constant);
* `hev`: events are *transferable along `b` within the context* — if an event takes the
  context-formed `x` to the context-formed `y`, every context-formed `x'` with the boundary of `x` has
  an event to a present `y'` that is context-formed and has the boundary of `y`.

The context may read values `b` forgets (it reads them through `κ`, `J` and these premises); the
theorem does not say `b` determines those values. -/
theorem contSufficient_within_of_rest {D : Dyn T V} {b : V → K} {κ : V → Prop} {J : ILaw T V} {hJ}
    (hconst : ∀ {a c : T} {p : T → V}, D.L.Adm a c p → ∀ t, a ≤ t → t ≤ c → b (p t) = b (p a))
    (hrest : ∀ (a c : T) (x' : V), D.Φ x' → κ x' → a ≤ c →
      D.L.Adm a c (fun _ => x') ∧ J.Adm a c (fun _ => x'))
    (hev : ∀ {x y x' : V}, D.E x y → κ x → κ y → D.Φ x' → κ x' → b x' = b x →
      ∃ y', D.E x' y' ∧ κ y' ∧ b y' = b y) :
    ContSufficient (D.within κ J hJ) b := by
  intro a c x x' y hΦ hb r
  induction r generalizing x' with
  | @seg a e p hae h =>
    have hbe : b (p e) = b (p a) := hconst h.1 e hae (tle_refl e)
    obtain ⟨hD, hJ'⟩ := hrest a e x' hΦ.1 hΦ.2 hae
    have hseg : (D.within κ J hJ).L.Adm a e (fun _ => x') :=
      ⟨hD, fun _ _ _ => hΦ.2, hJ'⟩
    exact ⟨x', Run.seg hae hseg, hb.symm.trans hbe.symm⟩
  | @ev a x y h =>
    obtain ⟨y', hy', hκ, hby⟩ := hev h.1 h.2.1 h.2.2 hΦ.1 hΦ.2 hb.symm
    exact ⟨y', Run.ev ⟨hy', hΦ.2, hκ⟩, hby⟩
  | @seq a e c x y z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨y', r₁, hy'⟩ := ih₁ x' hΦ hb
    obtain ⟨z', r₂, hz'⟩ := ih₂ y' (Run.valid r₁).2 hy'.symm
    exact ⟨z', Run.seq r₁ r₂, hz'⟩

/-- **Composition of boundary runs inside the context** (a consequence of sufficiency): two boundary
runs of the context-constrained dynamics that meet at a boundary value compose. -/
theorem bRun_comp_within {D : Dyn T V} {b : V → K} {κ : V → Prop} {J : ILaw T V} {hJ}
    (hs : ContSufficient (D.within κ J hJ) b) {a t c : T} {k l m : K}
    (h₁ : BRun (D.within κ J hJ) b a t k l) (h₂ : BRun (D.within κ J hJ) b t c l m) :
    BRun (D.within κ J hJ) b a c k m :=
  bRun_comp_of_sufficient hs h₁ h₂

end Sufficient

/-! ## 3. The context-relative boundary machine and exact replacement at cuts -/

section Machine
variable {T : Type} [LE T] [Std.IsLinearOrder T] {V : Type} {K : Type}

/-- **The boundary machine of `D` through `b`.**  Presents: boundary values realized by a formed
present; segments hold the boundary fixed; events: some event of `D` relates presents with these
boundaries.  It forgets everything `b` forgets.  (For `D = orgDyn` and `b` the bearer this is
`ASIMath.bearerDyn`; for `D.within κ J` it is the machine of *context-realizable* bearer moves.) -/
def Dyn.bmach (D : Dyn T V) (b : V → K) : Dyn T K :=
  Dyn.ofFormation (T := T) (fun k => ∃ x, D.Φ x ∧ b x = k) (ConstOn (T := T) (fun k : K => k))
    (fun k l => ∃ x y, D.E x y ∧ b x = k ∧ b y = l)
    (fun a k _ => constOn_unit (fun k : K => k) a k)
    (fun {_ _} h => by
      obtain ⟨x, y, hE, hx, hy⟩ := h
      exact ⟨⟨x, (D.ev_valid hE).1, hx⟩, ⟨y, (D.ev_valid hE).2, hy⟩⟩)

/-- **Soundness (no sufficiency needed)**: every run of `D` projects to a run of the machine, when `b`
is constant on `D`-segments. -/
theorem run_bmach {D : Dyn T V} {b : V → K}
    (hconst : ∀ {a c : T} {p : T → V}, D.L.Adm a c p → ∀ t, a ≤ t → t ≤ c → b (p t) = b (p a))
    {a c : T} {x y : V} (r : Run D a c x y) : Run (D.bmach b) a c (b x) (b y) := by
  induction r with
  | @seg a e p hae h =>
    have hadm : (D.bmach b).L.Adm a e (fun t => b (p t)) :=
      ⟨fun t h1 h2 => ⟨p t, D.formed h t h1 h2, rfl⟩, fun t h1 h2 => hconst h t h1 h2⟩
    exact Run.seg hae hadm
  | @ev a x y h => exact Run.ev ⟨x, y, h, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Realization** (needs sufficiency and rest): a run of the machine is realized by a run of `D`
between presents with those boundaries. -/
theorem bmach_realized {D : Dyn T V} {b : V → K} (hs : ContSufficient D b)
    (hrest : ∀ (a c : T) (x : V), D.Φ x → a ≤ c → D.L.Adm a c (fun _ => x)) {a c : T} {k l : K}
    (r : Run (D.bmach b) a c k l) : ∃ x y : V, b x = k ∧ b y = l ∧ Run D a c x y := by
  induction r with
  | @seg a e p hae h =>
    obtain ⟨x, hxv, hxb⟩ := h.1 a (tle_refl a) hae
    have hc : p e = p a := h.2 e hae (tle_refl e)
    exact ⟨x, x, hxb, hc ▸ hxb, Run.seg hae (hrest a e x hxv hae)⟩
  | @ev a x y h =>
    obtain ⟨p, q, hE, hp, hq⟩ := h
    exact ⟨p, q, hp, hq, Run.ev hE⟩
  | @seq a e c x y z _ _ ih₁ ih₂ =>
    obtain ⟨x₁, y₁, hx₁, hy₁, r₁⟩ := ih₁
    obtain ⟨x₂, z₂, hx₂, hz₂, r₂⟩ := ih₂
    obtain ⟨z', r₃, hz'⟩ := hs e c x₂ y₁ z₂ (Run.valid r₁).2 (hx₂.trans hy₁.symm) r₂
    exact ⟨x₁, z', hx₁, hz'.trans hz₂, Run.seq r₁ r₃⟩

/-- Under sufficiency and rest, the boundary run relation of `D` is exactly the run relation of the
machine. -/
theorem bRun_bmach_iff {D : Dyn T V} {b : V → K}
    (hconst : ∀ {a c : T} {p : T → V}, D.L.Adm a c p → ∀ t, a ≤ t → t ≤ c → b (p t) = b (p a))
    (hs : ContSufficient D b)
    (hrest : ∀ (a c : T) (x : V), D.Φ x → a ≤ c → D.L.Adm a c (fun _ => x)) (a c : T) (k l : K) :
    BRun D b a c k l ↔ BRun (D.bmach b) (fun k => k) a c k l := by
  constructor
  · rintro ⟨x, y, hx, hy, r⟩
    exact ⟨k, l, rfl, rfl, hx ▸ hy ▸ run_bmach hconst r⟩
  · rintro ⟨_, _, rfl, rfl, r⟩
    obtain ⟨x, y, hx, hy, r'⟩ := bmach_realized hs hrest r
    exact ⟨x, y, hx, hy, r'⟩

/-- **Exact replacement at cuts by the machine that keeps only `b`.**  Under sufficiency and rest, the
declared cuts are jointly realized by `D` (through jointly formed presents) iff they are jointly
realized by the boundary machine, in every outer context with at least one step and any number of
cuts. -/
theorem cutJoint_replace_bmach {D : Dyn T V} {b : V → K}
    (hconst : ∀ {a c : T} {p : T → V}, D.L.Adm a c p → ∀ t, a ≤ t → t ≤ c → b (p t) = b (p a))
    (hs : ContSufficient D b)
    (hrest : ∀ (a c : T) (x : V), D.Φ x → a ≤ c → D.L.Adm a c (fun _ => x))
    {Y : Type} (Ro : Y → Y → Prop) (at' : Y → T × K) (o₀ o₁ : Y) (os : List Y) :
    CutJoint D b Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint (D.bmach b) (fun k => k) Ro at' (o₀ :: o₁ :: os) :=
  cutJoint_replace hs (contSufficient_of_injOn _ _ (fun _ _ _ _ h => h))
    (bRun_bmach_iff hconst hs hrest) Ro at' o₀ o₁ os

end Machine

/-! ## 4. Organized wholes: the bearer in a value-reading context; the faithful interface -/

section Org
variable {T : Type} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- **The bearer is continuation-sufficient for an organized whole in a value-reading context**,
under (i) rest in the regularity law, (ii) rest in the context interval law `J`, and (iii) event
transfer along the bearer *within the context*: a context-formed present with the bearer of `p` has an
admitted event to a context-formed present with the bearer of `q`.  The context point condition `κ`
may read the shared assignment, the responses and the reference — values the bearer forgets. -/
theorem orgDyn_within_contSufficient_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (κ : OPres W → Prop) (J : ILaw T (OPres W))
    (hJ : ∀ (a : T) (x : OPres W), (orgDyn al Lreg hunit).Φ x → κ x → J.Adm a a (fun _ => x))
    (hJrest : ∀ (a c : T) (x : OPres W), x.Valid → κ x → a ≤ c → J.Adm a c (fun _ => x))
    (hxfer : ∀ p q p' : OPres W, OEvent al p q → κ p → κ q → p'.Valid → κ p' →
      p'.bearer = p.bearer → ∃ q' : OPres W, OEvent al p' q' ∧ κ q' ∧ q'.bearer = q.bearer) :
    ContSufficient ((orgDyn al Lreg hunit).within κ J hJ) OPres.bearer :=
  contSufficient_within_of_rest (D := orgDyn al Lreg hunit)
    (fun {a c p} h t h1 h2 => h.2.1 t h1 h2)
    (fun a c x' hΦ hκ hac =>
      ⟨⟨fun _ _ _ => hΦ, ⟨fun _ _ _ => rfl, hrest a c x' hΦ hac⟩⟩, hJrest a c x' hΦ hκ hac⟩)
    (fun {x y x'} h hx hy hΦ hκ hb => hxfer x y x' h hx hy hΦ hκ hb)

/-- A boundary of an organized whole under the bearer is constant on segments, and rest is a segment:
the premises of the machine theorems for `orgDyn.within`. -/
theorem orgDyn_within_rest (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (κ : OPres W → Prop) (J : ILaw T (OPres W))
    (hJ : ∀ (a : T) (x : OPres W), (orgDyn al Lreg hunit).Φ x → κ x → J.Adm a a (fun _ => x))
    (hJrest : ∀ (a c : T) (x : OPres W), x.Valid → κ x → a ≤ c → J.Adm a c (fun _ => x))
    (a c : T) (x : OPres W) (hx : ((orgDyn al Lreg hunit).within κ J hJ).Φ x) (hac : a ≤ c) :
    ((orgDyn al Lreg hunit).within κ J hJ).L.Adm a c (fun _ => x) :=
  ⟨⟨fun _ _ _ => hx.1, ⟨fun _ _ _ => rfl, hrest a c x hx.1 hac⟩⟩, fun _ _ _ => hx.2,
    hJrest a c x hx.1 hx.2 hac⟩

/-- **Exact replacement at cuts of the context-constrained organized whole by the bearer-level machine
of context-realizable moves**, in every outer context with at least one step. -/
theorem cutJoint_replace_within_bearer (al : Allowed W) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p))
    (hrest : ∀ (a c : T) (p : OPres W), p.Valid → a ≤ c → Lreg.Adm a c (fun _ => p))
    (κ : OPres W → Prop) (J : ILaw T (OPres W))
    (hJ : ∀ (a : T) (x : OPres W), (orgDyn al Lreg hunit).Φ x → κ x → J.Adm a a (fun _ => x))
    (hJrest : ∀ (a c : T) (x : OPres W), x.Valid → κ x → a ≤ c → J.Adm a c (fun _ => x))
    (hxfer : ∀ p q p' : OPres W, OEvent al p q → κ p → κ q → p'.Valid → κ p' →
      p'.bearer = p.bearer → ∃ q' : OPres W, OEvent al p' q' ∧ κ q' ∧ q'.bearer = q.bearer)
    {Y : Type} (Ro : Y → Y → Prop) (at' : Y → T × Bearer W) (o₀ o₁ : Y) (os : List Y) :
    CutJoint ((orgDyn al Lreg hunit).within κ J hJ) OPres.bearer Ro at' (o₀ :: o₁ :: os) ↔
      CutJoint (((orgDyn al Lreg hunit).within κ J hJ).bmach OPres.bearer) (fun β => β) Ro at'
        (o₀ :: o₁ :: os) :=
  cutJoint_replace_bmach (D := (orgDyn al Lreg hunit).within κ J hJ)
    (fun {a c p} h t h1 h2 => h.1.2.1 t h1 h2)
    (orgDyn_within_contSufficient_bearer al Lreg hunit hrest κ J hJ hJrest hxfer)
    (fun a c x hx hac => orgDyn_within_rest al Lreg hunit hrest κ J hJ hJrest a c x hx hac)
    Ro at' o₀ o₁ os

/-- **The faithful retention is continuation-sufficient in EVERY context**, under unique completion
(for any point condition and interval law).  The baseline: `retain` keeps the reference, hence every
value the context could read; this is no evidence that a smaller interface suffices. -/
theorem contSufficient_within_retain (hU : CompletionUnique W) (D : Dyn T (OPres W))
    (hΦ : ∀ x, D.Φ x → x.Valid) (κ : OPres W → Prop) (J : ILaw T (OPres W))
    (hJ : ∀ (a : T) (x : OPres W), D.Φ x → κ x → J.Adm a a (fun _ => x)) :
    ContSufficient (D.within κ J hJ) OPres.retain :=
  contSufficient_retain hU (D.within κ J hJ) (fun x hx => hΦ x hx.1)

end Org

/-! ## 5. Zero-length runs, and the admission event of the optional-member whole -/

section ZeroRun
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v}

/-- **A zero-length run is the identity or one event** when events cannot be chained: standing still
and then one event, or one event.  (Valid unit presents are runs; chained events are excluded by the
premise.) -/
theorem zero_run_cases {D : Dyn T V} (hno : ∀ x y z : V, D.E x y → D.E y z → False)
    {a : T} {x y : V} (r : Run D a a x y) : x = y ∨ D.E x y := by
  have key : ∀ {a c : T} {x y : V}, Run D a c x y → a = c → x = y ∨ D.E x y := by
    intro a c x y r
    induction r with
    | @seg a b p hab h => intro e; subst e; exact Or.inl rfl
    | ev h => intro _; exact Or.inr h
    | @seq a b c x y z r₁ r₂ ih₁ ih₂ =>
      intro e
      have h1 : a = b := tle_antisymm r₁.le (e ▸ r₂.le)
      have h2 : b = c := tle_antisymm r₂.le (e ▸ r₁.le)
      rcases ih₁ h1 with h | h
      · subst h
        exact ih₂ h2
      · rcases ih₂ h2 with h' | h'
        · subst h'
          exact Or.inr h
        · exact (hno x y z h h').elim
  exact key r rfl

end ZeroRun

namespace Opt3Spec
variable (P : Opt3Spec) (ini : P.D → Prop)

/-- An admission event goes from the organization without member `2` to the one with it. -/
theorem attach_event_G {p q : OPres P.whole} (h : OEvent (P.attachAllowed ini) p q) :
    p.G = false ∧ q.G = true := by
  obtain ⟨_, _, _, m, ⟨hG, hH, _, _⟩, _⟩ := h
  exact ⟨hG, hH⟩

/-- Admission events cannot be chained. -/
theorem attach_no_chain {p q r : OPres P.whole} (h₁ : OEvent (P.attachAllowed ini) p q)
    (h₂ : OEvent (P.attachAllowed ini) q r) : False := by
  have e₁ := (attach_event_G P ini h₁).2
  have e₂ := (attach_event_G P ini h₂).1
  rw [e₁] at e₂
  exact Bool.noConfusion e₂

end Opt3Spec

end ASIMath
