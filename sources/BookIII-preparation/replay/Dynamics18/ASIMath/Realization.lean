import ASIMath.Trace
import ASIMath.ChannelAssembly
import ASIMath.Rate
import ASIMath.MonotoneBalance

/-!
# ASIMath.Realization — structured realization of organized histories from member data and a driver

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-08 construction.  Generic over a functional organized whole (`ASIMath.Functional`); the only
analytic content is real-valued readouts.  No physics.

## What this file is for

MathDev-06 built histories of a functional whole from member data and a *prescribed inner reference*
(`ChannelFit`, `ChannelSeg`); MathDev-07 built them from member data and a *prescribed external drive* that
reads the shared response (`Feedback`).  The two constructions have the same shape and differ in exactly two
places: **what is read as the driver** (`x` against `x + h σ`) and **what pointwise solver supplies the formed
channel at a driver value** (a pooled equation `pool σ = tgt x` against the coupled equation
`pool σ = tgt (u − h σ)`).  Everything else — assembling a history from a bearer and a driver profile, its
determination, its rate regularity, fitting through a retained trace, lifting of events along an allowed data
transport, and the passage to Cascade's formed-relative continuation — is proved here **once**.

## The common construction

* `ChanRealizer F rd sg Dr m Λ b` — for ONE bearer `b` (organization and installed member data):
  a *pointwise realizer*.  The driver `rd : OChan → ℝ` is a readout of the shared channel `(x, σ)`; the
  admissible driver values are `Dr`.  A realizer supplies, for each `d ∈ Dr`, a channel `chan d` that is
  formed against `b`'s installed data (`formed`) and has driver `d` (`reads`); it records that a formed channel
  of `b` is **determined by its driver value** (`determ`: injectivity of `rd` on formed channels); and it
  records a *quantitative* bound `m |Δ sg| ≤ Λ |Δ d|` on the regularity readout `sg` (`rate`, `0 < m`).
  The realizer does not mention histories.
* `Functional.Driven F rd sg κ Dr m Λ` — a class `κ` of bearers each of which has a realizer.  It is a
  hypothesis on the member laws, discharged in `ChannelFit` (`Fits.toDriven`, driver `ex x`, `Dr = [0,∞)`) and
  in `Feedback` (`ConnFits.toDriven`, driver `ex x + h es σ`, `Dr` the supplied drive set).
* From `Driven`, with no premise about any whole history:
  `Driven.exists_seg` (a history with prescribed driver profile is *constructed* from member data, its
  regularity derived from `rate`), `Driven.unique` (determination by bearer and driver), `Driven.segFit`
  (profile-preserving fitting through the retained trace `(organization, driver)`), `Driven.evFit` (event
  lifting along an allowed data transport with entrant and class closure, `TransportClosed`).
* `CEvent al u` is the **driver-preserving event** (both presents formed, the readout `u` kept, borne data
  moved by an allowed transport).  The reference account's `OEvent` (inner reference kept) is `CEvent` for the
  readout `ex ∘ x` (`oevent_iff_cevent`); the feedback account's event is `CEvent` for `x + h σ`.  The two
  conventions differ in the readout they keep, not in the principle.

## Consequences at Cascade's interface

`traceFit_contSufficient` (in `Trace`) already turns `SegFit`/`EvFit` into continuation sufficiency; here
`Driven.segFit`/`Driven.evFit` supply both hypotheses for either readout, and `driven_backAtTargets`,
`driven_anchoredLifting` state the consequence as Cascade's formed-relative `StepsLiftAtTargets` / anchored route
lifting for the keyed trace `(organization, driver)`.  `krun_lift` keeps that key exactly: supplied segment
profiles and two-sided event readouts are kept, not merely the unkeyed output.

## Scope

`Driven` is a hypothesis on the member laws (a per-bearer compatibility structure: pointwise formed channels,
determination by driver, a rate bound).  Nothing here says it is necessary, that a driver exists, or that
the driver is intrinsic state: `rd` is a *readout*.  The class conditions on the context (`hK1`–`hK3`) and
the transport closure are supplied.  Uniqueness is for the channel at a driver value of a class bearer
(unique completions); no claim about nonunique witnesses (`WitnessCoordination`) is made.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

open ASIMath.Move

universe u v w

noncomputable section

/-! ## Retained traces up to an injective recoding -/

section Comp

variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {K K' : Type w} {D : Dyn T V}
  {π : V → K}

/-- Specified-trace fitting for a recoding `g ∘ π` of the retained value gives it for `π` when `g` is
injective (equal recoded traces are equal traces). -/
theorem segFit_of_comp {g : K → K'} (hg : Function.Injective g) (h : SegFit D (fun v => g (π v))) :
    SegFit D π := by
  intro a c p hac hp x' hx' hπ
  obtain ⟨p', hp', e, hag⟩ := h hac hp x' hx' (congrArg g hπ)
  exact ⟨p', hp', e, fun t h1 h2 => hg (hag t h1 h2)⟩

/-- The same for event fitting. -/
theorem evFit_of_comp {g : K → K'} (hg : Function.Injective g) (h : EvFit D (fun v => g (π v))) :
    EvFit D π := by
  intro x y x' hE hx' hπ
  obtain ⟨y', hE', hy⟩ := h hE hx' (congrArg g hπ)
  exact ⟨y', hE', hg hy⟩

end Comp

/-! ## The driver-preserving event and its dynamics -/

section ConnDyn

variable {T : Type u} [LE T] [Std.IsLinearOrder T] {W : OWhole}

/-- **The driver-preserving event.**  Both presents formed, the readout `u` kept (`u q = u p`), and the
borne condition moves by an allowed transport.  Nothing else is carried: the shared channel is
re-established by formation against the kept readout, so everything the readout does not fix may jump.
With `u = ex ∘ x` this is the reference account's `OEvent` (`oevent_iff_cevent`); with `u = ex x + h es σ` it
is the feedback account's event. -/
def CEvent (al : Allowed W) (u : OPres W → ℝ) (p q : OPres W) : Prop :=
  p.Valid ∧ q.Valid ∧ u q = u p ∧ ∃ m : Mv W.os W.St p.G q.G, al p.G q.G m ∧ Tr m p.a q.a

theorem CEvent.valid {al : Allowed W} {u : OPres W → ℝ} {p q : OPres W} (h : CEvent al u p q) :
    p.Valid ∧ q.Valid := ⟨h.1, h.2.1⟩

/-- **The driver-preserving dynamics of an organized whole**: the segments of `orgDyn` (formed throughout,
bearer constant, regularity law) and the driver-preserving event. -/
def connDyn (al : Allowed W) (u : OPres W → ℝ) (Lreg : ILaw T (OPres W))
    (hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)) : Dyn T (OPres W) where
  L := (orgDyn al Lreg hunit).L
  Φ := OPres.Valid
  E := CEvent al u
  formed := (orgDyn al Lreg hunit).formed
  unit := (orgDyn al Lreg hunit).unit
  ev_valid := fun h => h.valid

/-- The driver-preserving dynamics has the segments of `orgDyn`. -/
theorem connDyn_L (al : Allowed W) (u : OPres W → ℝ) (Lreg : ILaw T (OPres W)) {hunit} :
    (connDyn al u Lreg hunit).L = (orgDyn al Lreg hunit).L := rfl

/-- **The reference event is the driver-preserving event for the readout `ex ∘ x`.**  (`ex` is an
equivalence, so keeping `ex x` is keeping `x`.) -/
theorem oevent_iff_cevent {ex : W.X ≃ ℝ} (al : Allowed W) (p q : OPres W) :
    OEvent al p q ↔ CEvent al (fun r : OPres W => ex r.x) p q := by
  constructor
  · rintro ⟨hp, hq, hx, rest⟩
    exact ⟨hp, hq, congrArg ex hx, rest⟩
  · rintro ⟨hp, hq, hx, rest⟩
    exact ⟨hp, hq, ex.injective hx, rest⟩

/-- **The reference dynamics and the driver-preserving dynamics read at `ex ∘ x` have the same runs**, also
inside any context.  The two accounts differ in the *readout kept at events*, and for the readout `ex ∘ x`
they coincide. -/
theorem run_within_oevent_iff_cevent {ex : W.X ≃ ℝ} (al : Allowed W) (Lreg : ILaw T (OPres W))
    {hunit : ∀ (a : T) (p : OPres W), p.Valid → Lreg.Adm a a (fun _ => p)}
    {K : OPres W → Prop} {J : ILaw T (OPres W)} {hJ} {a c : T} {x y : OPres W} :
    Run ((orgDyn al Lreg hunit).within K J hJ) a c x y ↔
      Run ((connDyn al (fun r : OPres W => ex r.x) Lreg hunit).within K J hJ) a c x y := by
  constructor
  · intro r
    refine Run.map_dyn (D := (orgDyn al Lreg hunit).within K J hJ)
      (D' := (connDyn al (fun r : OPres W => ex r.x) Lreg hunit).within K J hJ)
      (fun h => h) ?_ r
    intro x y h
    exact ⟨(oevent_iff_cevent (ex := ex) al x y).1 h.1, h.2⟩
  · intro r
    refine Run.map_dyn (D' := (orgDyn al Lreg hunit).within K J hJ)
      (D := (connDyn al (fun r : OPres W => ex r.x) Lreg hunit).within K J hJ)
      (fun h => h) ?_ r
    intro x y h
    exact ⟨(oevent_iff_cevent (ex := ex) al x y).2 h.1, h.2⟩

end ConnDyn

/-! ## The pointwise realizer -/

namespace Functional

variable {W : OWhole} (F : Functional W)

/-- A formed present's own channel is `ChanOk` against its own installed data. -/
theorem chanOk_of_valid {q : OPres W} (hq : q.Valid) : F.ChanOk q.G q.a q.chan := by
  refine (F.valid_assemble_iff q.G q.a q.chan).1 ?_
  rw [← F.eq_assemble hq]
  exact hq

/-- The channel of a formed present is `ChanOk` against any bearer equal to its own. -/
theorem chanOk_of_bearer_eq {p q : OPres W} (hq : q.Valid) (hb : p.bearer = q.bearer) :
    F.ChanOk p.G p.a q.chan := by
  rcases p with ⟨G, x, a, σ, r⟩
  rcases q with ⟨G', x', a', σ', r'⟩
  simp only [OPres.bearer, Sigma.mk.injEq] at hb
  obtain ⟨rfl, ha⟩ := hb
  have ha := eq_of_heq ha
  subst ha
  exact F.chanOk_of_valid hq

/-- **A pointwise channel realizer for one bearer** (see the module header).  `rd` is the driver readout,
`sg` the regularity readout of the shared assignment, `Dr` the admissible driver values. -/
structure ChanRealizer (rd sg : OChan W → ℝ) (Dr : ℝ → Prop) (m Λ : ℝ) (b : Bearer W) where
  /-- the formed channel at a driver value -/
  chan : ℝ → OChan W
  /-- the quantitative slope is positive -/
  pos : 0 < m
  /-- the channel at an admissible driver value is formed against the bearer's installed data -/
  formed : ∀ d, Dr d → F.ChanOk b.1 b.2 (chan d)
  /-- ... and reads that driver value -/
  reads : ∀ d, Dr d → rd (chan d) = d
  /-- formed channels of the bearer are determined by their driver value -/
  determ : ∀ {c c' : OChan W}, F.ChanOk b.1 b.2 c → F.ChanOk b.1 b.2 c' → rd c = rd c' → c = c'
  /-- the regularity readout depends on the driver at the bounded rate `m |Δ sg| ≤ Λ |Δ d|` -/
  rate : ∀ d d', Dr d → Dr d' → m * |sg (chan d) - sg (chan d')| ≤ Λ * |d - d'|

/-- **The driven compatibility structure**: every bearer of the class `κ` has a pointwise realizer. -/
def Driven (rd sg : OChan W → ℝ) (κ : Bearer W → Prop) (Dr : ℝ → Prop) (m Λ : ℝ) : Prop :=
  ∀ b : Bearer W, κ b → Nonempty (F.ChanRealizer rd sg Dr m Λ b)

variable {F}
variable {rd sg : OChan W → ℝ} {κ : Bearer W → Prop} {Dr : ℝ → Prop} {m Λ : ℝ}

/-- A rate transfer: a bound `m x ≤ Λ y` with `y ≤ ρu dd` and `Λ ρu ≤ m ρσ` gives `x ≤ ρσ dd`. -/
theorem rate_transfer {x y dd ρu ρσ : ℝ} (hm : 0 < m) (hΛ : 0 ≤ Λ) (hρ : Λ * ρu ≤ m * ρσ)
    (hd : 0 ≤ dd) (hr : m * x ≤ Λ * y) (hy : y ≤ ρu * dd) : x ≤ ρσ * dd := by
  have h1 : Λ * y ≤ Λ * (ρu * dd) := mul_le_mul_of_nonneg_left hy hΛ
  have h2 : Λ * (ρu * dd) ≤ m * ρσ * dd := by
    have := mul_le_mul_of_nonneg_right hρ hd
    linarith
  have h3 : m * x ≤ m * (ρσ * dd) := by nlinarith
  exact le_of_mul_le_mul_left h3 hm

/-! ### Histories from member data and a driver profile -/

/-- **A history built from member data and a driver profile.**  For every bearer of the class and every
driver profile `d` with values in `Dr` and drift at most `ρu` (with `Λ ρu ≤ m ρσ`) there is a segment of the
organized dynamics whose driver trace is `d`.  At each instant the shared channel is the bearer's realizer
at `d t`; its rate regularity is *derived* from the realizer's `rate`, and nothing about a previously formed
history is assumed. -/
theorem Driven.exists_seg (hD : F.Driven rd sg κ Dr m Λ) (hΛ : 0 ≤ Λ) {ρσ ρu : ℝ}
    (hρ : Λ * ρu ≤ m * ρσ) {al : Allowed W}
    (hunit : ∀ (a : ℝ) (p : OPres W), p.Valid →
      (RBoundLaw (fun p : OPres W => sg p.chan) ρσ).Adm a a (fun _ => p))
    (b : Bearer W) (hκ : κ b) {a c : ℝ} (d : ℝ → ℝ)
    (hDr : ∀ t, a ≤ t → t ≤ c → Dr (d t))
    (hdr : ∀ s t, a ≤ s → s ≤ t → t ≤ c → |d t - d s| ≤ ρu * (t - s)) :
    ∃ p : ℝ → OPres W,
      (orgDyn al (RBoundLaw (fun p : OPres W => sg p.chan) ρσ) hunit).L.Adm a c p ∧
      ∀ t, a ≤ t → t ≤ c → (p t).bearer = b ∧ rd (p t).chan = d t := by
  obtain ⟨R⟩ := hD b hκ
  refine ⟨F.fnSeg b.1 b.2 (fun t => R.chan (d t)), ?_, fun t h1 h2 => ⟨rfl, R.reads _ (hDr t h1 h2)⟩⟩
  refine (F.orgDyn_fnSeg_iff (al := al) b.1 b.2 (fun t => R.chan (d t))).2
    ⟨fun t h1 h2 => R.formed _ (hDr t h1 h2), ?_⟩
  intro s t hs hst ht
  have hd0 : 0 ≤ t - s := by linarith
  have hy : |d t - d s| ≤ ρu * (t - s) := hdr s t hs hst ht
  have hr := R.rate (d t) (d s) (hDr t (le_trans hs hst) ht) (hDr s hs (le_trans hst ht))
  have key : |sg (R.chan (d t)) - sg (R.chan (d s))| ≤ ρσ * (t - s) :=
    rate_transfer R.pos hΛ hρ hd0 hr hy
  have h7 := abs_le.1 key
  show sg (R.chan (d t)) - sg (R.chan (d s)) ≤ ρσ * (t - s) ∧
    sg (R.chan (d s)) - sg (R.chan (d t)) ≤ ρσ * (t - s)
  constructor <;> linarith [h7.1, h7.2]

/-- **Determination by bearer and driver**: formed presents of a bearer of the class with the same driver
value are equal.  The shared channel and the member responses are determined by the member data and the
driver. -/
theorem Driven.unique (hD : F.Driven rd sg κ Dr m Λ) {q q' : OPres W} (hq : q.Valid)
    (hq' : q'.Valid) (hb : q.bearer = q'.bearer) (hκ : κ q.bearer) (hd : rd q.chan = rd q'.chan) :
    q = q' := by
  obtain ⟨R⟩ := hD q.bearer hκ
  have hc : F.ChanOk q.bearer.1 q.bearer.2 q.chan := F.chanOk_of_valid hq
  have hc' : F.ChanOk q.bearer.1 q.bearer.2 q'.chan := F.chanOk_of_bearer_eq hq' hb
  exact F.eq_of_chan hq hq' hb (R.determ hc hc' hd)

/-! ### Fitting through the retained trace `(organization, driver)` -/

/-- **Profile-preserving fitting, once.**  In the dynamics of the organized whole with regularity `sg`
rate-bounded by `ρσ`, restricted to a point condition `K` and a context `J` that reads only the retained
trace `(organization, driver)` (drift bound `ρu`, `Λ ρu ≤ m ρσ`), every segment `p` and every formed start `x'`
of the class with the same retained value admit a segment from `x'` with the same retained trace.  The
transferred segment is built from the starting present's own installed data and the driver profile.

The point condition `K` is *supplied*: `hK1` it implies bearer-class membership, `hK2` it gives an admissible
driver value on formed presents, `hK3` it is determined by bearer-class membership and the driver value. -/
theorem Driven.segFit (hD : F.Driven rd sg κ Dr m Λ) (hΛ : 0 ≤ Λ) {ρσ ρu : ℝ}
    (hρ : Λ * ρu ≤ m * ρσ) {al : Allowed W}
    {hunit : ∀ (a : ℝ) (p : OPres W), p.Valid →
      (RBoundLaw (fun p : OPres W => sg p.chan) ρσ).Adm a a (fun _ => p)}
    {K : OPres W → Prop}
    (hK1 : ∀ p, K p → κ p.bearer)
    (hK2 : ∀ p : OPres W, p.Valid → K p → Dr (rd p.chan))
    (hK3 : ∀ p q : OPres W, K p → κ q.bearer → rd p.chan = rd q.chan → K q)
    {J : ILaw ℝ (OPres W)} {hJ}
    (hJ' : ∀ {a c : ℝ} {p p' : ℝ → OPres W},
      Agree a c (fun t => ((p' t).G, rd (p' t).chan)) (fun t => ((p t).G, rd (p t).chan)) →
        J.Adm a c p → J.Adm a c p')
    (hdrift : ∀ {a c : ℝ} {p : ℝ → OPres W}, J.Adm a c p → ∀ s t, a ≤ s → s ≤ t → t ≤ c →
      |rd (p t).chan - rd (p s).chan| ≤ ρu * (t - s)) :
    SegFit ((orgDyn al (RBoundLaw (fun p : OPres W => sg p.chan) ρσ) hunit).within K J hJ)
      (fun p : OPres W => (p.G, rd p.chan)) := by
  intro a c p hac hp x' hx' hπ
  obtain ⟨⟨hv, hbc, hreg⟩, hKp, hJp⟩ := hp
  obtain ⟨hx'v, hKx'⟩ := hx'
  have hπ1 : x'.G = (p a).G := congrArg Prod.fst hπ
  have hπ2 : rd x'.chan = rd (p a).chan := congrArg Prod.snd hπ
  have hG : ∀ t, a ≤ t → t ≤ c → (p t).G = (p a).G := fun t h1 h2 =>
    congrArg Sigma.fst (hbc t h1 h2)
  obtain ⟨p', hp', hp'b⟩ := hD.exists_seg hΛ hρ (al := al) hunit x'.bearer (hK1 _ hKx') (a := a) (c := c)
    (fun t => rd (p t).chan) (fun t h1 h2 => hK2 _ (hv t h1 h2) (hKp t h1 h2))
    (fun s t hs hst ht => hdrift hJp s t hs hst ht)
  have hdp' : ∀ t, a ≤ t → t ≤ c → rd (p' t).chan = rd (p t).chan :=
    fun t h1 h2 => (hp'b t h1 h2).2
  have hκb : ∀ t, a ≤ t → t ≤ c → κ (p' t).bearer := fun t h1 h2 => by
    rw [(hp'b t h1 h2).1]; exact hK1 _ hKx'
  have hag : Agree a c (fun t => ((p' t).G, rd (p' t).chan)) (fun t => ((p t).G, rd (p t).chan)) := by
    intro t h1 h2
    refine Prod.ext ?_ (hdp' t h1 h2)
    show (p' t).G = (p t).G
    rw [show (p' t).G = x'.G from congrArg Sigma.fst (hp'b t h1 h2).1, hπ1, hG t h1 h2]
  refine ⟨p', ⟨hp', fun t h1 h2 => hK3 (p t) (p' t) (hKp t h1 h2) (hκb t h1 h2) (hdp' t h1 h2).symm,
    hJ' hag hJp⟩, ?_, hag⟩
  exact hD.unique (hp'.1 a (tle_refl a) hac) hx'v (hp'b a (tle_refl a) hac).1 (hκb a (tle_refl a) hac)
    ((hdp' a (tle_refl a) hac).trans hπ2.symm)

/-! ### Events: lifting along an allowed data transport -/

/-- **Transport closure.**  Every allowed move that can be applied from a bearer of the class has a lawful
transported bearer that is again in the class: the entrant and class conditions the connection requires.
It is supplied by the consumer; no entrant is assumed admissible. -/
def TransportClosed (al : Allowed W) (κ : Bearer W → Prop) : Prop :=
  ∀ {G H : W.O} (m : Mv W.os W.St G H), al G H m → ∀ a₁ : Asg W.St (W.mem G), κ ⟨G, a₁⟩ →
    ∃ a₂ : Asg W.St (W.mem H), Tr m a₁ a₂ ∧ κ ⟨H, a₂⟩

/-- **Event lifting, once.**  A driver-preserving event of the class transfers to every formed present of the
class with the same organization and driver value: the same allowed move is applied to the new present's own
installed data (`TransportClosed` gives the lawful transported data and its class membership), and the new
shared channel is the transported bearer's realizer at the **kept driver value**.  Both presents are formed
and both sides' readouts are those of the supplied event; nothing is assumed about the shared channel across
the event, which may jump. -/
theorem Driven.evFit (hD : F.Driven rd sg κ Dr m Λ) {al : Allowed W} (hT : TransportClosed al κ)
    {K : OPres W → Prop}
    (hK1 : ∀ p, K p → κ p.bearer)
    (hK2 : ∀ p : OPres W, p.Valid → K p → Dr (rd p.chan))
    (hK3 : ∀ p q : OPres W, K p → κ q.bearer → rd p.chan = rd q.chan → K q)
    {Lreg : ILaw ℝ (OPres W)} {hunit} {J : ILaw ℝ (OPres W)} {hJ} :
    EvFit ((connDyn al (fun p : OPres W => rd p.chan) Lreg hunit).within K J hJ)
      (fun p : OPres W => (p.G, rd p.chan)) := by
  intro x y x' hE hx' hπ
  obtain ⟨⟨hxv, hyv, hdy, m, hm, tr⟩, hKx, hKy⟩ := hE
  obtain ⟨hx'v, hKx'⟩ := hx'
  have hG : x'.G = x.G := congrArg Prod.fst hπ
  have hd' : rd x'.chan = rd x.chan := congrArg Prod.snd hπ
  rcases x' with ⟨G', x1, a', σ', r'⟩
  simp only at hG
  subst hG
  obtain ⟨a₂, tr', hκ₂⟩ := hT m hm a' (hK1 _ hKx')
  obtain ⟨R⟩ := hD ⟨y.G, a₂⟩ hκ₂
  have hDr : Dr (rd (⟨x.G, x1, a', σ', r'⟩ : OPres W).chan) := hK2 _ hx'v hKx'
  have hy'v : (F.assemble y.G a₂ (R.chan (rd (⟨x.G, x1, a', σ', r'⟩ : OPres W).chan))).Valid :=
    (F.valid_assemble_iff _ _ _).2 (R.formed _ hDr)
  have hy'd : rd (F.assemble y.G a₂ (R.chan (rd (⟨x.G, x1, a', σ', r'⟩ : OPres W).chan))).chan =
      rd (⟨x.G, x1, a', σ', r'⟩ : OPres W).chan := R.reads _ hDr
  refine ⟨F.assemble y.G a₂ (R.chan (rd (⟨x.G, x1, a', σ', r'⟩ : OPres W).chan)),
    ⟨⟨hx'v, hy'v, hy'd, m, hm, tr'⟩, hKx', ?_⟩, ?_⟩
  · exact hK3 _ _ hKx' hκ₂ hy'd.symm
  · refine Prod.ext rfl ?_
    show rd (F.assemble y.G a₂ _).chan = rd y.chan
    rw [hy'd]
    exact hd'.trans hdy.symm

/-- **Event lifting for the reference dynamics `orgDyn` (event `OEvent`, inner reference kept)** from a
`Driven` structure whose driver readout is `ex ∘ x`: the common `Driven.evFit` (the reference event is the
driver-preserving event for that readout, `oevent_iff_cevent`), restated for the retained trace
`(organization, x)`. -/
theorem Driven.evFit_ref {ex : W.X ≃ ℝ} (hD : F.Driven (fun c : OChan W => ex c.x) sg κ Dr m Λ)
    {al : Allowed W} (hT : TransportClosed al κ) {K : OPres W → Prop}
    (hK1 : ∀ p, K p → κ p.bearer)
    (hK2 : ∀ p : OPres W, p.Valid → K p → Dr (ex p.x))
    (hK3 : ∀ p q : OPres W, K p → κ q.bearer → ex p.x = ex q.x → K q)
    {Lreg : ILaw ℝ (OPres W)} {hunit} {J : ILaw ℝ (OPres W)} {hJ} :
    EvFit ((orgDyn al Lreg hunit).within K J hJ) (fun p : OPres W => (p.G, p.x)) := by
  apply evFit_of_comp (g := fun k : W.O × W.X => (k.1, ex k.2))
    (by
      rintro ⟨o, x⟩ ⟨o', x'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hx⟩ := h
      exact congrArg _ (ex.injective hx))
  have hEF : EvFit ((connDyn al (fun p : OPres W => ex p.x) Lreg hunit).within K J hJ)
      (fun p : OPres W => (p.G, ex p.x)) :=
    hD.evFit (al := al) hT hK1 hK2 hK3 (Lreg := Lreg) (hunit := hunit) (J := J) (hJ := hJ)
  intro x y x' hE hx' hπ
  obtain ⟨hEo, hKx, hKy⟩ := hE
  obtain ⟨y', ⟨hEc, hKx', hKy'⟩, hy'⟩ :=
    hEF ⟨(oevent_iff_cevent (ex := ex) al x y).1 hEo, hKx, hKy⟩ hx' hπ
  exact ⟨y', ⟨(oevent_iff_cevent (ex := ex) al x' y').2 hEc, hKx', hKy'⟩, hy'⟩

end Functional

/-! ## Consequences at Cascade's formed-relative interface -/

section CascadeInterface

open Cascade.Coarsening

variable {T V K : Type u} [LE T] [Std.IsLinearOrder T]

/-- **Fitting is Cascade's formed-relative `StepsLiftAtTargets`** for the keyed timed trace: whenever a dynamics
fits a retained trace through both segments and events (`Driven.segFit`, `Driven.evFit` give both, in either
driver convention), a formed start with the right retained value continues a boundary-level run step to the
same boundary target (the key is kept at the end; profile and event readouts are kept by `krun_lift`).  This is the *chosen-start continuation* guarantee in Cascade's own vocabulary; it
is the formed-relative statement, not unrestricted `StepsLift`. -/
theorem driven_backAtTargets {D : Dyn T V} {π : V → K} (hs : SegFit D π) (he : EvFit D π) :
    RestrictedStepsLift.StepsLiftAtTargets (timedBoundary π) (RunRel D) :=
  (contSufficient_iff_backAtTargets D π).1 (traceFit_contSufficient hs he)

/-- The same guarantee as **anchored route lifting** from every formed present. -/
theorem driven_anchoredLifting {D : Dyn T V} {π : V → K} (hs : SegFit D π) (he : EvFit D π) :
    AnchoredLifting D π :=
  (contSufficient_iff_anchoredLifting D π).1 (traceFit_contSufficient hs he)

end CascadeInterface

/-! ## A segment–event–segment realization with its shared presents exposed -/

section SegEvtSeg

variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v}

/-- **A realization of `segment ; event ; segment` that exposes its witnesses.**  The first segment `p` starts
at `x`; the event relates the present `p e` to the intermediate present `z`; the second segment `q` starts at
that same `z` and ends at `y`.  The shared presents `p e`, `z`, `q c` are the ones of the run; they are not
independent existentials. -/
structure SegEvtSeg (D : Dyn T V) (a e c : T) (x y : V) where
  p : T → V
  q : T → V
  z : V
  hae : a ≤ e
  hec : e ≤ c
  adm₁ : D.L.Adm a e p
  start : p a = x
  event : D.E (p e) z
  adm₂ : D.L.Adm e c q
  join : q e = z
  finish : q c = y

/-- **The realization is an actual `Run`, built from its own pieces.** -/
theorem SegEvtSeg.run {D : Dyn T V} {a e c : T} {x y : V} (w : SegEvtSeg D a e c x y) :
    Run D a c x y := by
  have r1 : Run D a e x (w.p e) := by
    have := Run.seg w.hae w.adm₁
    rwa [w.start] at this
  have r3 : Run D e c w.z y := by
    have := Run.seg w.hec w.adm₂
    rwa [w.join, w.finish] at this
  exact Run.seq (Run.seq r1 (Run.ev w.event)) r3

/-- **A `Realizes` of three chained pieces is a `SegEvtSeg` with the same witnesses**, with the supplied
retained profiles and event readouts attached to *those* witnesses. -/
theorem SegEvtSeg.of_realizes {K : Type w} {D : Dyn T V} {π : V → K} {a e c : T} {qa qb : T → K}
    {k l : K} {x y : V}
    (h : Realizes D π [KPiece.seg a e qa, KPiece.evt e k l, KPiece.seg e c qb] x y) :
    ∃ w : SegEvtSeg D a e c x y,
      Agree a e (fun t => π (w.p t)) qa ∧ π (w.p e) = k ∧ π w.z = l ∧ Agree e c (fun t => π (w.q t)) qb := by
  obtain ⟨p, hae, hp, hpa, hag1, z, hE, hk, hl, q, hec, hq, hqe, hag2, hy⟩ := h
  obtain ⟨hyq, _⟩ := hy
  exact ⟨⟨p, q, z, hae, hec, hp, hpa, hE, hq, hqe, hyq⟩, hag1, hk, hl, hag2⟩

end SegEvtSeg

end

end ASIMath
