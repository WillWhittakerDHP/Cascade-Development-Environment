import ASIMath.TimedInput.Feedback
import ASIMath.TimedInput.Translate
import ASIMath.ChannelFit
import ASIMath.OptionalRealization

/-!
# ASIMath.TimedInput.Profile — profile-driven commands realized from the common `Driven` mathematics

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 continuation.  Real time (Mathlib, pinned `v4.35.0`).  Generic over an optional-member whole
(`Opt3Spec`) with a functional structure and ANY `Functional.Driven` realizer; no physics.

## One setup for both inherited realizer families

`DSetup P` carries a driver readout `rd`, a regularity readout `sg`, a `Driven` structure `drv` for them, a class
`κ` of bearers, a point condition `K` of the context (with the three inherited compatibility clauses
`hK1`–`hK3` of `Driven.segFit`/`evFit` and a fourth, `hK4`, that lets constructed presents enter it), a drive
corridor `[lo, hi]` with `0 ≤ lo` and `Λ hi ≤ m ρσ`, and the admission entrant (`ini e`, `hent`) with class
inhabitation.  Its context `ctx` is the driver-preserving dynamics `connDyn` (keep the driver readout across
admission) restricted to `K` under the corridor; its key is *(organization, driver)*.

* `DSetup.ofFits` — the **reference** adapter: `Fits.toDriven` (driver = inner reference `ex x`, `Dr = [0,∞)`).  Its
  event is the reference event `OEvent` up to runs (`run_within_oevent_iff_cevent`).
* `DSetup.ofSetup` — the **feedback** adapter: `ConnFits.toDriven` (driver `ex x + h es σ`); for a v3 `Setup S`,
  `(ofSetup S).ctx = S.ctx` and `(ofSetup S).key = S.key` by `rfl`.

Fitting is the common `Driven.segFit`/`Driven.evFit`; segments are built by `Driven.exists_seg`; the admission event is
**constructed** (`exists_admit`) from the attachment move's transport closure and the realizer at the kept driver.

## Profile commands

The command account `profAcc Dr` has states *(organization, driver value)* and commands `follow f` (follow the
supplied profile `f`, given in **relative time** `θ ∈ [0,1]`) and `admit`.  Its discrete step links the label to the
reached state: `follow f` needs `f 0 = u` and reaches `f 1`.  The **timing contract** `Ok` asks a positive duration
`d`, `f θ ∈ Dr` on `[0,1]`, and the corridor in absolute time: `lo d (θ'−θ) ≤ f θ' − f θ ≤ hi d (θ'−θ)`.  The supplied
segment over `[t, t+d]` reads `f ((τ − t)/d)` (`relTime_*` prove the translation).  Admission is the inherited
instantaneous event.  `krun` constructs every base witness; `prof_timed_run` is the bridge for any admissible
profile.  Linear ramps are the instance `rampCmd` and the v3 account embeds (`v3_embeds`).

## Response questions need the bearer

`bkey p = (bearer, driver)`.  In the class, presents are determined by bearer and driver (`Driven.unique`), so the
context fits `bkey` (`segFit_bkey`, `evFit_bkey`), and it still does after adding ANY point condition on presents
(`segFit_bkey_within`, `evFit_bkey_within`) — e.g. a condition on the shared response.  The driver-level key
`(organization, driver)` does not support such questions in general: see the thermal limit in
`ASIInterp.TimedInputCompositionThermal`.

Scope.  Supplied: `Driven`, class/context clauses, entrant, inhabitation, corridor.  Only `follow` profiles and the
one admission are commands; no removal, rewiring or duration-bearing admission.  `hK1`, `hK2`, `hK4` force `K` to be
exactly class membership with an admissible driver on formed presents (it is a class filter, not a free context
condition; free point conditions are added with `within`, e.g. `segFit_bkey_within`).  With `0 ≤ lo` every admissible
profile is nondecreasing in time; `0 < lo` (as in both consumers) forbids rest.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.Move ASIMath.RMoore

noncomputable section

/-- **The selected class, over any `Driven` realizer.** -/
structure DSetup (P : Opt3Spec) where
  F : Functional P.whole
  rd : OChan P.whole → ℝ
  sg : OChan P.whole → ℝ
  κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop
  Dr : ℝ → Prop
  m : ℝ
  Λ : ℝ
  ρσ : ℝ
  lo : ℝ
  hi : ℝ
  ini : P.D → Prop
  e : P.D
  K : OPres P.whole → Prop
  /-- the realizer structure of the member laws on the class -/
  drv : F.Driven rd sg κ Dr m Λ
  hΛ : 0 ≤ Λ
  hρ : Λ * hi ≤ m * ρσ
  hlo : 0 ≤ lo
  he : ini e
  hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩
  inhab : ∃ a₀ : Asg P.whole.St (P.whole.mem false), κ ⟨false, a₀⟩
  hK1 : ∀ p, K p → κ p.bearer
  hK2 : ∀ p : OPres P.whole, p.Valid → K p → Dr (rd p.chan)
  hK3 : ∀ p q : OPres P.whole, K p → κ q.bearer → rd p.chan = rd q.chan → K q
  hK4 : ∀ p : OPres P.whole, κ p.bearer → Dr (rd p.chan) → K p

namespace DSetup

variable {P : Opt3Spec} (S : DSetup P)

/-- The driver readout of a present. -/
abbrev u (p : OPres P.whole) : ℝ := S.rd p.chan

/-- The driver-level key: organization and driver. -/
abbrev key (p : OPres P.whole) : Bool × ℝ := (p.G, S.rd p.chan)

theorem hunit : ∀ (a : ℝ) (p : OPres P.whole), p.Valid →
    (RBoundLaw (fun p : OPres P.whole => S.sg p.chan) S.ρσ).Adm a a (fun _ => p) :=
  fun a p _ => rbound_unit _ _ a p

/-- The driver-preserving dynamics of the whole. -/
def base : Dyn ℝ (OPres P.whole) :=
  connDyn (P.attachAllowed S.ini) (fun p : OPres P.whole => S.rd p.chan)
    (RBoundLaw (fun p : OPres P.whole => S.sg p.chan) S.ρσ) S.hunit

/-- **The context**: the driver-preserving dynamics in `K`, under the driver corridor. -/
def ctx : Dyn ℝ (OPres P.whole) :=
  S.base.within S.K (CorridorLaw (fun p : OPres P.whole => S.rd p.chan) S.lo S.hi)
    (fun a x _ _ => CorridorLaw.unit a x)

/-- Fitting for the driver-level key (common `Driven.segFit`). -/
theorem segFit : SegFit S.ctx S.key :=
  S.drv.segFit S.hΛ S.hρ (al := P.attachAllowed S.ini) (hunit := S.hunit) S.hK1 S.hK2 S.hK3
    (J := CorridorLaw (fun p : OPres P.whole => S.rd p.chan) S.lo S.hi) (hJ := fun a x _ _ => CorridorLaw.unit a x)
    (fun {a c p p'} hag h => CorridorLaw.reads_trace (fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)) h)
    (fun {a c p} h s t hs hst ht => CorridorLaw.abs_drift S.hlo h hs hst ht)

/-- Event fitting for the driver-level key (common `Driven.evFit`, attachment transport closure). -/
theorem evFit : EvFit S.ctx S.key :=
  S.drv.evFit (P.transportClosed S.ini S.e S.he S.hent) S.hK1 S.hK2 S.hK3

/-- A class bearer in each organization. -/
theorem bearer (G : Bool) : ∃ b : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)), b.1 = G ∧ S.κ b := by
  obtain ⟨a₀, h₀⟩ := S.inhab
  cases G with
  | false => exact ⟨⟨false, a₀⟩, rfl, h₀⟩
  | true => exact ⟨⟨true, P.extend a₀ S.e⟩, rfl, S.hent a₀ h₀⟩

/-- **A segment of the context with a prescribed driver profile**, built by `Driven.exists_seg` from a class bearer
of organization `G`, keeping the bearer. -/
theorem exists_seg_bearer (b : Σ G : Bool, Asg P.whole.St (P.whole.mem G)) (hκ : S.κ b) {a c : ℝ}
    (dprof : ℝ → ℝ) (hDr : ∀ τ, a ≤ τ → τ ≤ c → S.Dr (dprof τ))
    (hcor : ∀ s τ, a ≤ s → s ≤ τ → τ ≤ c →
      S.lo * (τ - s) ≤ dprof τ - dprof s ∧ dprof τ - dprof s ≤ S.hi * (τ - s)) :
    ∃ p : ℝ → OPres P.whole, S.ctx.L.Adm a c p ∧
      ∀ τ, a ≤ τ → τ ≤ c → (p τ).bearer = b ∧ S.u (p τ) = dprof τ := by
  obtain ⟨p, hp, hpb⟩ := S.drv.exists_seg S.hΛ S.hρ (al := P.attachAllowed S.ini) S.hunit b hκ
    (a := a) (c := c) dprof hDr
    (fun s τ hs hst ht => by
      have := hcor s τ hs hst ht
      have h0 : 0 ≤ S.lo * (τ - s) := mul_nonneg S.hlo (by linarith)
      rw [abs_of_nonneg (by linarith)]
      exact this.2)
  refine ⟨p, ⟨hp, fun τ h1 h2 => ?_, ?_⟩, hpb⟩
  · refine S.hK4 _ ?_ ?_
    · rw [(hpb τ h1 h2).1]; exact hκ
    · rw [(hpb τ h1 h2).2]; exact hDr τ h1 h2
  · intro s τ hs hst ht
    show S.lo * (τ - s) ≤ S.rd (p τ).chan - S.rd (p s).chan ∧ S.rd (p τ).chan - S.rd (p s).chan ≤ S.hi * (τ - s)
    rw [(hpb s hs (le_trans hst ht)).2, (hpb τ (le_trans hs hst) ht).2]
    exact hcor s τ hs hst ht

theorem exists_seg (G : Bool) {a c : ℝ} (dprof : ℝ → ℝ) (hDr : ∀ τ, a ≤ τ → τ ≤ c → S.Dr (dprof τ))
    (hcor : ∀ s τ, a ≤ s → s ≤ τ → τ ≤ c →
      S.lo * (τ - s) ≤ dprof τ - dprof s ∧ dprof τ - dprof s ≤ S.hi * (τ - s)) :
    ∃ p : ℝ → OPres P.whole, S.ctx.L.Adm a c p ∧
      ∀ τ, a ≤ τ → τ ≤ c → (p τ).G = G ∧ S.u (p τ) = dprof τ := by
  obtain ⟨b, hbG, hκ⟩ := S.bearer G
  obtain ⟨p, hp, hpb⟩ := S.exists_seg_bearer b hκ dprof hDr hcor
  exact ⟨p, hp, fun τ h1 h2 => ⟨by rw [show (p τ).G = (p τ).bearer.1 from rfl, (hpb τ h1 h2).1, hbG],
    (hpb τ h1 h2).2⟩⟩

/-- A formed present of the context with every admissible key. -/
theorem exists_formed_start (G : Bool) {u₀ : ℝ} (hu : S.Dr u₀) :
    ∃ x : OPres P.whole, S.ctx.Φ x ∧ S.key x = (G, u₀) := by
  obtain ⟨p, hp, hpG⟩ := S.exists_seg G (a := 0) (c := 0) (fun _ => u₀) (fun _ _ _ => hu)
    (fun s τ hs hst ht => by
      have : τ - s = 0 := by linarith
      simp [this])
  exact ⟨p 0, S.ctx.formed hp 0 (le_refl 0) (le_refl 0),
    Prod.ext (hpG 0 (le_refl 0) (le_refl 0)).1 (hpG 0 (le_refl 0) (le_refl 0)).2⟩

/-- **The admission event, constructed.**  From a formed present of the context in organization `false`, the
attachment move with the entrant `e` (transport closure from `hent`) and the realizer at the KEPT driver value give a
formed present of organization `true` in the context, related by the driver-preserving event. -/
theorem exists_admit (x : OPres P.whole) (hx : S.ctx.Φ x) (hG : x.G = false) :
    ∃ y : OPres P.whole, S.ctx.E x y ∧ S.key y = (true, S.u x) := by
  obtain ⟨hxv, hxK⟩ := hx
  rcases x with ⟨G, x1, a, σ, r⟩
  simp only at hG
  subst hG
  have hm : P.attachAllowed S.ini false true (P.attachMv S.ini) :=
    ⟨rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  obtain ⟨a₂, tr, hκ₂⟩ := P.transportClosed S.ini S.e S.he S.hent (P.attachMv S.ini) hm a (S.hK1 _ hxK)
  obtain ⟨R⟩ := S.drv ⟨true, a₂⟩ hκ₂
  have hd : S.Dr (S.rd (⟨false, x1, a, σ, r⟩ : OPres P.whole).chan) := S.hK2 _ hxv hxK
  set d := S.rd (⟨false, x1, a, σ, r⟩ : OPres P.whole).chan with hdd
  have hyv : (S.F.assemble true a₂ (R.chan d)).Valid := (S.F.valid_assemble_iff _ _ _).2 (R.formed d hd)
  have hyd : S.rd (S.F.assemble true a₂ (R.chan d)).chan = d := R.reads d hd
  refine ⟨S.F.assemble true a₂ (R.chan d), ⟨⟨hxv, hyv, hyd, P.attachMv S.ini, hm, tr⟩, hxK, ?_⟩, ?_⟩
  · exact S.hK3 _ _ hxK hκ₂ hyd.symm
  · exact Prod.ext rfl hyd

/-! ## Profile commands -/

/-- Profile commands: follow a supplied relative-time profile, or admit the optional member. -/
inductive PCmd
  | follow (f : ℝ → ℝ)
  | admit

/-- The discrete step: `follow f` from `(G, u)` needs `f 0 = u` and reaches `(G, f 1)`; `admit` passes from
organization `false` to `true` at the same driver value.  No time. -/
def profStep : Bool × ℝ → PCmd → Bool × ℝ → Prop
  | s, PCmd.follow f, s' => s'.1 = s.1 ∧ f 0 = s.2 ∧ s'.2 = f 1
  | s, PCmd.admit, s' => s.1 = false ∧ s'.1 = true ∧ s'.2 = s.2

/-- **The profile command account.** -/
def profAcc (Dr : ℝ → Prop) : RMoore PCmd (Bool × ℝ) where
  S := Bool × ℝ
  adm := fun s => Dr s.2
  step := profStep
  out := fun s => s

/-- Absolute time `τ ∈ [t, t+d]` read in relative time. -/
def relTime (t d τ : ℝ) : ℝ := (τ - t) / d

theorem relTime_start (t d : ℝ) : relTime t d t = 0 := by simp [relTime]

theorem relTime_end {t d : ℝ} (hd : d ≠ 0) : relTime t d (t + d) = 1 := by
  simp only [relTime, add_sub_cancel_left]; exact div_self hd

theorem relTime_mem {t d τ : ℝ} (hd : 0 < d) (h1 : t ≤ τ) (h2 : τ ≤ t + d) :
    0 ≤ relTime t d τ ∧ relTime t d τ ≤ 1 := by
  constructor
  · exact div_nonneg (by linarith) hd.le
  · rw [relTime, div_le_one hd]; linarith

theorem relTime_le {t d s τ : ℝ} (hd : 0 < d) (h : s ≤ τ) : relTime t d s ≤ relTime t d τ :=
  div_le_div_of_nonneg_right (by linarith) hd.le

/-- **Relative-to-absolute translation of durations**: `d (θτ − θs) = τ − s`. -/
theorem relTime_diff {t d s τ : ℝ} (hd : d ≠ 0) : d * (relTime t d τ - relTime t d s) = τ - s := by
  simp only [relTime]; field_simp; ring

/-- **The timing contract for profile commands.** -/
def Ok (t d : ℝ) (_s : Bool × ℝ) : PCmd → Bool × ℝ → Prop
  | PCmd.follow f, _ => 0 < d ∧ (∀ θ, 0 ≤ θ → θ ≤ 1 → S.Dr (f θ)) ∧
      ∀ θ θ', 0 ≤ θ → θ ≤ θ' → θ' ≤ 1 →
        S.lo * (d * (θ' - θ)) ≤ f θ' - f θ ∧ f θ' - f θ ≤ S.hi * (d * (θ' - θ))
  | PCmd.admit, _ => d = 0

/-- The supplied pieces: the profile read in relative time over `[t, t+d]`, or the admission readouts. -/
def profPieces (t d : ℝ) (s : Bool × ℝ) : PCmd → Bool × ℝ → List (KPiece ℝ (Bool × ℝ))
  | PCmd.follow f, _ => [KPiece.seg t (t + d) (fun τ => (s.1, f (relTime t d τ)))]
  | PCmd.admit, s' => [KPiece.evt t s s']

theorem ok_nonneg {t d : ℝ} {s : Bool × ℝ} {c : PCmd} {s' : Bool × ℝ} (h : S.Ok t d s c s') : 0 ≤ d := by
  cases c with
  | follow f => exact h.1.le
  | admit => exact (show d = 0 from h).symm.le

theorem ok_chain {t d : ℝ} {s : Bool × ℝ} {c : PCmd} {s' : Bool × ℝ} (h : S.Ok t d s c s') :
    KChain t (profPieces t d s c s') (t + d) := by
  cases c with
  | follow f => exact ⟨rfl, rfl⟩
  | admit =>
      have hd : d = 0 := h
      refine ⟨rfl, ?_⟩
      show t = t + d
      rw [hd, add_zero]

/-- The profile in absolute time stays in the corridor. -/
theorem prof_corridor {t d : ℝ} {f : ℝ → ℝ} (hd : 0 < d)
    (hcor : ∀ θ θ', 0 ≤ θ → θ ≤ θ' → θ' ≤ 1 →
      S.lo * (d * (θ' - θ)) ≤ f θ' - f θ ∧ f θ' - f θ ≤ S.hi * (d * (θ' - θ)))
    (s τ : ℝ) (hs : t ≤ s) (hst : s ≤ τ) (ht : τ ≤ t + d) :
    S.lo * (τ - s) ≤ f (relTime t d τ) - f (relTime t d s) ∧
      f (relTime t d τ) - f (relTime t d s) ≤ S.hi * (τ - s) := by
  have h := hcor _ _ (relTime_mem hd hs (le_trans hst ht)).1 (relTime_le hd hst)
    (relTime_mem hd (le_trans hs hst) ht).2
  rw [relTime_diff hd.ne'] at h
  exact h

/-- **The step interface, constructed from the common `Driven` mathematics** for every admissible profile. -/
theorem krun {t d : ℝ} {s : Bool × ℝ} {c : PCmd} {s' : Bool × ℝ} (has : S.Dr s.2)
    (hst : profStep s c s') (_has' : S.Dr s'.2) (hok : S.Ok t d s c s') :
    KRun S.ctx S.key (profPieces t d s c s') s s' := by
  obtain ⟨G, u₀⟩ := s
  obtain ⟨G', v⟩ := s'
  cases c with
  | follow f =>
      obtain ⟨hG, hf0, hf1⟩ := hst
      have hG : G' = G := hG
      have hf0 : f 0 = u₀ := hf0
      have hf1 : v = f 1 := hf1
      obtain ⟨hd, hDr, hcor⟩ := hok
      obtain ⟨p, hp, hpk⟩ := S.exists_seg G (a := t) (c := t + d) (fun τ => f (relTime t d τ))
        (fun τ h1 h2 => hDr _ (relTime_mem hd h1 h2).1 (relTime_mem hd h1 h2).2)
        (fun s τ hs hst ht => S.prof_corridor hd hcor s τ hs hst ht)
      have hag : Agree t (t + d) (fun τ => S.key (p τ)) (fun τ => (G, f (relTime t d τ))) :=
        fun τ h1 h2 => Prod.ext (hpk τ h1 h2).1 (hpk τ h1 h2).2
      have hend : (G, f (relTime t d (t + d))) = (G', v) := by
        rw [relTime_end hd.ne', hG, hf1]
      refine ⟨by linarith, ⟨p, hp, hag⟩, by simp [relTime_start, hf0], hend, p (t + d),
        S.ctx.formed hp (t + d) (by linarith) (le_refl _), ?_⟩
      exact hag (t + d) (by linarith) (le_refl _)
  | admit =>
      have hG : G = false := hst.1
      have hG' : G' = true := hst.2.1
      have hv : v = u₀ := hst.2.2
      rw [hG, hG', hv]
      obtain ⟨x, hxΦ, hxk⟩ := S.exists_formed_start false has
      obtain ⟨y, hev, hyk⟩ := S.exists_admit x hxΦ (congrArg Prod.fst hxk)
      have hyk' : S.key y = (true, u₀) := hyk.trans (by rw [show S.u x = u₀ from congrArg Prod.snd hxk])
      exact ⟨rfl, ⟨x, y, hev, hxk, hyk'⟩, rfl, y, (S.ctx.ev_valid hev).2, hyk'⟩

/-- **The constructed profile plan.** -/
def plan : Plan (profAcc S.Dr) S.ctx S.key where
  enc := fun s => s
  Ok := S.Ok
  pieces := profPieces
  nonneg := S.ok_nonneg
  chain := S.ok_chain
  krun := fun has hst has' hok => S.krun has hst has' hok

/-- **The bridge for admissible profile commands**: every admissible, `Ok`-scheduled profile-command history is
realized as a timed run of the context from EVERY formed start with the declared key. -/
theorem prof_timed_run {r : List (PCmd × (Bool × ℝ))} {ds : List ℝ} {t : ℝ} {s : Bool × ℝ}
    (hh : Hist (profAcc S.Dr) s r) (hsch : Sched S.plan t s r ds) (x' : OPres P.whole)
    (hx' : S.ctx.Φ x') (hk : S.key x' = s) :
    ∃ y, TReal S.plan t s r ds x' y ∧ Run S.ctx t (t + ds.sum) x' y ∧ S.ctx.Φ y ∧ S.key y = endOf s r :=
  hist_timed_run S.plan S.segFit S.evFit hh hsch x' hx' hk

/-- **Every run of the context moves the driver inside the corridor** (segments by the corridor law; driver-
preserving events keep it). -/
theorem run_drive_bounds {a c : ℝ} {x y : OPres P.whole} (r : Run S.ctx a c x y) :
    S.lo * (c - a) ≤ S.u y - S.u x ∧ S.u y - S.u x ≤ S.hi * (c - a) := by
  induction r with
  | @seg a b p hab hp => simpa using hp.2.2 a b (le_refl a) hab (le_refl b)
  | @ev a x y hp =>
      have : S.rd y.chan = S.rd x.chan := hp.1.2.2.1
      simp [this]
  | seq _ _ ih₁ ih₂ => constructor <;> nlinarith [ih₁.1, ih₁.2, ih₂.1, ih₂.2]

/-! ## Linear ramps as profiles; the v3 account embeds -/

/-- The linear ramp from `u` to `v` as a relative-time profile. -/
def rampCmd (u v : ℝ) : PCmd := PCmd.follow (fun θ => u + (v - u) * θ)

/-- The state-dependent translation of v3 commands: `ramp v` at `(G, u)` is `follow` of the linear ramp `u → v`. -/
def ofCmd (s : Bool × ℝ) : Cmd → PCmd
  | Cmd.ramp v => rampCmd s.2 v
  | Cmd.admit => PCmd.admit

/-- The v3 linear profile is the relative-time ramp. -/
theorem rampProf_eq (t d u v τ : ℝ) : rampProf t d u v τ = u + (v - u) * relTime t d τ := by
  simp only [rampProf, relTime]; ring

/-- **The v3 command account simulates into the profile account** along `ofCmd` (same states, same readout). -/
theorem cmd_sim (Dr : ℝ → Prop) : Sim (cmdAcc Dr) (profAcc Dr) id ofCmd id := by
  refine ⟨fun s h => h, ?_, fun _ _ => rfl⟩
  intro s c s' _ hst _
  cases c with
  | ramp v =>
      obtain ⟨h1, h2⟩ := hst
      exact ⟨h1, by simp, by simp [h2]⟩
  | admit => exact hst

end DSetup

/-! ## The two inherited adapters -/

namespace DSetup

/-- **The feedback adapter**: a v3 `Setup` is the `DSetup` of `ConnFits.toDriven`. -/
def ofSetup {P : Opt3Spec} (S : Setup P) : DSetup P where
  F := S.F
  rd := fun c => S.ex c.x + S.h * S.es c.σ
  sg := fun c => S.es c.σ
  κ := S.κ
  Dr := S.Dr
  m := S.m
  Λ := S.Λ
  ρσ := S.ρσ
  lo := S.lo
  hi := S.hi
  ini := S.ini
  e := S.e
  K := connClass S.ex S.es S.h S.κ S.Dr
  drv := S.fit.toDriven S.hΛ S.hh
  hΛ := S.hΛ
  hρ := S.hρ
  hlo := S.hlo.le
  he := S.he
  hent := S.hent
  inhab := S.inhab
  hK1 := fun _ h => h.1
  hK2 := fun _ _ h => h.2
  hK3 := fun p q hp hq hd => ⟨hq, by
    have hd' : driveOf S.ex S.es S.h p = driveOf S.ex S.es S.h q := hd
    exact hd' ▸ hp.2⟩
  hK4 := fun _ h1 h2 => ⟨h1, h2⟩

theorem ofSetup_ctx {P : Opt3Spec} (S : Setup P) : (ofSetup S).ctx = S.ctx := rfl

theorem ofSetup_key {P : Opt3Spec} (S : Setup P) : (ofSetup S).key = S.key := rfl

/-- **The v3 account embeds, with its statements and meanings.**  A v3 scheduled timed realization of a ramp/
admission history is, along the state-dependent translation `ofCmd`, a scheduled timed realization of the
profile account for the SAME context, junction presents and span. -/
theorem v3_embeds {P : Opt3Spec} (S : Setup P) {r : List (Cmd × (Bool × ℝ))} {ds : List ℝ} {t : ℝ}
    {s : Bool × ℝ} {x y : OPres P.whole} (hh : Hist (cmdAcc S.Dr) s r) (hsch : Sched S.plan t s r ds)
    (hR : TReal S.plan t s r ds x y) :
    Hist (profAcc S.Dr) s (simSteps id ofCmd s r) ∧
      Sched (ofSetup S).plan t s (simSteps id ofCmd s r) ds ∧
      TReal (ofSetup S).plan t s (simSteps id ofCmd s r) ds x y := by
  refine ⟨sim_hist (cmd_sim S.Dr) r s hh, ?_, ?_⟩
  · refine sched_translate S.plan (ofSetup S).plan id ofCmd ?_ r ds t s hh hsch
    intro t d s c s' has hst has' hok
    cases c with
    | ramp v =>
        obtain ⟨hG, hv⟩ := hst
        obtain ⟨hd, h1, h2⟩ := hok
        have h1' : S.lo * d ≤ s'.2 - s.2 := h1
        have h2' : s'.2 - s.2 ≤ S.hi * d := h2
        rw [hv] at h1' h2'
        refine ⟨hd, ?_, ?_⟩
        · intro θ h0 _
          refine S.up _ _ has ?_
          have : 0 ≤ (v - s.2) * θ := mul_nonneg (by nlinarith [S.hlo]) h0
          show s.2 ≤ s.2 + (v - s.2) * θ
          linarith
        · intro θ θ' h0 hθ h1
          have e : s.2 + (v - s.2) * θ' - (s.2 + (v - s.2) * θ) = (v - s.2) * (θ' - θ) := by ring
          show S.lo * (d * (θ' - θ)) ≤ s.2 + (v - s.2) * θ' - (s.2 + (v - s.2) * θ) ∧
            s.2 + (v - s.2) * θ' - (s.2 + (v - s.2) * θ) ≤ S.hi * (d * (θ' - θ))
          rw [e]
          have hθ0 : 0 ≤ θ' - θ := by linarith
          constructor
          · have := mul_le_mul_of_nonneg_right h1' hθ0
            linarith
          · have := mul_le_mul_of_nonneg_right h2' hθ0
            linarith
    | admit => exact hok
  · refine treal_translate S.plan (ofSetup S).plan id ofCmd (fun _ => rfl) ?_ r ds t s x y hh hR
    intro t d s c s' _ hst
    cases c with
    | ramp v =>
        obtain ⟨_, hv⟩ := hst
        show [KPiece.seg t (t + d) (fun τ => (s.1, s.2 + (v - s.2) * relTime t d τ))] =
          [KPiece.seg t (t + d) (fun τ => (s.1, rampProf t d s.2 s'.2 τ))]
        rw [hv]
        congr 2
        funext τ
        rw [rampProf_eq]
    | admit => rfl

/-- **The reference adapter**: a `Fits` structure (`Fits.toDriven`, driver = inner reference) with class
condition `K = κ ∘ bearer` and corridor `[lo, hi]`. -/
def ofFits {P : Opt3Spec} (F : Functional P.whole) (ex : P.X ≃ ℝ) (es : P.S ≃ ℝ)
    (κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop) (m Λ ρσ lo hi : ℝ)
    (ini : P.D → Prop) (e : P.D) (hfit : F.Fits ex es κ m Λ) (hΛ : 0 ≤ Λ) (hρ : Λ * hi ≤ m * ρσ)
    (hlo : 0 ≤ lo) (he : ini e)
    (hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩)
    (inhab : ∃ a₀ : Asg P.whole.St (P.whole.mem false), κ ⟨false, a₀⟩) : DSetup P where
  F := F
  rd := fun c => ex c.x
  sg := fun c => es c.σ
  κ := κ
  Dr := fun d => 0 ≤ d
  m := m
  Λ := Λ
  ρσ := ρσ
  lo := lo
  hi := hi
  ini := ini
  e := e
  K := fun p => κ p.bearer
  drv := hfit.toDriven
  hΛ := hΛ
  hρ := hρ
  hlo := hlo
  he := he
  hent := hent
  inhab := inhab
  hK1 := fun _ h => h
  hK2 := fun p hv hk => by
    obtain ⟨_, _, _, _, _, h1, _, _⟩ := hfit p.bearer hk
    exact (h1 p.x p.σ (F.chanOk_of_valid hv)).1
  hK3 := fun _ _ _ hq _ => hq
  hK4 := fun _ h _ => h

/-! ## The bearer-retaining adapter: response questions -/

variable {P : Opt3Spec} (S : DSetup P)

/-- The bearer-level key: bearer (organization and installed member data) and driver. -/
abbrev bkey (p : OPres P.whole) : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) × ℝ := (p.bearer, S.rd p.chan)

/-- In the class, a formed present is determined by its bearer and driver. -/
theorem ctx_determined {x x' : OPres P.whole} (hx : S.ctx.Φ x) (hx' : S.ctx.Φ x')
    (h : S.bkey x' = S.bkey x) : x' = x :=
  S.drv.unique hx'.1 hx.1 (congrArg Prod.fst h) (S.hK1 _ hx'.2) (congrArg Prod.snd h)

/-- **Fitting at the bearer key is exact**: the transferred segment is the given one. -/
theorem segFit_bkey : SegFit S.ctx S.bkey := by
  intro a c p hac hp x' hx' hπ
  have : x' = p a := S.ctx_determined (S.ctx.formed hp a (le_refl a) hac) hx' hπ
  exact ⟨p, hp, this.symm, fun _ _ _ => rfl⟩

theorem evFit_bkey : EvFit S.ctx S.bkey := by
  intro x y x' hE hx' hπ
  have : x' = x := S.ctx_determined (S.ctx.ev_valid hE).1 hx' hπ
  subst this
  exact ⟨y, hE, rfl⟩

/-- **Any point condition on presents** (for instance on the shared response inside an interval) keeps fitting at
the bearer key. -/
theorem segFit_bkey_within (ρ : OPres P.whole → Prop) :
    SegFit (S.ctx.within ρ (Throughout (fun _ => True)) (fun a x _ _ => fun _ _ _ => trivial)) S.bkey := by
  intro a c p hac hp x' hx' hπ
  have : x' = p a := S.ctx_determined (S.ctx.formed hp.1 a (le_refl a) hac) hx'.1 hπ
  exact ⟨p, hp, this.symm, fun _ _ _ => rfl⟩

theorem evFit_bkey_within (ρ : OPres P.whole → Prop) :
    EvFit (S.ctx.within ρ (Throughout (fun _ => True)) (fun a x _ _ => fun _ _ _ => trivial)) S.bkey := by
  intro x y x' hE hx' hπ
  have : x' = x := S.ctx_determined (S.ctx.ev_valid hE.1).1 hx'.1 hπ
  subst this
  exact ⟨y, hE, rfl⟩

end DSetup

end

end ASIMath.TimedInput
