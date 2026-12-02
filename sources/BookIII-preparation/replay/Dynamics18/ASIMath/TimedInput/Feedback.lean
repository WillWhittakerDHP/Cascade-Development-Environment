import ASIMath.TimedInput.Plan
import ASIMath.FeedbackRun

/-!
# ASIMath.TimedInput.Feedback — the timing contract discharged for a connected optional-member whole

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 construction.  Real time (Mathlib, pinned `v4.35.0`).  Generic over an `Opt3Spec` with a functional
structure and the coupled compatibility structure `Functional.ConnFits`; no physics.

## What this file does

`ASIMath.TimedInput.Plan` proves the bridge from finite input histories to timed runs *given* a `Plan` whose
step interface `krun` holds and whose dynamics fits its retained trace.  Here a `Plan` is **constructed** for
the connected forcing context of `ASIMath.FeedbackRun` — the same context class used by the thermal and bearing
feedback interpretations — from member data and an explicit driver/boundary contract:

* **The discrete account** `cmdAcc Dr`: a supervisory command account whose state is
  *(organization, drive value)*, admissible when the drive is in `Dr`.  Its inputs are commands
  `Cmd.ramp v` ("move the drive to `v`") and `Cmd.admit` ("admit the optional member").  Its step relation is
  discrete and says nothing about time: `ramp v` reaches drive `v` in the same organization, `admit` passes
  from organization `false` to `true` at the same drive.
* **The timing contract** `Setup.Ok`: a ramp is scheduled with a *positive* duration `d` whose implied rate
  `(v − u)/d` lies in the context's drive corridor `[lo, hi]`; an admission is scheduled as an event at one
  instant (`d = 0`), as in the inherited admission interpretations (instantaneous admission is an inherited
  quasi-static qualification, not a new claim).
* **The supplied pieces** `cmdPieces`: a ramp supplies the linear drive profile from `u` at `t` to the post-state's
  drive at `t + d` (organization kept; the step relation equates that drive with the label `v`, and `Ok`/`cmdPieces`
  read it from the post-state); an admission supplies the event readouts `(false, u) ↦ (true, u)`.  The drive is
  the outer, exogenous quantity; the inner reference and shared response are re-determined by formation.
* **The step interface, constructed** (`Setup.krun`): the ramp segment is built by `Functional.exists_conn_seg`
  (the common `Driven.exists_seg` for the feedback realizer) from a class bearer of the right organization; the
  admission event by `exists_conn_attach'` from a formed class present.  Class inhabitation at organization
  `false` (`inhab`) and the entrant compatibility `hent` supply the bearers.  Fitting is `connSegFit`/`connEvFit`.

## Results

* `Setup.cmd_timed_run`: every admissible command history with an `Ok` schedule is realized from EVERY formed
  start of the context with the declared key, as an actual run over its declared span (the generic bridge).
* `Setup.exists_formed_start`: admissibility of a command state *is* strengthened to a formed start here
  (class inhabitation and `hent`), so the zero-step history has a formed realization.
* `Setup.run_drive_bounds` (**the consequential limit**): every run of the context over `[a, c]` moves the drive
  by at least `lo (c − a)` and at most `hi (c − a)`.  Hence `Setup.ramp_realizable_iff`: for `d > 0` a one-step
  ramp history from key `(G,u)` to `(G,v)` has a timed run over `[t, t+d]` **iff** `lo d ≤ v − u ≤ hi d`; and
  `Setup.discrete_not_timed`: the discrete history exists while no timed run of the wrong duration does.  The
  timing contract is an extra premise beyond the discrete history.  For one-step ramps it is exactly the corridor
  (`ramp_realizable_iff`, whose left side is any run between the keyed presents, wider than a timed realization of
  the history); for longer histories only the necessary bounds `treal_elapsed_bounds` and the sufficiency of `Ok`
  are proved.  When `lo < hi` the elapsed time of a history is not determined by it (the consumers exhibit two
  realized schedules of different total); `Setup` does not assume `lo < hi`.
* `Setup.lowering_never_timed`: a discrete ramp that lowers the drive (an admissible step whenever its target
  drive is in `Dr`) has no run of the context between those keys over any span (the corridor forces a rising drive).
* `Setup.cmd_zero_step`: the zero-step history of an admissible command state has a formed timed realization.

## Scope

The context class (corridor, drive set, gain, class `κ`, entrant) is supplied; `ConnFits` is the restricted
affine negative-feedback family of `ASIMath.Feedback`.  Only linear ramps and the one admission are selected
commands; other profiles, removals, asynchronous commands and rewiring are not treated.  `Dr` is assumed
upward closed (`up`), which the selected corridor (rising drive) needs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.Move ASIMath.RMoore

noncomputable section

/-! ## The discrete command account -/

/-- Supervisory commands: move the drive to a value, or admit the optional member. -/
inductive Cmd
  | ramp (v : ℝ)
  | admit

/-- The discrete step of the command account on states *(organization, drive value)*. -/
def cmdStep : Bool × ℝ → Cmd → Bool × ℝ → Prop
  | s, Cmd.ramp v, s' => s'.1 = s.1 ∧ s'.2 = v
  | s, Cmd.admit, s' => s.1 = false ∧ s'.1 = true ∧ s'.2 = s.2

/-- **The command account**: states *(organization, drive value)*, admissible when the drive is in `Dr`, the
discrete command steps, readout the state.  It carries no time. -/
def cmdAcc (Dr : ℝ → Prop) : RMoore Cmd (Bool × ℝ) where
  S := Bool × ℝ
  adm := fun s => Dr s.2
  step := cmdStep
  out := fun s => s

/-- The linear drive profile from `u` at time `t` to `v` at time `t + d`. -/
def rampProf (t d u v : ℝ) (τ : ℝ) : ℝ := u + (v - u) / d * (τ - t)

theorem rampProf_start (t d u v : ℝ) : rampProf t d u v t = u := by simp [rampProf]

theorem rampProf_end {t d u v : ℝ} (hd : d ≠ 0) : rampProf t d u v (t + d) = v := by
  simp only [rampProf]
  field_simp
  ring

/-! ## The connected forcing context and its premises -/

/-- **The selected class of connected optional-member contexts**, with every premise explicit.  The context is
the connected dynamics (`connDyn`, driver-preserving admission event) restricted to the class `κ` with drive in
`Dr`, under the drive corridor `[lo, hi]`; the shared-assignment regularity bound is `ρσ`. -/
structure Setup (P : Opt3Spec) where
  F : Functional P.whole
  ex : P.X ≃ ℝ
  es : P.S ≃ ℝ
  κ : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)) → Prop
  h : ℝ
  m : ℝ
  Λ : ℝ
  ρσ : ℝ
  lo : ℝ
  hi : ℝ
  Dr : ℝ → Prop
  ini : P.D → Prop
  e : P.D
  /-- the coupled compatibility structure of the member laws on the class -/
  fit : F.ConnFits ex es κ h m Λ Dr
  hΛ : 0 ≤ Λ
  hh : 0 < h
  /-- the corridor's upper rate is compatible with the regularity bound -/
  hρ : Λ * hi ≤ m * ρσ
  /-- the corridor forces the drive to rise -/
  hlo : 0 < lo
  /-- the entrant datum meets the admission premise -/
  he : ini e
  /-- attaching the entrant keeps the bearer in the class -/
  hent : ∀ a' : Asg P.whole.St (P.whole.mem false), κ ⟨false, a'⟩ → κ ⟨true, P.extend a' e⟩
  /-- the class has a bearer in organization `false` -/
  inhab : ∃ a₀ : Asg P.whole.St (P.whole.mem false), κ ⟨false, a₀⟩
  /-- the drive set is upward closed -/
  up : ∀ u w : ℝ, Dr u → u ≤ w → Dr w

namespace Setup

variable {P : Opt3Spec} (S : Setup P)

/-- The drive read from a present. -/
abbrev u : OPres P.whole → ℝ := driveOf S.ex S.es S.h

/-- The retained description: organization and drive. -/
abbrev key : OPres P.whole → Bool × ℝ := fun p => (p.G, driveOf S.ex S.es S.h p)

theorem hunit : ∀ (a : ℝ) (p : OPres P.whole), p.Valid →
    (RBoundLaw (fun p : OPres P.whole => S.es p.σ) S.ρσ).Adm a a (fun _ => p) :=
  fun a p _ => rbound_unit _ _ a p

/-- **The connected forcing context.** -/
def ctx : Dyn ℝ (OPres P.whole) :=
  (connDyn (P.attachAllowed S.ini) (driveOf S.ex S.es S.h)
      (RBoundLaw (fun p : OPres P.whole => S.es p.σ) S.ρσ) S.hunit).within
    (connClass S.ex S.es S.h S.κ S.Dr) (CorridorLaw (driveOf S.ex S.es S.h) S.lo S.hi)
    (fun a x _ _ => CorridorLaw.unit a x)

/-- Profile-preserving segment fitting for the key (`connSegFit`). -/
theorem segFit : SegFit S.ctx S.key :=
  connSegFit S.F (ex := S.ex) (es := S.es) (κ := S.κ) (h := S.h) (m := S.m) (Λ := S.Λ)
    (ρσ := S.ρσ) (ρu := S.hi) (Dr := S.Dr) S.fit S.hΛ S.hh S.hρ
    (J := CorridorLaw (driveOf S.ex S.es S.h) S.lo S.hi)
    (fun {a c p p'} hag h => CorridorLaw.reads_trace
      (fun t h1 h2 => congrArg Prod.snd (hag t h1 h2)) h)
    (fun {a c p} h s t hs hst ht => CorridorLaw.abs_drift S.hlo.le h hs hst ht)

/-- Event fitting for the key (`connEvFit`). -/
theorem evFit : EvFit S.ctx S.key :=
  connEvFit P S.F S.fit S.hΛ S.hh S.ini S.e S.he S.hent

/-- A class bearer in each organization (from `inhab` and `hent`). -/
theorem bearer (G : Bool) : ∃ b : (Σ G : Bool, Asg P.whole.St (P.whole.mem G)), b.1 = G ∧ S.κ b := by
  obtain ⟨a₀, h₀⟩ := S.inhab
  cases G with
  | false => exact ⟨⟨false, a₀⟩, rfl, h₀⟩
  | true => exact ⟨⟨true, P.extend a₀ S.e⟩, rfl, S.hent a₀ h₀⟩

/-- **A segment of the context with a prescribed drive profile**, built from a class bearer of organization `G`
by the common driven construction (`exists_conn_seg`), when the profile stays in `Dr` and moves inside the
corridor. -/
theorem exists_seg (G : Bool) {a c : ℝ} (dprof : ℝ → ℝ)
    (hDr : ∀ τ, a ≤ τ → τ ≤ c → S.Dr (dprof τ))
    (hcor : ∀ s τ, a ≤ s → s ≤ τ → τ ≤ c →
      S.lo * (τ - s) ≤ dprof τ - dprof s ∧ dprof τ - dprof s ≤ S.hi * (τ - s)) :
    ∃ p : ℝ → OPres P.whole, S.ctx.L.Adm a c p ∧
      ∀ τ, a ≤ τ → τ ≤ c → (p τ).G = G ∧ S.u (p τ) = dprof τ := by
  obtain ⟨b, hbG, hκ⟩ := S.bearer G
  obtain ⟨p, hp, hpb⟩ := S.F.exists_conn_seg (ex := S.ex) (es := S.es) (κ := S.κ) (h := S.h)
    (m := S.m) (Λ := S.Λ) (ρσ := S.ρσ) (ρu := S.hi) (Dr := S.Dr) S.fit S.hΛ S.hh S.hρ
    (al := P.attachAllowed S.ini) S.hunit b hκ (a := a) (c := c) dprof hDr
    (fun s τ hs hst ht => by
      have := hcor s τ hs hst ht
      have h0 : 0 ≤ S.lo * (τ - s) := mul_nonneg S.hlo.le (by linarith)
      rw [abs_of_nonneg (by linarith)]
      exact this.2)
  refine ⟨p, ⟨hp, fun τ h1 h2 => ⟨?_, ?_⟩, ?_⟩, fun τ h1 h2 => ⟨?_, (hpb τ h1 h2).2⟩⟩
  · show S.κ (p τ).bearer
    rw [(hpb τ h1 h2).1]; exact hκ
  · show S.Dr (driveOf S.ex S.es S.h (p τ))
    rw [(hpb τ h1 h2).2]; exact hDr τ h1 h2
  · intro s τ hs hst ht
    rw [(hpb s hs (le_trans hst ht)).2, (hpb τ (le_trans hs hst) ht).2]
    exact hcor s τ hs hst ht
  · rw [show (p τ).G = (p τ).bearer.1 from rfl, (hpb τ h1 h2).1, hbG]

/-- **A formed start for every admissible command state.**  In this class, admissibility of a command state
(`Dr u`) is strengthened to a formed present of the context with key `(G, u)`. -/
theorem exists_formed_start (G : Bool) {u₀ : ℝ} (hu : S.Dr u₀) :
    ∃ x : OPres P.whole, S.ctx.Φ x ∧ S.key x = (G, u₀) := by
  obtain ⟨p, hp, hpG⟩ := S.exists_seg G (a := 0) (c := 0) (fun _ => u₀) (fun _ _ _ => hu)
    (fun s τ hs hst ht => by
      have : τ - s = 0 := by linarith
      simp [this])
  refine ⟨p 0, S.ctx.formed hp 0 (le_refl 0) (le_refl 0), ?_⟩
  exact Prod.ext (hpG 0 (le_refl 0) (le_refl 0)).1 (hpG 0 (le_refl 0) (le_refl 0)).2

/-! ## The timing contract and its pieces -/

/-- **The timing contract.**  A ramp lasts a positive time whose implied rate is in the corridor; an admission
is an event at one instant. -/
def Ok (t d : ℝ) (s : Bool × ℝ) : Cmd → Bool × ℝ → Prop
  | Cmd.ramp _, s' => 0 < d ∧ S.lo * d ≤ s'.2 - s.2 ∧ s'.2 - s.2 ≤ S.hi * d
  | Cmd.admit, _ => d = 0

/-- **The supplied pieces of a scheduled command** (they read only the schedule and the discrete states). -/
def cmdPieces (t d : ℝ) (s : Bool × ℝ) : Cmd → Bool × ℝ → List (KPiece ℝ (Bool × ℝ))
  | Cmd.ramp _, s' => [KPiece.seg t (t + d) (fun τ => (s.1, rampProf t d s.2 s'.2 τ))]
  | Cmd.admit, s' => [KPiece.evt t s s']

theorem ok_nonneg {t d : ℝ} {s : Bool × ℝ} {c : Cmd} {s' : Bool × ℝ} (h : S.Ok t d s c s') : 0 ≤ d := by
  cases c with
  | ramp v => exact h.1.le
  | admit =>
      have : d = 0 := h
      exact this.symm.le

theorem ok_chain {t d : ℝ} {s : Bool × ℝ} {c : Cmd} {s' : Bool × ℝ} (h : S.Ok t d s c s') :
    KChain t (cmdPieces t d s c s') (t + d) := by
  cases c with
  | ramp v => exact ⟨rfl, rfl⟩
  | admit =>
      have hd : d = 0 := h
      refine ⟨rfl, ?_⟩
      show t = t + d
      rw [hd, add_zero]

/-- The ramp profile's rate lies in the corridor. -/
theorem ramp_rate {d u v : ℝ} (hd : 0 < d) (h1 : S.lo * d ≤ v - u) (h2 : v - u ≤ S.hi * d) :
    S.lo ≤ (v - u) / d ∧ (v - u) / d ≤ S.hi :=
  ⟨(le_div_iff₀ hd).2 h1, (div_le_iff₀ hd).2 h2⟩

theorem ramp_corridor {t d u v : ℝ} (hd : 0 < d) (h1 : S.lo * d ≤ v - u) (h2 : v - u ≤ S.hi * d)
    (s τ : ℝ) (hst : s ≤ τ) :
    S.lo * (τ - s) ≤ rampProf t d u v τ - rampProf t d u v s ∧
      rampProf t d u v τ - rampProf t d u v s ≤ S.hi * (τ - s) := by
  obtain ⟨k1, k2⟩ := S.ramp_rate hd h1 h2
  have e : rampProf t d u v τ - rampProf t d u v s = (v - u) / d * (τ - s) := by
    simp only [rampProf]; ring
  have h0 : 0 ≤ τ - s := by linarith
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right k1 h0, mul_le_mul_of_nonneg_right k2 h0⟩

/-- **The step interface, constructed from member data and the driver/boundary contract.** -/
theorem krun {t d : ℝ} {s : Bool × ℝ} {c : Cmd} {s' : Bool × ℝ} (has : S.Dr s.2)
    (hst : cmdStep s c s') (_has' : S.Dr s'.2) (hok : S.Ok t d s c s') :
    KRun S.ctx S.key (cmdPieces t d s c s') s s' := by
  obtain ⟨G, u₀⟩ := s
  obtain ⟨G', v⟩ := s'
  cases c with
  | ramp w =>
      have hG : G' = G := hst.1
      obtain ⟨hd, h1, h2⟩ := hok
      have h1' : S.lo * d ≤ v - u₀ := h1
      have h2' : v - u₀ ≤ S.hi * d := h2
      have hcor := S.ramp_corridor (t := t) hd h1' h2'
      have hDr : ∀ τ, t ≤ τ → τ ≤ t + d → S.Dr (rampProf t d u₀ v τ) := by
        intro τ hτ _
        refine S.up _ _ has ?_
        have := (hcor t τ hτ).1
        rw [rampProf_start] at this
        have : 0 ≤ S.lo * (τ - t) := mul_nonneg S.hlo.le (by linarith)
        linarith
      obtain ⟨p, hp, hpk⟩ := S.exists_seg G (a := t) (c := t + d) (rampProf t d u₀ v) hDr
        (fun s τ _ hst _ => hcor s τ hst)
      have hag : Agree t (t + d) (fun τ => S.key (p τ)) (fun τ => (G, rampProf t d u₀ v τ)) :=
        fun τ h1' h2' => Prod.ext (hpk τ h1' h2').1 (hpk τ h1' h2').2
      have hend : (G, rampProf t d u₀ v (t + d)) = (G', v) := by rw [rampProf_end hd.ne']; exact congrArg (·, v) hG.symm
      refine ⟨by linarith, ⟨p, hp, hag⟩, by simp [rampProf_start], ?_⟩
      refine ⟨hend, p (t + d), S.ctx.formed hp (t + d) (by linarith) (le_refl _), ?_⟩
      exact hag (t + d) (by linarith) (le_refl _)
  | admit =>
      have hG : G = false := hst.1
      have hG' : G' = true := hst.2.1
      have hv : v = u₀ := hst.2.2
      rw [hG, hG', hv]
      obtain ⟨x, hxΦ, hxk⟩ := S.exists_formed_start false has
      have hxG : x.G = false := congrArg Prod.fst hxk
      obtain ⟨y, hev, hcly, hyG, hdy, -⟩ := exists_conn_attach' P S.F S.fit S.hΛ S.hh S.ini S.e S.he
        S.hent hxΦ.1 hxG hxΦ.2
      have hyk : S.key y = (true, u₀) := Prod.ext hyG (hdy.trans (congrArg Prod.snd hxk))
      refine ⟨rfl, ⟨x, y, ⟨hev, hxΦ.2, hcly⟩, hxk, hyk⟩, rfl, y, ⟨hev.2.1, hcly⟩, hyk⟩

/-- **The constructed plan** for the command account against the connected forcing context. -/
def plan : Plan (cmdAcc S.Dr) S.ctx S.key where
  enc := fun s => s
  Ok := S.Ok
  pieces := cmdPieces
  nonneg := S.ok_nonneg
  chain := S.ok_chain
  krun := fun has hst has' hok => S.krun has hst has' hok

/-! ## The bridge for this class -/

/-- **Every admissible, `Ok`-scheduled command history is realized as a timed run of the connected context**,
from EVERY formed start with the declared key, through shared junction presents, ending with the declared key
of the history's end state. -/
theorem cmd_timed_run {r : List (Cmd × (Bool × ℝ))} {ds : List ℝ} {t : ℝ} {s : Bool × ℝ}
    (hh : Hist (cmdAcc S.Dr) s r) (hsch : Sched S.plan t s r ds) (x' : OPres P.whole)
    (hx' : S.ctx.Φ x') (hk : S.key x' = s) :
    ∃ y, TReal S.plan t s r ds x' y ∧ Run S.ctx t (t + ds.sum) x' y ∧ S.ctx.Φ y ∧
      S.key y = endOf s r :=
  hist_timed_run S.plan S.segFit S.evFit hh hsch x' hx' hk

/-! ## The consequential limit: the drive corridor bounds elapsed time -/

/-- Runs of the external participant's account move the drive inside the corridor over their whole span. -/
theorem extDyn_run_bounds {lo hi : ℝ} {Dr : ℝ → Prop} {a c u₀ u₁ : ℝ} (r : Run (extDyn lo hi Dr) a c u₀ u₁) :
    lo * (c - a) ≤ u₁ - u₀ ∧ u₁ - u₀ ≤ hi * (c - a) := by
  induction r with
  | @seg a b p hab hp =>
      have := hp.1 a b (le_refl a) hab (le_refl b)
      simpa using this
  | @ev a x y hp =>
      obtain ⟨rfl, -⟩ := hp
      simp
  | seq _ _ ih₁ ih₂ =>
      constructor <;> nlinarith [ih₁.1, ih₁.2, ih₂.1, ih₂.2]

/-- **Every run of the connected context moves the drive by at least `lo` and at most `hi` times its span**
(through the projection `conn_run_external` to the external account). -/
theorem run_drive_bounds {a c : ℝ} {x y : OPres P.whole} (r : Run S.ctx a c x y) :
    S.lo * (c - a) ≤ S.u y - S.u x ∧ S.u y - S.u x ≤ S.hi * (c - a) :=
  extDyn_run_bounds (conn_run_external (ex := S.ex) (es := S.es) (h := S.h) (lo := S.lo) (hi := S.hi)
    (κ := S.κ) (Dr := S.Dr) (al := P.attachAllowed S.ini)
    (Lreg := RBoundLaw (fun p : OPres P.whole => S.es p.σ) S.ρσ) (hunit := S.hunit) r)

/-- **Elapsed time of a realized command history is bounded by its drive change.**  For every scheduled
realized history, `lo · Σ ds ≤ u_end − u_start ≤ hi · Σ ds`. -/
theorem treal_elapsed_bounds {r : List (Cmd × (Bool × ℝ))} {ds : List ℝ} {t : ℝ} {s : Bool × ℝ}
    {x y : OPres P.whole} (hsch : Sched S.plan t s r ds) (h : TReal S.plan t s r ds x y) :
    S.lo * ds.sum ≤ (endOf s r).2 - s.2 ∧ (endOf s r).2 - s.2 ≤ S.hi * ds.sum := by
  have hr := TReal.run S.plan hsch h
  obtain ⟨-, -, hx, hy⟩ := TReal.ends S.plan h
  have hb := S.run_drive_bounds hr
  have hx2 : S.u x = s.2 := congrArg Prod.snd hx
  have hy2 : S.u y = (endOf s r).2 := congrArg Prod.snd hy
  have e : t + ds.sum - t = ds.sum := by ring
  rw [hx2, hy2, e] at hb
  exact hb

/-- **A one-step ramp history is timed-realizable exactly at corridor-consistent durations.**  For `d > 0` and an
admissible start drive, a run of the context over `[t, t + d]` from some present with key `(G, u₀)` to some
present with key `(G, v)` exists iff `lo d ≤ v − u₀ ≤ hi d`.  Necessity is the corridor bound of every run;
sufficiency is the constructed plan. -/
theorem ramp_realizable_iff (G : Bool) {t d u₀ v : ℝ} (hd : 0 < d) (hu : S.Dr u₀) :
    (∃ x y : OPres P.whole, S.key x = (G, u₀) ∧ S.key y = (G, v) ∧ Run S.ctx t (t + d) x y) ↔
      (S.lo * d ≤ v - u₀ ∧ v - u₀ ≤ S.hi * d) := by
  constructor
  · rintro ⟨x, y, hx, hy, r⟩
    have hb := S.run_drive_bounds r
    have hx2 : S.u x = u₀ := congrArg Prod.snd hx
    have hy2 : S.u y = v := congrArg Prod.snd hy
    have e : t + d - t = d := by ring
    rw [hx2, hy2, e] at hb
    exact hb
  · rintro ⟨h1, h2⟩
    have hv : S.Dr v := S.up _ _ hu (by nlinarith [S.hlo])
    have hh : Hist (cmdAcc S.Dr) (G, u₀) [(Cmd.ramp v, (G, v))] :=
      (hist_cons _ _ _ _ _).2 ⟨hu, ⟨rfl, rfl⟩, hv⟩
    have hsch : Sched S.plan t (G, u₀) [(Cmd.ramp v, (G, v))] [d] :=
      ⟨⟨hd, h1, h2⟩, trivial⟩
    obtain ⟨x, hxΦ, hxk⟩ := S.exists_formed_start G hu
    obtain ⟨y, -, hr, -, hyk⟩ := S.cmd_timed_run hh hsch x hxΦ hxk
    exact ⟨x, y, hxk, hyk, by simpa using hr⟩

/-- **The unadorned discrete history does not entail a timed run.**  The one-step ramp history from `(G, u₀)` to
`(G, v)` exists in the discrete account whenever both drives are admissible, yet over a span `d` violating the
corridor there is no run of the context between presents with those keys at all (whatever the realization). -/
theorem discrete_not_timed (G : Bool) {t d u₀ v : ℝ} (hu : S.Dr u₀) (hv : S.Dr v)
    (hbad : ¬ (S.lo * d ≤ v - u₀ ∧ v - u₀ ≤ S.hi * d)) :
    Hist (cmdAcc S.Dr) (G, u₀) [(Cmd.ramp v, (G, v))] ∧
      ¬ ∃ x y : OPres P.whole, S.key x = (G, u₀) ∧ S.key y = (G, v) ∧ Run S.ctx t (t + d) x y := by
  refine ⟨(hist_cons _ _ _ _ _).2 ⟨hu, ⟨rfl, rfl⟩, hv⟩, ?_⟩
  rintro ⟨x, y, hx, hy, r⟩
  apply hbad
  have hb := S.run_drive_bounds r
  have hx2 : S.u x = u₀ := congrArg Prod.snd hx
  have hy2 : S.u y = v := congrArg Prod.snd hy
  have e : t + d - t = d := by ring
  rw [hx2, hy2, e] at hb
  exact hb

/-- **A zero-span run keeps the drive**, so no zero-duration schedule realizes a drive change. -/
theorem zero_span_keeps_drive {t : ℝ} {x y : OPres P.whole} (r : Run S.ctx t t x y) : S.u y = S.u x := by
  have hb := S.run_drive_bounds r
  simp only [sub_self, mul_zero] at hb
  linarith [hb.1, hb.2]

/-- **A positive-span run changes the drive**: since `lo > 0`, a drive-keeping event (such as admission) cannot by
itself fill a positive span. -/
theorem pos_span_moves_drive {a c : ℝ} {x y : OPres P.whole} (hac : a < c) (r : Run S.ctx a c x y) :
    S.u y ≠ S.u x := by
  intro he
  have hb := (S.run_drive_bounds r).1
  rw [he, sub_self] at hb
  have : 0 < S.lo * (c - a) := mul_pos S.hlo (by linarith)
  linarith

/-- **A discrete ramp that lowers the drive has no timed run at any span.** -/
theorem lowering_never_timed (G : Bool) {u₀ v a c : ℝ} (hlt : v < u₀) (hac : a ≤ c) :
    ¬ ∃ x y : OPres P.whole, S.key x = (G, u₀) ∧ S.key y = (G, v) ∧ Run S.ctx a c x y := by
  rintro ⟨x, y, hx, hy, r⟩
  have hb := (S.run_drive_bounds r).1
  have hx2 : S.u x = u₀ := congrArg Prod.snd hx
  have hy2 : S.u y = v := congrArg Prod.snd hy
  rw [hx2, hy2] at hb
  have : 0 ≤ S.lo * (c - a) := mul_nonneg S.hlo.le (by linarith)
  linarith

/-- **The zero-step history has a formed timed realization** at every admissible command state. -/
theorem cmd_zero_step (t : ℝ) (G : Bool) {u₀ : ℝ} (hu : S.Dr u₀) :
    ∃ x : OPres P.whole, TReal S.plan t (G, u₀) [] [] x x :=
  let ⟨x, hx, hk⟩ := S.exists_formed_start G hu
  ⟨x, rfl, hx, hk⟩

end Setup

end

end ASIMath.TimedInput
