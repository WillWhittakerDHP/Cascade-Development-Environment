import ASIMath.RMoore

/-!
# ASIInterp.ValveCoupling — the motor-operated valve as a coupling of its control and port kinds

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-12 construction (domain/interpretation side of the shared-formation capability).
Core Lean only; no Mathlib.

## What this file is

A faithful Lean 4.35 port of the *frozen C30 motor-operated-valve coupling*
(`Cascade.Intrinsic.Coupled.valve_bisim` and what it depends on) onto the generic account algebra
`ASIMath.RMoore`.  The frozen C30 file was written for an earlier toolchain and is **not imported**;
every definition below is a copy and every theorem was re-proved here.

Physical qualification (inherited, unchanged): all parameters, thresholds, rates and the wiring flags
are **supplied toy premises, not observed evidence**; nothing here is a validated model of any real
valve or house.  The carrier is `Int` (a discrete model in resolution units).  The joint configuration
is a BOX of per-coordinate ranges and pins; a cross-kind admissibility `K` is a separate, supplied
hypothesis on the pair (cm, pm).

## Old → new names

| C30 (frozen, `Cascade.Intrinsic...`) | here (`ASIInterp.Valve...`) |
|---|---|
| `UnitTag`, `Scale`, `Scale.int`, `Scale.lt/Btw/InRange` | same names |
| `LagPar`, `LagStep`, `intNear`, `intAdv`, `intLag` | same names |
| `CMPar`, `CMInp`, `CMStep` | same names |
| `Actuation`, `PMPar`, `PMInp`, `PMStep` | same names |
| `FMPar/FMInp/FMStep`, `TSPar/TSInp/TSStep`, `HSPar/HSStep` (definitions only) | same names |
| `Cfg`, `EPar`, `ParOK`, `Ext`, `ExtAdm`, `EPar.cmP/pmCap/pmP/fmP/tsP/hsP`, `JAdm` | same names |
| `permitB`, `engaged`, `powered`, `heating`, `stressB`, `cmNext`, `pmNext` (present, unused: the deterministic `jstep` is not ported) | same names; `fmNext`, `tsNext`, `hsNext` and the deterministic lowercase `jstep` NOT ported; the relational envelope capital `JStep` IS present here (section 5; used by `jAccR`) |
| `Acc X Y` (`Coupled.jAccR`, `cmM`, `pmM`, `valveK`) | `ASIMath.RMoore X Y` |
| `Acc.couple` | `ASIMath.RMoore.couple` |
| `AccAlg.BisimD`, `SimD`, `BackSim`, `IsoD` | `RMoore.Bisim`, `RMoore.Sim`, `RMoore.Back`, `RMoore.Iso` |
| `Coupled.jAccR`, `cmStep_congr`, `pmStep_congr`, `permitB_iff_pm`, `engaged_iff`, `valve_cfg_eq`, `ValveShape`, `valveK`, `valve_bisim` | same names |
| `Coupled.valve_couple_comm` | `valve_couple_comm` |
| `Joint.MV`, `Joint.base`, `Coupled.MV_shape`, `Coupled.Kopen`, `Coupled.MV_Kopen_deadlock` | same names with the `Joint.`/`Coupled.` prefix dropped (now `ASIInterp.Valve.*`); the deadlock is under synchronous previous-readout coupling |
| `Kinds.cm_functional`, `Kinds.tr`, `pm_hold_inv` | `cm_functional`, `tr`, `pm_hold_inv` |

New here (not in C30): `MVlim`, `MVlim_shape`, `MVlim_ok`, `MVlim_lockout`, `MVlim_pm_hold` (the
limit-switch flag `wCP = true`, derived from the same definitions; see their docstrings).

## What is proved, and under which hypotheses

* `valve_bisim`: for a valve-shaped element (`ValveShape`: control and port kinds present, no
  flow/thermal/wear kinds, no thermal or health permit wired) with well-formed parameters (`ParOK`),
  and for **every** supplied cross-kind admissibility `K`, the joint account `jAccR P K` is bisimilar
  to the binary coupling `valveK P K` of the control-kind account `cmM P` (built from `CMStep`) and the
  port-kind account `pmM P` (built from `PMStep`).  The state map is `c ↦ (c.cm, c.pm)`, the input
  translation `e ↦ (e.cmd, e.dropV)`, the readout map `c ↦ (c.cm, c.pm)`.  Includes the limit-switched
  valve (`wCP = true`, control reads port).  Both `ParOK` (the flow/thermal ranges are used to
  produce a witness input on the lifting side) and `ValveShape` are used.
* `valve_couple_comm`: swapping the kinds is a state isomorphism (instance of `RMoore.couple_comm`).
* `MV_Kopen_deadlock`: a plausible-sounding cross-kind constraint `Kopen` makes the supplied opening-only
  valve `MV` deadlock.  That is a statement about the supplied toy valve `MV` (limit switch absent,
  `wCP = false`), not about valves in general.
* `MVlim_lockout`: with the limit-switch flag on, at the full position every successor of the control
  kind is the inhibit level, whatever the command and stored value (limit-switch trip dominates).

## Limits

Toy parameters; `Int` carrier; no real-house validation; the frozen C30 file is not imported; the
permitted-behaviour `Law`/`permJ`/verdict parts of C30 are **not** ported (they depend on
`Cascade.PortLaws`).  Not ported either: the deterministic lowercase `jstep` (realization) and its lemmas (capital `JStep`, the relational envelope, is present),
`Site`/`Cfg.toFn`, `Perm`/`pmLaw`/`fmLaw`, flow/thermal/wear kind theory, pump results, the
bidirectional valve.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Valve

open ASIMath

/-! ## 0. Ordered scales -/

/-- Unit tag of a scale: DATA, not enforced by types. -/
inductive UnitTag where
  | demand | position | rotation | temperature | health
  deriving DecidableEq, Repr

/-- A value scale ordered by a total PREORDER (reflexive, transitive, total; antisymmetry is not
assumed): unit tag, carrier, order, datum.  Supplied structure, nothing observed. -/
structure Scale where
  unit : UnitTag
  α : Type
  le : α → α → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  datum : α

namespace Scale

def lt (S : Scale) (a b : S.α) : Prop := S.le a b ∧ ¬ S.le b a

/-- `c` lies between `a` and `b` (either orientation). -/
def Btw (S : Scale) (a b c : S.α) : Prop :=
  (S.le a c ∧ S.le c b) ∨ (S.le b c ∧ S.le c a)

/-- `c` lies in the closed range `[lo, hi]`. -/
def InRange (S : Scale) (lo hi c : S.α) : Prop := S.le lo c ∧ S.le c hi

/-- The `Int` scale with a unit tag (a discrete model in resolution units). -/
def int (u : UnitTag) : Scale where
  unit := u
  α := Int
  le := fun a b => a ≤ b
  le_refl := fun a => Int.le_refl a
  le_trans := fun _ _ _ => Int.le_trans
  le_total := fun a b => Int.le_total a b
  datum := 0

end Scale

/-! ## 1. The Lag structure (goal-seeking, rate-bounded, no overshoot) -/

/-- Rate bound of a `Lag` kind: `near x y` says `y` is reachable from `x` in one step.  Supplied
physical parameter (inertia, actuator speed), not state. -/
structure LagPar (S : Scale) where
  near : S.α → S.α → Prop
  near_refl : ∀ a, near a a

/-- ENVELOPE (permitted motion) of one step toward `goal`: any point between the old value and the
goal within the rate bound.  Nondeterministic: it says what is PERMITTED, not what is realized. -/
def LagStep {S : Scale} (P : LagPar S) (x goal x' : S.α) : Prop :=
  S.Btw x goal x' ∧ P.near x x'

def intNear (r : Int) : Int → Int → Prop := fun a b => (b - a).natAbs ≤ r.toNat

/-- Integer advance: move at most `r` units toward the goal. -/
def intAdv (r : Int) (x g : Int) : Int :=
  if g - x > r then x + r else if x - g > r then x - r else g

def intLag (u : UnitTag) (r : Int) : LagPar (Scale.int u) := ⟨intNear r, fun (a : Int) => by simp [intNear]⟩

/-! ## 2. controlMode: Latch (stored command, hysteresis) -/

/-- Parameters of a latching command memory on a demand scale (fixed, not state). -/
structure CMPar (S : Scale) where
  lo : S.α
  hi : S.α
  offTh : S.α
  onTh : S.α
  th_ord : S.le offTh onTh
  lo_hi : S.le lo hi

/-- Inputs of the control kind in one step: the CURRENT external command (an input, not state) and a
protective permit (from an interlock, thermal protector, health or limit switch). -/
structure CMInp (S : Scale) where
  cmd : S.α
  permit : Prop

/-- Update of the stored command.  `permit` false forces inhibit (trip).  Command at/above `onTh`
picks up `hi`; strictly below `offTh` drops to `lo`; in the band `[offTh, onTh)` the stored value is
held (hysteresis). -/
inductive CMStep {S : Scale} (P : CMPar S) : S.α → CMInp S → S.α → Prop
  | trip {c : S.α} {u : CMInp S} : ¬ u.permit → CMStep P c u P.lo
  | on {c : S.α} {u : CMInp S} : u.permit → S.le P.onTh u.cmd → CMStep P c u P.hi
  | off {c : S.α} {u : CMInp S} : u.permit → S.lt u.cmd P.offTh → CMStep P c u P.lo
  | hold {c : S.α} {u : CMInp S} :
      u.permit → S.le P.offTh u.cmd → S.lt u.cmd P.onTh → CMStep P c u c

/-! ## 3. portMode: position of the interface mechanism (Lag) -/

/-- How the mechanism is actuated. -/
inductive Actuation where
  | driven
  | selfActing
  deriving DecidableEq, Repr

structure PMPar (S : Scale) where
  closed : S.α
  full : S.α
  closed_full : S.le closed full
  lag : LagPar S
  actuation : Actuation
  springReturn : Prop
  crack : Int
  cap : S.α → Nat
  cap_mono : ∀ p q, S.le p q → cap p ≤ cap q

structure PMInp (S : Scale) where
  target : S.α
  engaged : Prop
  dropV : Int

/-- Position update (envelope). -/
inductive PMStep {S : Scale} (P : PMPar S) : S.α → PMInp S → S.α → Prop
  | drive {p : S.α} {u : PMInp S} {p' : S.α} :
      P.actuation = Actuation.driven → u.engaged → S.InRange P.closed P.full u.target →
      LagStep P.lag p u.target p' → PMStep P p u p'
  | holdPos {p : S.α} {u : PMInp S} :
      P.actuation = Actuation.driven → ¬ u.engaged → ¬ P.springReturn → PMStep P p u p
  | spring {p : S.α} {u : PMInp S} {p' : S.α} :
      P.actuation = Actuation.driven → ¬ u.engaged → P.springReturn →
      LagStep P.lag p P.closed p' → PMStep P p u p'
  | selfOpen {p : S.α} {u : PMInp S} {p' : S.α} :
      P.actuation = Actuation.selfActing → P.crack ≤ u.dropV →
      LagStep P.lag p P.full p' → PMStep P p u p'
  | selfClose {p : S.α} {u : PMInp S} {p' : S.α} :
      P.actuation = Actuation.selfActing → u.dropV < P.crack →
      LagStep P.lag p P.closed p' → PMStep P p u p'

/-! ## 4. The other three kinds (DEFINITIONS ONLY: the joint step `JStep` mentions them) -/

structure FMPar (S : Scale) where
  lag : LagPar S
  headOf : S.α → Int
  head_datum : headOf S.datum = 0
  r : Int
  r_nonneg : 0 ≤ r

structure FMInp (S : Scale) where
  target : S.α
  powered : Prop
  induced : S.α

inductive FMStep {S : Scale} (P : FMPar S) : S.α → FMInp S → S.α → Prop
  | powered {w : S.α} {u : FMInp S} {w' : S.α} :
      u.powered → LagStep P.lag w u.target w' → FMStep P w u w'
  | free {w : S.α} {u : FMInp S} {w' : S.α} :
      ¬ u.powered → LagStep P.lag w u.induced w' → FMStep P w u w'

structure TSPar (S : Scale) where
  lag : LagPar S
  trip : S.α

structure TSInp (S : Scale) where
  ambient : S.α
  heating : Prop
  source : S.α

inductive TSStep {S : Scale} (P : TSPar S) : S.α → TSInp S → S.α → Prop
  | heat {t : S.α} {u : TSInp S} {t' : S.α} :
      u.heating → LagStep P.lag t u.source t' → TSStep P t u t'
  | cool {t : S.α} {u : TSInp S} {t' : S.α} :
      ¬ u.heating → LagStep P.lag t u.ambient t' → TSStep P t u t'

structure HSPar (S : Scale) where
  failed : S.α
  fresh : S.α
  failed_fresh : S.le failed fresh
  leakOf : S.α → Nat
  leak_anti : ∀ h k, S.le h k → leakOf k ≤ leakOf h

inductive HSStep {S : Scale} (P : HSPar S) : S.α → Prop → S.α → Prop
  | rest {h : S.α} {stress : Prop} : ¬ stress → HSStep P h stress h
  | wear {h h' : S.α} {stress : Prop} :
      stress → S.le h' h → S.le P.failed h' → HSStep P h stress h'

/-! ## 5. The joint element configuration, parameters and step -/

/-- Joint intrinsic configuration: one coordinate per kind (absent kinds are pinned by
admissibility). -/
structure Cfg where
  cm : Int
  pm : Int
  fm : Int
  ts : Int
  hs : Int
  deriving DecidableEq, Repr

/-- Parameters (fixed, NOT state) of one element over `Int`-valued kinds, plus WIRING flags saying
which causal couplings among the kinds are physically present.  Supplied premises. -/
structure EPar where
  hasCm : Bool
  hasPm : Bool
  hasFm : Bool
  hasTs : Bool
  hasHs : Bool
  cmLo : Int
  cmHi : Int
  offTh : Int
  onTh : Int
  th_ord : offTh ≤ onTh
  lo_hi : cmLo < cmHi
  pmClosed : Int
  pmFull : Int
  closed_full : pmClosed ≤ pmFull
  pmRate : Int
  act : Actuation
  spring : Bool
  crack : Int
  leak : Nat
  capGain : Nat
  fmMin : Int
  fmMax : Int
  fmRate : Int
  rated : Int
  headGain : Int
  res : Int
  res_nonneg : 0 ≤ res
  tsLo : Int
  tsHi : Int
  tsRate : Int
  trip : Int
  heatSrc : Int
  failed : Int
  fresh : Int
  failed_fresh : failed ≤ fresh
  wearStep : Int
  wPC : Bool  -- pm reads cm (drive engaged)
  wFC : Bool  -- fm reads cm (motor powered)
  wTC : Bool  -- ts reads cm (heater)
  wTF : Bool  -- ts reads fm (friction heating)
  wCT : Bool  -- cm reads ts (thermal protector permit)
  wCH : Bool  -- cm reads hs (health permit)
  wCP : Bool  -- cm reads pm (limit switch)
  wHT : Bool  -- hs reads ts (overtemperature stress)

/-- Well-formedness of the supplied parameters (rates non-negative, goals inside ranges). -/
@[reducible] def ParOK (P : EPar) : Prop :=
  0 ≤ P.pmRate ∧ 0 ≤ P.fmRate ∧ 0 ≤ P.tsRate ∧ 0 ≤ P.wearStep ∧
  P.fmMin ≤ 0 ∧ 0 ≤ P.fmMax ∧ P.fmMin ≤ P.rated ∧ P.rated ≤ P.fmMax ∧
  P.tsLo ≤ P.heatSrc ∧ P.heatSrc ≤ P.tsHi ∧ P.tsLo ≤ P.tsHi

/-- The external inputs (not state): current command, ambient temperature (opaque), port drop `v`,
through-flow-induced motion (opaque), external stress. -/
structure Ext where
  cmd : Int
  ambient : Int
  dropV : Int
  induced : Int
  stress : Bool

/-- Inputs must lie in the declared ranges of the kinds they drive. -/
@[reducible] def ExtAdm (P : EPar) (e : Ext) : Prop :=
  P.tsLo ≤ e.ambient ∧ e.ambient ≤ P.tsHi ∧ P.fmMin ≤ e.induced ∧ e.induced ≤ P.fmMax

def EPar.cmP (P : EPar) : CMPar (Scale.int .demand) where
  lo := P.cmLo
  hi := P.cmHi
  offTh := P.offTh
  onTh := P.onTh
  th_ord := P.th_ord
  lo_hi := Int.le_of_lt P.lo_hi

def EPar.pmCap (P : EPar) (p : Int) : Nat := P.leak + P.capGain * (p - P.pmClosed).toNat

theorem EPar.pmCap_mono (P : EPar) (p q : Int) (h : p ≤ q) : P.pmCap p ≤ P.pmCap q := by
  unfold EPar.pmCap
  have : (p - P.pmClosed).toNat ≤ (q - P.pmClosed).toNat := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _

def EPar.pmP (P : EPar) : PMPar (Scale.int .position) where
  closed := P.pmClosed
  full := P.pmFull
  closed_full := P.closed_full
  lag := intLag .position P.pmRate
  actuation := P.act
  springReturn := P.spring = true
  crack := P.crack
  cap := P.pmCap
  cap_mono := P.pmCap_mono

def EPar.fmP (P : EPar) : FMPar (Scale.int .rotation) where
  lag := intLag .rotation P.fmRate
  headOf := fun (w : Int) => P.headGain * w
  head_datum := by show P.headGain * 0 = 0; simp
  r := P.res
  r_nonneg := P.res_nonneg

def EPar.tsP (P : EPar) : TSPar (Scale.int .temperature) where
  lag := intLag .temperature P.tsRate
  trip := P.trip

/-- Wear is NOT wired to the seat leak in the joint account (`leakOf` is constant). -/
def EPar.hsP (P : EPar) : HSPar (Scale.int .health) where
  failed := P.failed
  fresh := P.fresh
  failed_fresh := P.failed_fresh
  leakOf := fun _ => 0
  leak_anti := fun _ _ _ => Nat.le_refl _

/-- Joint admissibility: a BOX (conjunction of per-coordinate ranges and pins) with no cross-kind
clause.  Cross-kind constraints are supplied separately (`jAccR`'s `K`) and the dynamic cross-reads
of `JStep`. -/
@[reducible] def JAdm (P : EPar) (c : Cfg) : Prop :=
  (P.hasCm = true → c.cm = P.cmLo ∨ c.cm = P.cmHi) ∧ (P.hasCm = false → c.cm = 0) ∧
  (P.hasPm = true → P.pmClosed ≤ c.pm ∧ c.pm ≤ P.pmFull) ∧ (P.hasPm = false → c.pm = 0) ∧
  (P.hasFm = true → P.fmMin ≤ c.fm ∧ c.fm ≤ P.fmMax) ∧ (P.hasFm = false → c.fm = 0) ∧
  (P.hasTs = true → P.tsLo ≤ c.ts ∧ c.ts ≤ P.tsHi) ∧ (P.hasTs = false → c.ts = 0) ∧
  (P.hasHs = true → P.failed ≤ c.hs ∧ c.hs ≤ P.fresh) ∧ (P.hasHs = false → c.hs = 0)

/-- Protective permit read by the control kind: thermal protector, health permit, limit switch. -/
def permitB (P : EPar) (c : Cfg) : Bool :=
  (!P.wCT || decide (c.ts < P.trip)) && (!P.wCH || decide (P.failed < c.hs)) &&
  (!P.wCP || decide (c.pm < P.pmFull))

def engaged (P : EPar) (c : Cfg) : Bool := P.wPC && P.hasCm && decide (c.cm = P.cmHi)
def powered (P : EPar) (c : Cfg) : Bool := P.wFC && P.hasCm && decide (c.cm = P.cmHi)
def heating (P : EPar) (c : Cfg) : Bool :=
  (P.wTC && P.hasCm && decide (c.cm = P.cmHi)) || (P.wTF && P.hasFm && decide (c.fm ≠ 0))
def stressB (P : EPar) (e : Ext) (c : Cfg) : Bool := e.stress || (P.wHT && decide (P.trip ≤ c.ts))

def cmNext (P : EPar) (e : Ext) (c : Cfg) : Int :=
  if P.hasCm then
    (if permitB P c = false then P.cmLo
     else if P.onTh ≤ e.cmd then P.cmHi
     else if e.cmd < P.offTh then P.cmLo else c.cm)
  else c.cm

def pmNext (P : EPar) (e : Ext) (c : Cfg) : Int :=
  if P.hasPm then
    (match P.act with
     | Actuation.driven =>
        if engaged P c then intAdv P.pmRate c.pm P.pmFull
        else if P.spring then intAdv P.pmRate c.pm P.pmClosed else c.pm
     | Actuation.selfActing =>
        if P.crack ≤ e.dropV then intAdv P.pmRate c.pm P.pmFull
        else intAdv P.pmRate c.pm P.pmClosed)
  else c.pm

/-- The relational ENVELOPE of one joint step: the conjunction of the kind steps, each fed by
cross-reads of the OLD configuration; absent kinds are held. -/
def JStep (P : EPar) (e : Ext) (c c' : Cfg) : Prop :=
  (P.hasCm = true → CMStep P.cmP c.cm ⟨e.cmd, permitB P c = true⟩ c'.cm) ∧
  (P.hasCm = false → c'.cm = c.cm) ∧
  (P.hasPm = true → PMStep P.pmP c.pm ⟨P.pmFull, engaged P c = true, e.dropV⟩ c'.pm) ∧
  (P.hasPm = false → c'.pm = c.pm) ∧
  (P.hasFm = true → FMStep P.fmP c.fm ⟨P.rated, powered P c = true, e.induced⟩ c'.fm) ∧
  (P.hasFm = false → c'.fm = c.fm) ∧
  (P.hasTs = true → TSStep P.tsP c.ts ⟨e.ambient, heating P c = true, P.heatSrc⟩ c'.ts) ∧
  (P.hasTs = false → c'.ts = c.ts) ∧
  (P.hasHs = true → HSStep P.hsP c.hs (stressB P e c = true) c'.hs) ∧
  (P.hasHs = false → c'.hs = c.hs)

/-! ## 6. Valve accounts and the bisimulation -/

/-- Joint account with an extra SUPPLIED cross-kind admissibility `K` (the box `JAdm` intersected
with `K`).  Same states, step and readout (the configuration itself) for every `K`. -/
def jAccR (P : EPar) (K : Cfg → Prop) : RMoore {e : Ext // ExtAdm P e} Cfg where
  S := Cfg
  adm := fun c => JAdm P c ∧ K c
  step := fun c e c' => JStep P e.1 c c'
  out := id

theorem cmStep_congr {S : Scale} {P : CMPar S} {c c' : S.α} {cmd : S.α} {p q : Prop} (h : p = q)
    (H : CMStep P c ⟨cmd, p⟩ c') : CMStep P c ⟨cmd, q⟩ c' := by subst h; exact H

theorem pmStep_congr {S : Scale} {P : PMPar S} {c c' : S.α} {t : S.α} {d : Int} {p q : Prop}
    (h : p = q) (H : PMStep P c ⟨t, p, d⟩ c') : PMStep P c ⟨t, q, d⟩ c' := by subst h; exact H

/-- Shape of a motor-operated valve element: control and port kinds only; thermal-protector and
health permits not wired (the limit switch `wCP` is left free). -/
structure ValveShape (P : EPar) : Prop where
  cm : P.hasCm = true
  pm : P.hasPm = true
  fm : P.hasFm = false
  ts : P.hasTs = false
  hs : P.hasHs = false
  wCT : P.wCT = false
  wCH : P.wCH = false

theorem permitB_iff_pm (P : EPar) (c : Cfg) (hT : P.wCT = false) (hH : P.wCH = false) :
    permitB P c = true ↔ (P.wCP = false ∨ c.pm < P.pmFull) := by
  unfold permitB; cases hP : P.wCP <;> simp [hT, hH]

theorem engaged_iff (P : EPar) (c : Cfg) (hC : P.hasCm = true) :
    engaged P c = true ↔ (P.wPC = true ∧ c.cm = P.cmHi) := by
  unfold engaged; simp [hC]

/-- controlMode kind of a valve as an account: inputs (current command, position readout). -/
def cmM (P : EPar) : RMoore (Int × Int) Int where
  S := Int
  adm := fun c => c = P.cmLo ∨ c = P.cmHi
  step := fun c u c' => CMStep P.cmP c ⟨u.1, (P.wCP = false ∨ u.2 < P.pmFull)⟩ c'
  out := id

/-- portMode kind of a valve as an account (opening drive only, as `pmNext`): inputs (port drop,
stored-command readout). -/
def pmM (P : EPar) : RMoore (Int × Int) Int where
  S := Int
  adm := fun p => P.pmClosed ≤ p ∧ p ≤ P.pmFull
  step := fun p u p' => PMStep P.pmP p ⟨P.pmFull, (P.wPC = true ∧ u.2 = P.cmHi), u.1⟩ p'
  out := id

theorem valve_cfg_eq (P : EPar) (hs : ValveShape P) (c : Cfg) (h : JAdm P c) :
    c = ⟨c.cm, c.pm, 0, 0, 0⟩ := by
  obtain ⟨-, -, -, -, -, h6, -, h8, -, h10⟩ := h
  have a := h6 hs.fm
  have b := h8 hs.ts
  have d := h10 hs.hs
  cases c; simp_all

/-- The binary coupling of the actual control and port kinds, with supplied cross-kind
admissibility `K` read on `(cm, pm, 0, 0, 0)`. -/
def valveK (P : EPar) (K : Cfg → Prop) : RMoore (Int × Int) (Int × Int) :=
  RMoore.couple (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩)

/-- **The joint account of a valve-shaped element is BISIMILAR to the binary `RMoore.couple` of the
control kind (built from `CMStep`) and the port kind (built from `PMStep`)**, for every supplied
cross-kind admissibility `K`.  Includes the limit-switched valve (`wCP`) where cm reads pm.
Supplied: the toy parameters `P` (`ParOK`, `ValveShape`) and `K`.  Proved: the bisimulation along
`c ↦ (cm, pm)`; nothing about actual valves. -/
theorem valve_bisim (P : EPar) (hP : ParOK P) (hs : ValveShape P) (K : Cfg → Prop) :
    RMoore.Bisim (jAccR P K) (valveK P K) (fun c => (c.cm, c.pm))
      (fun _ e => (e.1.cmd, e.1.dropV)) (fun c => (c.cm, c.pm)) := by
  obtain ⟨r1, r2, r3, r4, f1, f2, f3, f4, t1, t2, t3⟩ := hP
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro c ⟨hc, hK⟩
    have := valve_cfg_eq P hs c hc
    obtain ⟨h1, -, h3, -, -, -, -, -, -, -⟩ := hc
    refine ⟨h1 hs.cm, h3 hs.pm, ?_⟩
    rw [this] at hK
    exact hK
  · intro c e c' ⟨hc, _⟩ hst ⟨hc', _⟩
    obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := hst
    refine ⟨?_, ?_⟩
    · exact cmStep_congr (propext (permitB_iff_pm P c hs.wCT hs.wCH)) (j1 hs.cm)
    · exact pmStep_congr (propext (engaged_iff P c hs.cm)) (j3 hs.pm)
  · intro c _; rfl
  · intro c ⟨hc, hK⟩ y t ⟨hA, hB⟩ ⟨ta, tb, tK⟩
    have hce := valve_cfg_eq P hs c hc
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hc
    have hfm := k6 hs.fm
    have hts := k8 hs.ts
    have hhs := k10 hs.hs
    refine ⟨⟨⟨y.1, P.tsLo, y.2, 0, false⟩, ⟨Int.le_refl _, t3, f1, f2⟩⟩,
      ⟨t.1, t.2, c.fm, c.ts, c.hs⟩, rfl, ?_, ?_, rfl⟩
    · refine ⟨fun _ => ?_, fun h => absurd h (by simp [hs.cm]), fun _ => ?_,
        fun h => absurd h (by simp [hs.pm]), fun h => absurd h (by simp [hs.fm]), fun _ => rfl,
        fun h => absurd h (by simp [hs.ts]), fun _ => rfl, fun h => absurd h (by simp [hs.hs]),
        fun _ => rfl⟩
      · exact cmStep_congr (propext (permitB_iff_pm P c hs.wCT hs.wCH)).symm hA
      · exact pmStep_congr (propext (engaged_iff P c hs.cm)).symm hB
    · refine ⟨⟨fun _ => ta, fun h => absurd h (by simp [hs.cm]), fun _ => tb,
        fun h => absurd h (by simp [hs.pm]), fun h => absurd h (by simp [hs.fm]), fun _ => hfm,
        fun h => absurd h (by simp [hs.ts]), fun _ => hts, fun h => absurd h (by simp [hs.hs]),
        fun _ => hhs⟩, ?_⟩
      show K ⟨t.1, t.2, c.fm, c.ts, c.hs⟩
      rw [hfm, hts, hhs]; exact tK

/-- **Coupling the actual control and port kinds commutes up to state isomorphism** (instance of
`RMoore.couple_comm`): which kind is written first is bookkeeping, including the supplied cross-kind
admissibility `K` and the limit-switch feedback (`wCP`).  Proved by instantiation; nothing new
assumed. -/
def valve_couple_comm (P : EPar) (K : Cfg → Prop) :
    RMoore.Iso (valveK P K) (RMoore.couple (pmM P) (cmM P) (fun b a => K ⟨a, b, 0, 0, 0⟩)) :=
  RMoore.couple_comm (cmM P) (pmM P) (fun a b => K ⟨a, b, 0, 0, 0⟩)

/-! ## 7. The supplied toy valve, and the deadlock of a plausible constraint -/

/-- Supplied toy element with all kinds absent and all wiring off (the base of the examples). -/
def base : EPar where
  hasCm := false
  hasPm := false
  hasFm := false
  hasTs := false
  hasHs := false
  cmLo := 0
  cmHi := 1
  offTh := 1
  onTh := 2
  th_ord := by decide
  lo_hi := by decide
  pmClosed := 0
  pmFull := 0
  closed_full := by decide
  pmRate := 0
  act := Actuation.driven
  spring := false
  crack := 0
  leak := 0
  capGain := 0
  fmMin := 0
  fmMax := 0
  fmRate := 0
  rated := 0
  headGain := 0
  res := 0
  res_nonneg := by decide
  tsLo := 0
  tsHi := 0
  tsRate := 0
  trip := 0
  heatSrc := 0
  failed := 0
  fresh := 0
  failed_fresh := by decide
  wearStep := 0
  wPC := false
  wFC := false
  wTC := false
  wTF := false
  wCT := false
  wCH := false
  wCP := false
  wHT := false

/-- Supplied toy premise (not observed evidence): motor-operated valve, no spring return, OPENING
DRIVE ONLY: position moves 3 units/step toward `full = 9` while the stored command is `hi = 1`; holds
otherwise; it never closes.  No limit switch (`wCP = false`). -/
def MV : EPar := { base with
  hasCm := true, hasPm := true, pmFull := 9, closed_full := by decide, pmRate := 3, capGain := 1,
  wPC := true }

/-- The same supplied valve with the limit switch wired (`wCP = true`: the control kind reads the
position and is inhibited at `pmFull`).  Supplied toy premise, not observed evidence.  **An addition, not a port**:
the frozen source valve `MV` has `wCP = false`; `MVlim` is introduced here. -/
def MVlim : EPar := { MV with wCP := true }

theorem MV_ok : ParOK MV := by decide
theorem MVlim_ok : ParOK MVlim := by decide

theorem MV_shape : ValveShape MV := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem MVlim_shape : ValveShape MVlim := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tr {S : Scale} {a b c : S.α} (h1 : S.le a b) (h2 : S.le b c) : S.le a c := S.le_trans _ _ _ h1 h2

/-- The four constructors of `CMStep` are unique in their successor: `CMStep` is a
functional relation (successor unique; totality not proved here) of (stored value, input), for every `th_ord`.  Proved. -/
theorem cm_functional {S : Scale} (P : CMPar S) {c : S.α} {u : CMInp S} {x y : S.α}
    (hx : CMStep P c u x) (hy : CMStep P c u y) : x = y := by
  have exOnOff : ∀ (_ : S.le P.onTh u.cmd) (_ : S.lt u.cmd P.offTh), False :=
    fun h1 h2 => h2.2 (tr P.th_ord h1)
  have exOnHold : ∀ (_ : S.le P.onTh u.cmd) (_ : S.lt u.cmd P.onTh), False :=
    fun h1 h2 => h2.2 h1
  have exOffHold : ∀ (_ : S.lt u.cmd P.offTh) (_ : S.le P.offTh u.cmd), False :=
    fun h1 h2 => h1.2 h2
  cases hx with
  | trip a => cases hy with
    | trip _ => rfl
    | on b _ => exact absurd b a
    | off b _ => exact absurd b a
    | hold b _ _ => exact absurd b a
  | on a a2 => cases hy with
    | trip b => exact absurd a b
    | on _ _ => rfl
    | off _ b2 => exact (exOnOff a2 b2).elim
    | hold _ _ b3 => exact (exOnHold a2 b3).elim
  | off a a2 => cases hy with
    | trip b => exact absurd a b
    | on _ b2 => exact (exOnOff b2 a2).elim
    | off _ _ => rfl
    | hold _ b2 _ => exact (exOffHold a2 b2).elim
  | hold a a2 a3 => cases hy with
    | trip b => exact absurd a b
    | on _ b2 => exact (exOnHold b2 a3).elim
    | off _ b2 => exact (exOffHold b2 a2).elim
    | hold _ _ _ => rfl

/-- An unengaged, non-spring-return, driven obturator holds its position.  Proved. -/
theorem pm_hold_inv {S : Scale} {P : PMPar S} {p p' t : S.α} {d : Int} {e : Prop}
    (hd : P.actuation = Actuation.driven) (hs : ¬ P.springReturn) (he : ¬ e)
    (h : PMStep P p ⟨t, e, d⟩ p') : p' = p := by
  cases h with
  | drive _ h2 _ _ => exact absurd h2 he
  | holdPos => rfl
  | spring _ _ h3 _ => exact absurd h3 hs
  | selfOpen h1 _ _ => rw [hd] at h1; cases h1
  | selfClose h1 _ _ => rw [hd] at h1; cases h1

/-- A plausible-sounding but unearned SUPPLIED cross-kind constraint: "an open obturator implies the
stored command is inhibit". -/
@[reducible] def Kopen (c : Cfg) : Prop := c.pm = MV.pmClosed ∨ c.cm = MV.cmLo

/-- **Deadlock of the actual coupled kinds under `Kopen`** (supplied toy valve `MV`, no limit
switch): the configuration (command Off, obturator at 6) is `Kopen`-admissible, and under the current
command On every successor violates `Kopen`: the stored command must latch On (a latch with the
command above pick-up), and the unengaged obturator without spring return cannot move.  Proved by
unfolding the kind steps; says nothing about valves other than `MV`. -/
theorem MV_Kopen_deadlock :
    (valveK MV Kopen).adm ((0:Int), (6:Int)) ∧
    ∃ x, ∀ s', ¬ ((valveK MV Kopen).step ((0:Int), (6:Int)) x s' ∧ (valveK MV Kopen).adm s') := by
  refine ⟨⟨Or.inl rfl, ⟨by decide, by decide⟩, Or.inr rfl⟩, ((2:Int), (0:Int)), ?_⟩
  rintro ⟨(a : Int), (b : Int)⟩ ⟨⟨hc, hp⟩, _, _, hR⟩
  have hc' : CMStep MV.cmP (0:Int) ⟨(2:Int), (MV.wCP = false ∨ (6:Int) < MV.pmFull)⟩ a := hc
  have ha : (a : Int) = 1 := cm_functional MV.cmP hc'
    (CMStep.on (S := Scale.int .demand) (u := ⟨(2:Int), (MV.wCP = false ∨ (6:Int) < MV.pmFull)⟩)
      (Or.inl rfl) (show MV.onTh ≤ 2 by decide))
  have hp' : PMStep MV.pmP (6:Int) ⟨MV.pmFull, (MV.wPC = true ∧ (0:Int) = MV.cmHi), (0:Int)⟩ b := hp
  have hb : (b : Int) = 6 :=
    pm_hold_inv (P := MV.pmP) (by decide) (fun h => by cases h) (by decide) hp'
  subst ha; subst hb
  revert hR; decide

/-! ## 8. The limit-switch flag on (`wCP = true`) -/

/-- **Limit-switch lockout in the coupled kinds.**  In the coupling `valveK MVlim K` (limit switch
wired), from any state whose obturator reading is `pmFull = 9`, every control-kind successor is the
inhibit level `cmLo = 0`, for every stored value and every command (trip dominates).  Supplied: the
toy valve `MVlim`.  Proved: from `CMStep.trip` and `cm_functional`.  The pm-kind component is
unconstrained here. -/
theorem MVlim_lockout (K : Cfg → Prop) (cmd c a : Int) (p b : Int)
    (hp : p = 9)
    (h : (valveK MVlim K).step (c, p) (cmd, (0:Int)) (a, b)) : a = 0 := by
  have hc : CMStep MVlim.cmP c ⟨cmd, (MVlim.wCP = false ∨ p < MVlim.pmFull)⟩ a := h.1
  have hnp : ¬ (MVlim.wCP = false ∨ p < MVlim.pmFull) := by
    subst hp; decide
  exact cm_functional MVlim.cmP hc (CMStep.trip (S := Scale.int .demand)
    (u := ⟨cmd, (MVlim.wCP = false ∨ p < MVlim.pmFull)⟩) hnp)

/-- In `valveK MVlim K` the obturator reading `pmFull` is held by the port kind when the stored
command readout is not `cmHi`: the drive is unengaged and there is no spring return.  Supplied: toy
valve `MVlim`.  Proved by `pm_hold_inv`. -/
theorem MVlim_pm_hold (K : Cfg → Prop) (x : Int × Int) (c a b : Int) (hc : c ≠ 1)
    (h : (valveK MVlim K).step (c, (9:Int)) x (a, b)) : b = 9 := by
  have hp : PMStep MVlim.pmP (9:Int) ⟨MVlim.pmFull, (MVlim.wPC = true ∧ c = MVlim.cmHi), x.2⟩ b := h.2
  exact pm_hold_inv (P := MVlim.pmP) (by decide) (fun h => by cases h) (by
    rintro ⟨-, h2⟩; exact hc h2) hp

end ASIInterp.Valve
