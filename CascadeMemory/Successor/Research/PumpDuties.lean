import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Three pumps in one storm: duties, bearers, capacity, readiness and readings (B055)

Nothing here is adopted.  Research module on release 1.0.1.  Small finite models only.

* `Obstructed`: a delivery requirement is not a duty tested on the pump's own record.
* `UnderCapacity`: breach without loss; a dry basement does not fix but-for contribution.
* `Standby`: vacuous compliance on an uncalled night; readiness is a disposition the record leaves open.
* `Readings`: one figure read as requirement, claim or recommendation; acceptance as amendment vs as
  admission.

The contribution notions (`OnlyAt`, `Pivotal`, `Equipped`, `CanMatterAt`) are restated verbatim from
`B3A08.Contribution` (card ntj9an97, exp:65074903006883cc580ad3e9325fe4514288df19,
COMMISSIONS/B3-A08/organized/Contribution.lean), which is not importable here (it lives at another commit
and imports the N-r2 `Cascade.Assembly`).  `criterion_as_admission` is restated verbatim from
`CascadeResearch.A07.criterion_as_admission` (exp:15058c290f0bb94524939b78cb622dda0d61288c,
COMMISSIONS/B3-A07/attribution/Readings.lean) for the same reason.
-/

set_option autoImplicit false

namespace CascadeResearch.B055

open Cascade.Answer Cascade.Family

/-! ## Restated contribution notions (verbatim bodies from `B3A08.Contribution`) -/

namespace Contribution

variable {ι : Type} {X : ι → Type}

/-- `x'` differs from `x` at most at `i`. -/
def OnlyAt (i : ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ≠ i → x j = x' j

/-- But-for contribution. -/
def Pivotal (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyAt i x x' ∧ x' ∉ C

/-- Equipped to matter for `C`. -/
def Equipped (Γ C : Set (∀ i, X i)) (i : ι) : Prop := ∃ x, Pivotal Γ C i x

/-- Contribution under a contingency on the other coordinates (value-level capacity). -/
def CanMatterAt (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ w, w i = x i ∧ Pivotal Γ C i w

/-- **But-for reads the family only at the one-coordinate variants of `x`.**  Two families that agree on
the configurations differing from `x` at most at `i` give the same but-for verdict at `x`. -/
theorem pivotal_congr {Γ Γ' C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i}
    (h : ∀ x', OnlyAt i x x' → (x' ∈ Γ ↔ x' ∈ Γ')) : Pivotal Γ C i x ↔ Pivotal Γ' C i x := by
  constructor
  · rintro ⟨hx, hC, x', hx', ho, hn⟩
    exact ⟨(h x (fun _ _ => rfl)).1 hx, hC, x', (h x' ho).1 hx', ho, hn⟩
  · rintro ⟨hx, hC, x', hx', ho, hn⟩
    exact ⟨(h x (fun _ _ => rfl)).2 hx, hC, x', (h x' ho).2 hx', ho, hn⟩

/-- **A coordinate the criterion does not read is never but-for.**  If `C` depends only on coordinate
`j ≠ i` (for instance a law-determined "flooded" coordinate), no admitted change at `i` alone defeats it. -/
theorem not_pivotal_of_reads_other {Γ C : Set (∀ i, X i)} {i j : ι} (hij : i ≠ j)
    (hC : ∀ x y : ∀ i, X i, x j = y j → (x ∈ C ↔ y ∈ C)) (x : ∀ i, X i) : ¬ Pivotal Γ C i x := by
  rintro ⟨-, hx, x', -, ho, hn⟩
  exact hn ((hC x x' (ho j (Ne.symm hij))).1 hx)

end Contribution

open Contribution

/-! ## Window locality and answer-field helpers -/

/-- A verdict `D` is **local to the window** `W` on the admitted family `Γ`: admitted configurations that
agree on `W` get the same verdict. -/
def LocalOn {ι : Type} {X : ι → Type} {V : Type} (Γ : Set (∀ i, X i)) (W : Set ι)
    (D : (∀ i, X i) → V) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, (∀ i ∈ W, x i = y i) → D x = D y

theorem field_eq_singleton {M A : Type} {Γ : Set M} {q : M → A} {a : A}
    (h : Field.Determined Γ q a) : Field Γ q = {a} := by
  unfold Field
  ext b
  constructor
  · rintro ⟨m, hm, rfl⟩; exact h.2 m hm
  · rintro rfl
    obtain ⟨m, hm⟩ := h.1
    exact ⟨m, hm, h.2 m hm⟩

/-! ## 1. The obstructed pump: who bears "deliver"? -/

namespace Obstructed

/-- Coordinates: `0` = pump developed the required pressure `p`, `1` = line obstructed `o`,
`2` = water delivered `d`.  (The pump is commanded throughout the storm.) -/
abbrev Cfg := Fin 3 → Bool

/-- Admitted family: the delivery law `d = p ∧ ¬ o`. -/
def law : Set Cfg := {x | x 2 = (x 0 && !x 1)}

/-- Duty A, "develop pressure when commanded": reads `p`. -/
def develop (x : Cfg) : Bool := x 0
/-- Requirement B, "deliver": reads `d`. -/
def deliver (x : Cfg) : Bool := x 2
/-- Line-clearance duty: reads `o`. -/
def clearLine (x : Cfg) : Bool := !x 1

/-- The pump's window. -/
def pump : Set (Fin 3) := {0}
/-- The clearance holder's window. -/
def line : Set (Fin 3) := {1}

def hClear : Cfg := ![true, false, true]
def hObs : Cfg := ![true, true, false]

theorem hClear_mem : hClear ∈ law := rfl
theorem hObs_mem : hObs ∈ law := rfl

/-- Same pump record, different obstruction (delivery then differs by the law). -/
theorem same_pump_record : hClear 0 = hObs 0 ∧ hClear 1 ≠ hObs 1 := ⟨rfl, by decide⟩

/-- **Same verdict under A, different verdicts under B.** -/
theorem A_same_B_differs :
    develop hClear = true ∧ develop hObs = true ∧ deliver hClear = true ∧ deliver hObs = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem develop_local : LocalOn law pump develop :=
  fun _ _ _ _ h => h 0 rfl

theorem clearLine_local : LocalOn law line clearLine :=
  fun _ _ _ _ h => by simp only [clearLine, h 1 rfl]

/-- **B is not window-local to the pump.** -/
theorem deliver_not_local : ¬ LocalOn law pump deliver := fun h =>
  absurd (h hClear hClear_mem hObs hObs_mem (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; rfl))
    (by decide)

/-- **No set on the pump's window equals B on the admitted family.** -/
theorem deliver_no_window_set : ¬ ∃ T : Set Bool, ∀ x ∈ law, (deliver x = true ↔ x 0 ∈ T) := by
  rintro ⟨T, hT⟩
  have h1 := (hT hClear hClear_mem).1 rfl
  have h2 : deliver hObs = true := (hT hObs hObs_mem).2 h1
  exact absurd h2 (by decide)

/-- Every verdict local to the pump agrees on the two histories. -/
theorem pump_local_agrees {V : Type} (D : Cfg → V) (hD : LocalOn law pump D) : D hObs = D hClear :=
  hD hObs hObs_mem hClear hClear_mem (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; rfl)

/-- **On the obstructed history "deliver" fails while every pump-local duty the working pump meets is
met.** -/
theorem obstructed_failure :
    deliver hObs = false ∧ develop hObs = true ∧
      ∀ D : Cfg → Bool, LocalOn law pump D → D hClear = true → D hObs = true :=
  ⟨rfl, rfl, fun D hD h => (pump_local_agrees D hD).trans h⟩

/-- **No pump-local duty is sound for "deliver" and met by the working pump.** -/
theorem no_sound_pump_local (D : Cfg → Bool) (hD : LocalOn law pump D)
    (hsound : ∀ x ∈ law, D x = true → deliver x = true) : D hClear = false := by
  cases h : D hClear
  · rfl
  · have := hsound hObs hObs_mem ((pump_local_agrees D hD).trans h)
    exact absurd this (by decide)

/-- **{A, clearance} is sound (and complete) for "deliver" on the admitted family.** -/
theorem assignment_sound : ∀ x ∈ law, develop x = true → clearLine x = true → deliver x = true := by
  intro x hx h1 h2
  have hx' : x 2 = (x 0 && !x 1) := hx
  simp only [develop, clearLine, deliver] at h1 h2 ⊢
  rw [hx', h1, h2]; rfl

theorem assignment_exact : ∀ x ∈ law, deliver x = (develop x && clearLine x) := fun _ hx => hx

end Obstructed

/-! ## 2. The under-capacity pump: breach without loss -/

namespace UnderCapacity

/-- Coordinates (all `Fin 3`): `0` = storm demand `q` (0 none, 1 low, 2 high, in rate units);
`1` = pump rate `c` (1 short, 2 spec); `2` = pump running `r` (0 off, 1 running).  Flooding is not a
coordinate: it is computed by the law below (see `flood_coordinate_never_pivotal` for why). -/
abbrev Cfg := Fin 3 → Fin 3

def demand (x : Cfg) : ℕ := (x 0).val
def pumped (x : Cfg) : ℕ := if x 2 = 0 then 0 else (x 1).val

/-- **The law**: the basement stays dry iff demand does not exceed what is pumped; flooded iff
`pumped < demand`. -/
def dry : Set Cfg := {x | demand x ≤ pumped x}

/-- Admitted: rate short or spec, pump off or running, demand free. -/
def Γ : Set Cfg := {x | (x 1 = 1 ∨ x 1 = 2) ∧ (x 2 = 0 ∨ x 2 = 1)}
/-- Demand fixed low by a law. -/
def ΓLow : Set Cfg := {x | x ∈ Γ ∧ x 0 = 1}
/-- A float-switch law: the pump runs iff there is demand. -/
def ΓFloat : Set Cfg := {x | x ∈ Γ ∧ (x 2 = 1 ↔ x 0 ≠ 0)}

/-- Specified-capacity duty `S`. -/
def specCap : Set Cfg := {x | x 1 = 2}
/-- Demand-relative requirement: rate at least demand. -/
def meetsDemand : Set Cfg := {x | demand x ≤ (x 1).val}

/-- Actual night: low demand, short rate, running (dry). -/
def actual : Cfg := fun _ => 1
/-- The same night with the pump off. -/
def offAt : Cfg := fun i => if i = 2 then 0 else 1
/-- No demand, short rate, running. -/
def noDemand : Cfg := fun i => if i = 0 then 0 else 1

theorem actual_mem : actual ∈ Γ := by show (_ ∨ _) ∧ (_ ∨ _); decide
theorem actual_dry : actual ∈ dry := by show demand actual ≤ pumped actual; decide
theorem offAt_mem : offAt ∈ Γ := by show (_ ∨ _) ∧ (_ ∨ _); decide
theorem offAt_flooded : offAt ∉ dry := by show ¬ demand offAt ≤ pumped offAt; decide
theorem offAt_only : OnlyAt 2 actual offAt := by intro j; revert j; decide

/-- **(a) Breach without loss**: `S` breached, no flood. -/
theorem breach_without_loss : actual ∈ Γ ∧ actual ∉ specCap ∧ actual ∈ dry :=
  ⟨actual_mem, by show ¬ actual 1 = 2; decide, actual_dry⟩

/-- In the free family the running pump is but-for for "dry". -/
theorem running_pivotal : Pivotal Γ dry 2 actual :=
  ⟨actual_mem, actual_dry, offAt, offAt_mem, offAt_only, offAt_flooded⟩

theorem actual_mem_low : actual ∈ ΓLow := ⟨actual_mem, rfl⟩
theorem actual_mem_float : actual ∈ ΓFloat := ⟨actual_mem, by decide⟩

/-- **(b) Same actual history, different families, different but-for verdicts**: under the float-switch
law no admitted variant has the pump off at demand, so the pump is not but-for. -/
theorem running_not_pivotal_float : ¬ Pivotal ΓFloat dry 2 actual := by
  rintro ⟨-, -, x', ⟨-, hfl⟩, hOnly, hn⟩
  have h0 : x' 0 = 1 := (hOnly 0 (by decide)).symm
  have h1 : x' 1 = 1 := (hOnly 1 (by decide)).symm
  have h2 : x' 2 = 1 := hfl.2 (by rw [h0]; decide)
  apply hn
  show demand x' ≤ pumped x'
  simp [demand, pumped, h0, h1, h2]

theorem families_separate_pivotal :
    actual ∈ Γ ∧ actual ∈ ΓFloat ∧ Pivotal Γ dry 2 actual ∧ ¬ Pivotal ΓFloat dry 2 actual :=
  ⟨actual_mem, actual_mem_float, running_pivotal, running_not_pivotal_float⟩

/-- **Fixing demand by a law does not change the but-for verdict** (the lead's suggested example does
not separate): but-for holds demand at its actual value, so `ΓLow` and `Γ` agree. -/
theorem demand_law_irrelevant_to_pivotal : Pivotal ΓLow dry 2 actual ↔ Pivotal Γ dry 2 actual := by
  apply pivotal_congr
  intro x' ho
  have h0 : x' 0 = 1 := (ho 0 (by decide)).symm
  exact ⟨fun h => h.1, fun h => ⟨h, h0⟩⟩

def wSpec : Cfg := fun i => if i = 0 then 2 else if i = 1 then 2 else 1
def wShort : Cfg := fun i => if i = 0 then 2 else 1

/-- Where fixing demand does matter: the rate is equipped to matter for "dry" when demand is free
(at high demand) ... -/
theorem rate_equipped_free : Equipped Γ dry 1 :=
  ⟨wSpec, by show (_ ∨ _) ∧ (_ ∨ _); decide, by show demand wSpec ≤ pumped wSpec; decide, wShort,
    by show (_ ∨ _) ∧ (_ ∨ _); decide, by intro j; revert j; decide,
    by show ¬ demand wShort ≤ pumped wShort; decide⟩

/-- ... and not equipped at all when demand is fixed low. -/
theorem rate_not_equipped_low : ¬ Equipped ΓLow dry 1 := by
  rintro ⟨x, ⟨⟨-, hr⟩, hq⟩, hC, x', ⟨⟨hc', -⟩, hq'⟩, hOnly, hn⟩
  have h2 : x' 2 = x 2 := (hOnly 2 (by decide)).symm
  have hC' : demand x ≤ pumped x := hC
  have hn' : ¬ demand x' ≤ pumped x' := hn
  simp only [demand, pumped, hq, hq', h2] at hC' hn'
  rcases hr with h | h <;> rcases hc' with h' | h' <;> simp [h, h'] at hC' hn'

/-- The short rate can never matter for "dry" (it cannot be but-for in any admitted contingency). -/
theorem short_rate_cannot_matter : ¬ CanMatterAt Γ dry 1 actual := by
  rintro ⟨-, -, w, hw, -, hC, x', ⟨hc', -⟩, hOnly, hn⟩
  have hw1 : w 1 = 1 := hw
  have h0 : x' 0 = w 0 := (hOnly 0 (by decide)).symm
  have h2 : x' 2 = w 2 := (hOnly 2 (by decide)).symm
  have hC' : demand w ≤ pumped w := hC
  have hn' : ¬ demand x' ≤ pumped x' := hn
  simp only [demand, pumped, h0, h2, hw1] at hC' hn'
  rcases hc' with h' | h' <;> by_cases hw2 : w 2 = 0 <;> simp [hw2, h'] at hC' hn' <;> omega

def record : Set Cfg := restrict Γ (fun x => x ∈ dry ∧ x 1 = 1 ∧ x 2 = 1)
def recordDry : Set Cfg := restrict Γ (fun x => x ∈ dry)

theorem not_pivotal_noDemand : ¬ Pivotal Γ dry 2 noDemand := by
  rintro ⟨-, -, x', -, hOnly, hn⟩
  have h0 : x' 0 = 0 := (hOnly 0 (by decide)).symm
  apply hn
  show demand x' ≤ pumped x'
  simp [demand, h0]

theorem noDemand_mem : noDemand ∈ Γ := by show (_ ∨ _) ∧ (_ ∨ _); decide
theorem noDemand_dry : noDemand ∈ dry := by show demand noDemand ≤ pumped noDemand; decide

/-- **With the family fixed, the record "dry, short rate, running" (demand unobserved) leaves "the pump
prevented flooding" (but-for) open.** -/
theorem record_leaves_pivotal_open : Field.Underdetermined record (fun x => Pivotal Γ dry 2 x) :=
  ⟨actual, ⟨actual_mem, actual_dry, rfl, rfl⟩, noDemand,
    ⟨noDemand_mem, noDemand_dry, by decide, by decide⟩,
    fun h => not_pivotal_noDemand (cast h running_pivotal)⟩

/-- A fortiori the record "dry" alone leaves it open. -/
theorem dry_alone_leaves_pivotal_open : Field.Underdetermined recordDry (fun x => Pivotal Γ dry 2 x) :=
  ⟨actual, ⟨actual_mem, actual_dry⟩, noDemand, ⟨noDemand_mem, noDemand_dry⟩,
    fun h => not_pivotal_noDemand (cast h running_pivotal)⟩

/-- **(c) "The low rate was all the storm demanded"**: on the actual night the demand-relative
requirement is met while `S` is breached. -/
theorem demand_relative_vs_spec : actual ∈ meetsDemand ∧ actual ∉ specCap :=
  ⟨by show demand actual ≤ (actual 1).val; decide, by show ¬ actual 1 = 2; decide⟩

/-- Boundary (why flooding is computed, not a coordinate): with a separate law-fixed flood coordinate,
a criterion reading only that coordinate makes no other coordinate but-for. -/
theorem flood_coordinate_never_pivotal {Y : Type} (Δ : Set (Fin 4 → Y)) (dryVal : Y) (x : Fin 4 → Y)
    (i : Fin 4) (hi : i ≠ 3) : ¬ Pivotal Δ {y | y 3 = dryVal} i x :=
  not_pivotal_of_reads_other hi (fun a b h => by show a 3 = dryVal ↔ b 3 = dryVal; rw [h]) x

end UnderCapacity

/-! ## 3. The standby pump: vacuous compliance and readiness -/

namespace Standby

/-- A disposition: delivered as a function of called. -/
abbrev Disp := Bool → Bool

structure Hist where
  called : Bool
  delivered : Bool

def run (f : Disp) (c : Bool) : Hist := ⟨c, f c⟩

def deliverWhenCalled (h : Hist) : Bool := !h.called || h.delivered
def idleUntilCalled (h : Hist) : Bool := h.called || !h.delivered
/-- Readiness. -/
def ready (f : Disp) : Bool := f true

def Γ : Set Disp := Set.univ
/-- The actual night's evidence: never called, nothing delivered. -/
def record : Set Disp := restrict Γ (fun f => (run f false).delivered = false)
/-- Add a called drill with observed delivery `o`. -/
def drill (o : Bool) : Set Disp := restrict record (fun f => (run f true).delivered = o)

/-- **"Deliver when called" is met on the uncalled night by every disposition.** -/
theorem deliver_vacuous (f : Disp) : deliverWhenCalled (run f false) = true := rfl

/-- "Idle until called" on the actual night reads the disposition at `false`. -/
theorem idle_actual (f : Disp) : idleUntilCalled (run f false) = !f false := rfl

/-- A pump that never delivers meets "deliver when called" on the actual night and is not ready. -/
theorem dead_pump_complies :
    deliverWhenCalled (run (fun _ => false) false) = true ∧ ready (fun _ => false) = false := ⟨rfl, rfl⟩

/-- **Readiness is not determined by the actual record.** -/
theorem ready_open : Field.Underdetermined record ready :=
  ⟨id, ⟨trivial, rfl⟩, fun _ => false, ⟨trivial, rfl⟩, by decide⟩

/-- **"Idle until called" is determined true on the record.** -/
theorem idle_determined : Field.Determined record (fun f => idleUntilCalled (run f false)) true :=
  ⟨⟨id, trivial, rfl⟩, fun f ⟨_, hf⟩ => by
    show (false || !f false) = true
    have : f false = false := hf
    rw [this]; rfl⟩

/-- "Deliver when called", evaluated on the actual night, is determined true even over every
disposition (vacuously). -/
theorem deliver_determined_everywhere :
    Field.Determined Γ (fun f => deliverWhenCalled (run f false)) true :=
  ⟨⟨id, trivial⟩, fun f _ => deliver_vacuous f⟩

/-- Read as a disposition property (all histories), "deliver when called" is readiness. -/
theorem deliver_disposition_iff_ready (f : Disp) :
    (∀ c, deliverWhenCalled (run f c) = true) ↔ ready f = true := by
  constructor
  · intro h; simpa [deliverWhenCalled, run, ready] using h true
  · intro h c; cases c
    · rfl
    · simpa [deliverWhenCalled, run, ready] using h

/-- **A called drill determines readiness** (whatever it shows). -/
theorem drill_settles (o : Bool) : Field.Determined (drill o) ready o :=
  ⟨⟨fun c => c && o, ⟨trivial, rfl⟩, by cases o <;> rfl⟩, fun _ ⟨_, h⟩ => h⟩

end Standby

/-! ## 4. Same history, different terms -/

namespace Readings

/-- Restated verbatim from `CascadeResearch.A07.criterion_as_admission` (exp:15058c29…). -/
theorem criterion_as_admission {M : Type} (Γ : Set M) (κ : M → Bool) (E : M → Prop)
    (hE : ∀ m ∈ Γ, E m → κ m = false) (hne : (restrict Γ E).Nonempty) :
    Field (restrict Γ E) κ = {false} ∧ Field (restrict Γ fun m => κ m = true) κ ⊆ {true} ∧
      restrict (restrict Γ fun m => κ m = true) E = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨m, ⟨hm, he⟩, rfl⟩; exact hE m hm he
    · intro hb
      rw [Set.mem_singleton_iff] at hb; subst hb
      obtain ⟨m, hm, he⟩ := hne
      exact ⟨m, ⟨hm, he⟩, hE m hm he⟩
  · rintro _ ⟨m, ⟨-, hk⟩, rfl⟩; exact hk
  · ext m
    constructor
    · rintro ⟨⟨hm, hk⟩, he⟩
      rw [hE m hm he] at hk
      exact absurd hk (by decide)
    · intro h; exact h.elim

/-- A history: (installed capacity, measured capacity), in units. -/
abbrev Hist := Fin 3 × Fin 3

/-- The figure. -/
def κ : ℕ := 2
def cap (h : Hist) : ℕ := h.1.val
def meas (h : Hist) : ℕ := h.2.val

/-- Exact measurement law. -/
def exactLaw : Set Hist := {h | h.1 = h.2}
/-- Measurement within one unit. -/
def tolLaw : Set Hist := {h | cap h ≤ meas h + 1 ∧ meas h ≤ cap h + 1}

/-- The evidence: measured capacity 1 (short of `κ`). -/
def evidence (Γ : Set Hist) : Set Hist := restrict Γ (fun h => meas h = 1)

inductive Verdict | met | breached
  deriving DecidableEq

/-- (a) `κ` as a requirement on the tested equipment: a verdict on the record. -/
def asRequirement (h : Hist) : Option Verdict := some (if κ ≤ meas h then .met else .breached)
/-- (b) `κ` as a claim about the equipment: "capacity ≥ κ". -/
def asClaim (h : Hist) : Bool := decide (κ ≤ cap h)
/-- (c) `κ` as a recommendation: no failure criterion, no verdict. -/
def asRecommendation (_ : Hist) : Option Verdict := none

def actual : Hist := (1, 1)

theorem actual_exact : actual ∈ evidence exactLaw := ⟨rfl, rfl⟩
theorem actual_tol : actual ∈ evidence tolLaw :=
  ⟨by show cap actual ≤ meas actual + 1 ∧ meas actual ≤ cap actual + 1; decide, rfl⟩

/-- **Three readings of one history.** -/
theorem actual_readings :
    asRequirement actual = some .breached ∧ asClaim actual = false ∧ asRecommendation actual = none ∧
      asRequirement actual ≠ asRecommendation actual := ⟨rfl, rfl, rfl, by decide⟩

theorem requirement_field (Γ : Set Hist) (hne : (evidence Γ).Nonempty) :
    Field (evidence Γ) asRequirement = {some .breached} :=
  field_eq_singleton ⟨hne, fun h ⟨_, hm⟩ => by simp [asRequirement, hm, κ]⟩

/-- Under exact measurement the claim's field on the evidence is `{false}`. -/
theorem claim_field_exact : Field (evidence exactLaw) asClaim = {false} :=
  field_eq_singleton ⟨⟨actual, actual_exact⟩, fun h ⟨hl, hm⟩ => by
    have hl' : h.1 = h.2 := hl
    have hm' : h.2.val = 1 := hm
    simp [asClaim, cap, κ, hl', hm']⟩

theorem recommendation_field (Γ : Set Hist) (hne : Γ.Nonempty) : Field Γ asRecommendation = {none} :=
  field_eq_singleton ⟨hne, fun _ _ => rfl⟩

/-- Boundary: with a tolerance, the requirement stays breached on the evidence but the claim is open. -/
theorem claim_open_tol : Field.Underdetermined (evidence tolLaw) asClaim :=
  ⟨actual, actual_tol, (2, 1),
    ⟨by show cap ((2, 1) : Hist) ≤ meas ((2, 1) : Hist) + 1 ∧ meas ((2, 1) : Hist) ≤ cap ((2, 1) : Hist) + 1
        decide, rfl⟩, by decide⟩

/-! ### Acceptance of a deviation -/

/-- Duty `D`: measured capacity at least `κ`. -/
def dutyMet (h : Hist) : Bool := decide (κ ≤ meas h)
/-- Accepted deviation `A`: measured capacity 1. -/
def acceptedDev (h : Hist) : Bool := decide (meas h = 1)
/-- The amended duty `D ∪ A`. -/
def amendedMet (h : Hist) : Bool := dutyMet h || acceptedDev h

/-- **Acceptance as amendment records the miss**: on the evidence "was `D` met?" stays determined false
while the amended duty is determined met. -/
theorem acceptance_records_miss :
    Field.Determined (evidence exactLaw) dutyMet false ∧
      Field.Determined (evidence exactLaw) amendedMet true :=
  ⟨⟨⟨actual, actual_exact⟩, fun h ⟨_, hm⟩ => by simp [dutyMet, hm, κ]⟩,
   ⟨⟨actual, actual_exact⟩, fun h ⟨_, hm⟩ => by simp [amendedMet, acceptedDev, hm]⟩⟩

/-- **Acceptance as admission empties the evidence family**: restricting the admitted family to `D`
makes `D` vacuously true on what remains, and the same evidence leaves nothing. -/
theorem acceptance_as_admission :
    Field (evidence exactLaw) dutyMet = {false} ∧
      Field (restrict exactLaw fun h => dutyMet h = true) dutyMet ⊆ {true} ∧
      restrict (restrict exactLaw fun h => dutyMet h = true) (fun h => meas h = 1) = ∅ :=
  criterion_as_admission exactLaw dutyMet (fun h => meas h = 1)
    (fun h _ hm => by simp [dutyMet, hm, κ]) ⟨actual, actual_exact⟩

/-- The contrast in one statement: after amendment the evidence family is nonempty and the miss is
recorded; after admission it is empty. -/
theorem amendment_vs_admission :
    (evidence exactLaw).Nonempty ∧ (∃ h ∈ evidence exactLaw, dutyMet h = false ∧ amendedMet h = true) ∧
      restrict (restrict exactLaw fun h => dutyMet h = true) (fun h => meas h = 1) = ∅ :=
  ⟨⟨actual, actual_exact⟩, ⟨actual, actual_exact, rfl, rfl⟩, acceptance_as_admission.2.2⟩

end Readings

end CascadeResearch.B055
