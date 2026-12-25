import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import CascadeMemory.DutyAssignment.Contribution.ButFor
import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.Reference.Kinds.ReadingFrames
import CascadeMemory.Support.Relevance.QuestionRelevance

/-!
# Three pumps in one storm: duties, bearers, capacity, readiness and readings

A coordinate that the criterion does not read is never but-for (`not_pivotal_of_readsOnly`), and the but-for verdict at
`x` depends on the family only at the one-coordinate variants of `x` (`pivotal_congr`).  Finite models:

* `Obstructed`: a verdict is *local* to a window when the window determines it on the admitted family
  (`Support.Relevance.Determines`).  "Deliver" is not local to the pump's window, and no pump-local duty met by the
  working pump is sound for it (`no_sound_pump_local`).  Developing pressure and keeping the line clear are together
  equivalent to it (`assignment_exact`).
* `UnderCapacity`: the specified capacity is breached without a flood (`breach_without_loss`).  One history has
  different but-for verdicts in different families (`families_separate_pivotal`), and the record of a dry night leaves
  the but-for question open (`record_leaves_pivotal_open`).
* `Standby`: the record of an uncalled night leaves readiness open (`ready_open`); a called drill determines it
  (`drill_settles`).  A disposition meets "deliver when called" in every case iff it is ready
  (`deliver_disposition_iff_ready`).
* `Readings`: one figure read as a requirement on measured capacity (`requirement_field`) and as a claim about installed
  capacity (`claim_field_exact`, `claim_open_tol`); an accepted deviation as an amendment of the duty
  (`acceptance_records_miss`) and as a restriction of the admitted family (`acceptance_as_admission`).
-/

set_option autoImplicit false

open Cascade.DutyAssignment.Contribution (CanMatterAt Equipped OnlyAt Pivotal)
open Cascade.Reference.Kinds.ReadingFrames (criterion_as_admission)
open Cascade.Support.Relevance (Determines)

namespace Cascade.DutyAssignment.Contribution

theorem not_pivotal_of_readsOnly {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {i : ι} {s : Set ι}
    (hC : Form.Splits.LocalHull.ReadsOnly s (· ∈ C)) (hi : i ∉ s) (x : ∀ i, X i) : ¬ Pivotal Γ C i x := by
  rintro ⟨-, hx, x', -, ho, hn⟩
  exact hn ((hC x x' fun j hj => ho j fun h => hi (h ▸ hj)).1 hx)

end Cascade.DutyAssignment.Contribution

namespace Cascade.DutyAssignment.Services.PumpDuties

open Cascade.Answer Cascade.Family

/-! ## But-for contribution depends on the family only near the history -/

namespace Contribution

variable {ι : Type} {X : ι → Type}

theorem pivotal_congr {Γ Γ' C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i}
    (h : ∀ x', OnlyAt i x x' → (x' ∈ Γ ↔ x' ∈ Γ')) : Pivotal Γ C i x ↔ Pivotal Γ' C i x := by
  constructor
  · rintro ⟨hx, hC, x', hx', ho, hn⟩
    exact ⟨(h x (fun _ _ => rfl)).1 hx, hC, x', (h x' ho).1 hx', ho, hn⟩
  · rintro ⟨hx, hC, x', hx', ho, hn⟩
    exact ⟨(h x (fun _ _ => rfl)).2 hx, hC, x', (h x' ho).2 hx', ho, hn⟩

end Contribution

open PumpDuties.Contribution

/-! ## 1. The obstructed pump -/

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

theorem develop_local : Determines law develop pump :=
  fun _ _ _ _ h => h 0 rfl

theorem clearLine_local : Determines law clearLine line :=
  fun _ _ _ _ h => by simp only [clearLine, h 1 rfl]

theorem deliver_not_local : ¬ Determines law deliver pump := fun h =>
  absurd (h hClear hClear_mem hObs hObs_mem (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; rfl))
    (by decide)

theorem pump_local_agrees {V : Type} (D : Cfg → V) (hD : Determines law D pump) : D hObs = D hClear :=
  hD hObs hObs_mem hClear hClear_mem (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; rfl)

theorem no_sound_pump_local (D : Cfg → Bool) (hD : Determines law D pump)
    (hsound : ∀ x ∈ law, D x = true → deliver x = true) : D hClear = «false» := by
  cases h : D hClear
  · rfl
  · have := hsound hObs hObs_mem ((pump_local_agrees D hD).trans h)
    exact absurd this (by decide)

theorem assignment_exact : ∀ x ∈ law, deliver x = (develop x && clearLine x) := fun _ hx => hx

end Obstructed

/-! ## 2. The under-capacity pump: breach without loss -/

namespace UnderCapacity

/-- Coordinates (all `Fin 3`): `0` = storm demand `q` (0 none, 1 low, 2 high, in rate units);
`1` = pump rate `c` (1 short, 2 spec); `2` = pump running `r` (0 off, 1 running).  Flooding is not a
coordinate: it is computed by `dry`. -/
abbrev Cfg := Fin 3 → Fin 3

def demand (x : Cfg) : ℕ := (x 0).val
def pumped (x : Cfg) : ℕ := if x 2 = 0 then 0 else (x 1).val

/-- The basement stays dry iff demand does not exceed what is pumped. -/
def dry : Set Cfg := {x | demand x ≤ pumped x}

/-- Admitted: rate short or spec, pump off or running, demand free. -/
def Γ : Set Cfg := {x | (x 1 = 1 ∨ x 1 = 2) ∧ (x 2 = 0 ∨ x 2 = 1)}
/-- Demand fixed low by a law. -/
def ΓLow : Set Cfg := {x | x ∈ Γ ∧ x 0 = 1}
/-- A float-switch law: the pump runs iff there is demand. -/
def ΓFloat : Set Cfg := {x | x ∈ Γ ∧ (x 2 = 1 ↔ x 0 ≠ 0)}

/-- Specified-capacity duty `S`. -/
def specCap : Set Cfg := {x | x 1 = 2}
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

theorem breach_without_loss : actual ∈ Γ ∧ actual ∉ specCap ∧ actual ∈ dry :=
  ⟨actual_mem, by show ¬ actual 1 = 2; decide, actual_dry⟩

theorem running_pivotal : Pivotal Γ dry 2 actual :=
  ⟨actual_mem, actual_dry, offAt, offAt_mem, offAt_only, offAt_flooded⟩

theorem actual_mem_low : actual ∈ ΓLow := ⟨actual_mem, rfl⟩
theorem actual_mem_float : actual ∈ ΓFloat := ⟨actual_mem, by decide⟩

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

def wSpec : Cfg := fun i => if i = 0 then 2 else if i = 1 then 2 else 1
def wShort : Cfg := fun i => if i = 0 then 2 else 1

theorem rate_not_equipped_low : ¬ Equipped ΓLow dry 1 := by
  rintro ⟨x, ⟨⟨-, hr⟩, hq⟩, hC, x', ⟨⟨hc', -⟩, hq'⟩, hOnly, hn⟩
  have h2 : x' 2 = x 2 := (hOnly 2 (by decide)).symm
  have hC' : demand x ≤ pumped x := hC
  have hn' : ¬ demand x' ≤ pumped x' := hn
  simp only [demand, pumped, hq, hq', h2] at hC' hn'
  rcases hr with h | h <;> rcases hc' with h' | h' <;> simp [h, h'] at hC' hn'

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
theorem not_pivotal_noDemand : ¬ Pivotal Γ dry 2 noDemand := by
  rintro ⟨-, -, x', -, hOnly, hn⟩
  have h0 : x' 0 = 0 := (hOnly 0 (by decide)).symm
  apply hn
  show demand x' ≤ pumped x'
  simp [demand, h0]

theorem noDemand_mem : noDemand ∈ Γ := by show (_ ∨ _) ∧ (_ ∨ _); decide
theorem noDemand_dry : noDemand ∈ dry := by show demand noDemand ≤ pumped noDemand; decide

theorem record_leaves_pivotal_open : Field.Underdetermined record (fun x => Pivotal Γ dry 2 x) :=
  ⟨actual, ⟨actual_mem, actual_dry, rfl, rfl⟩, noDemand,
    ⟨noDemand_mem, noDemand_dry, by decide, by decide⟩,
    fun h => not_pivotal_noDemand (cast h running_pivotal)⟩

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
/-- Readiness: the disposition delivers when called. -/
def ready (f : Disp) : Bool := f true

def Γ : Set Disp := Set.univ
/-- The actual night's evidence: never called, nothing delivered. -/
def record : Set Disp := restrict Γ (fun f => (run f false).delivered = false)
/-- Add a called drill with observed delivery `o`. -/
def drill (o : Bool) : Set Disp := restrict record (fun f => (run f true).delivered = o)

theorem ready_open : Field.Underdetermined record ready :=
  ⟨id, ⟨trivial, rfl⟩, fun _ => false, ⟨trivial, rfl⟩, by decide⟩

theorem deliver_disposition_iff_ready (f : Disp) :
    (∀ c, deliverWhenCalled (run f c) = true) ↔ ready f = «true» := by
  constructor
  · intro h; simpa [deliverWhenCalled, run, ready] using h true
  · intro h c; cases c
    · rfl
    · simpa [deliverWhenCalled, run, ready] using h

theorem drill_settles (o : Bool) : Field.Determined (drill o) ready o :=
  ⟨⟨fun c => c && o, ⟨trivial, rfl⟩, by cases o <;> rfl⟩, fun _ ⟨_, h⟩ => h⟩

end Standby

/-! ## 4. One history, several readings of one figure -/

namespace Readings

/-- A history: (installed capacity, measured capacity), in units.  The required figure `κ` is no part of it. -/
abbrev Hist := Fin 3 × Fin 3

/-- The required figure. -/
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

/-- `κ` as a requirement on the measured capacity: a verdict. -/
def asRequirement (h : Hist) : Option Readings.Verdict := some (if κ ≤ meas h then .met else .breached)
/-- `κ` as a claim about the installed capacity. -/
def asClaim (h : Hist) : Bool := decide (κ ≤ cap h)
def actual : Hist := (1, 1)

theorem actual_exact : actual ∈ evidence exactLaw := ⟨rfl, rfl⟩
theorem actual_tol : actual ∈ evidence tolLaw :=
  ⟨by show cap actual ≤ meas actual + 1 ∧ meas actual ≤ cap actual + 1; decide, rfl⟩

theorem requirement_field (Γ : Set Hist) (hne : (evidence Γ).Nonempty) :
    Field (evidence Γ) asRequirement = {some .breached} :=
  Field.determined_iff.1 ⟨hne, fun h ⟨_, hm⟩ => by simp [asRequirement, hm, κ]⟩

theorem claim_field_exact : Field (evidence exactLaw) asClaim = {false} :=
  Field.determined_iff.1 ⟨⟨actual, actual_exact⟩, fun h ⟨hl, hm⟩ => by
    have hl' : h.1 = h.2 := hl
    have hm' : h.2.val = 1 := hm
    simp [asClaim, cap, κ, hl', hm']⟩

theorem claim_open_tol : Field.Underdetermined (evidence tolLaw) asClaim :=
  ⟨actual, actual_tol, (2, 1),
    ⟨by show cap ((2, 1) : Hist) ≤ meas ((2, 1) : Hist) + 1 ∧ meas ((2, 1) : Hist) ≤ cap ((2, 1) : Hist) + 1
        decide, rfl⟩, by decide⟩

/-! ### Acceptance of a deviation -/

/-- Duty `D`: measured capacity at least `κ`. -/
def dutyMet (h : Hist) : Bool := decide (κ ≤ meas h)
/-- Accepted deviation `A`: measured capacity 1, which breaches `D`. -/
def acceptedDev (h : Hist) : Bool := decide (meas h = 1)
/-- The amended duty `D ∪ A`. -/
def amendedMet (h : Hist) : Bool := dutyMet h || acceptedDev h

theorem acceptance_records_miss :
    Field.Determined (evidence exactLaw) dutyMet false ∧
      Field.Determined (evidence exactLaw) amendedMet «true» :=
  ⟨⟨⟨actual, actual_exact⟩, fun h ⟨_, hm⟩ => by simp [dutyMet, hm, κ]⟩,
   ⟨⟨actual, actual_exact⟩, fun h ⟨_, hm⟩ => by simp [amendedMet, acceptedDev, hm]⟩⟩

theorem acceptance_as_admission :
    Field (evidence exactLaw) dutyMet = {false} ∧
      Field (restrict exactLaw fun h => dutyMet h = true) dutyMet ⊆ {true} ∧
      restrict (restrict exactLaw fun h => dutyMet h = true) (fun h => meas h = 1) = ∅ :=
  criterion_as_admission exactLaw dutyMet (fun h => meas h = 1)
    (fun h _ hm => by simp [dutyMet, hm, κ]) ⟨actual, actual_exact⟩

end Readings

end Cascade.DutyAssignment.Services.PumpDuties
