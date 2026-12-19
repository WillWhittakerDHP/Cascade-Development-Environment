import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# B3-A13 · Repaired or replaced: condition of the constituents versus organization of the bearer

Nothing here is adopted.  Provisional Phase A research; imports Mathlib only.

A12 fixed identified constituents.  The commission asks what belongs to the subject's condition and
what to its organization.  Constituent **replacement** is the smallest place where the two come
apart.

A bearer has **roles** `R` (the pump of this system, the left hinge) filled by identified
**constituents** `K`, which bear conditions in `V`.  A configuration is a pair: an **occupancy**
`o : R → K` (organization) and a **constituent condition** `c : K → V`.  The **role-level state** is
`c ∘ o` — what an observer of the bearer's roles sees.  Two operations act on different components:

* `repair k v` changes the condition of constituent `k` (the subject's parts change);
* `install r k` puts constituent `k` into role `r` (the organization changes).

## What is proved

* **The operations act on different components and commute** (`repair_install_comm`).
* **Whether repairing a constituent changes the bearer's role-level state depends on organization**
  (`repair_invisible_iff`): the role-level state is unchanged iff every role occupied by `k` already
  showed the new condition; a constituent occupying no role can change without the bearer changing.
* **Repaired and replaced have the same role-level history** (`Pump.same_role_history`): a failed
  pump either repaired or replaced by a working spare shows `false` then `true` in the role.
* **A later organizational operation separates them** (`Pump.reinstall_separates`): reinstalling
  the original pump gives a working role in one history and a failed one in the other.
* **The effect of a constituent change on the role-level state is not a function of the role-level
  state** (`Pump.role_state_insufficient`).

## What it means

The role-level state is a present summary adequate for questions about roles.  It loses the
occupancy, and the occupancy is exactly what later repairs and reinstallations consult.  A relational
attachment — occupancy together with constituent conditions — answers both kinds of question and
makes repair and replacement commuting operations on different components.  Whether a reading such as
"the pump works" is state of the bearer, of an organization, or of a constituent is therefore not a
matter of labels: it is fixed by which operations the attribution must survive.

Relation to Book II.  N-r2's `Cascade.Reorganization` already separates places, the placement of
bearers at places (μ) and values belonging to bearers, and proves that place descriptions follow a
replacement while anchored descriptions stay (`location_report_follows_place`, `anchored_report_stays`).
This module is an operational extension of that split, not a new one.  `roleState` is an
*observation* of the roles, not by itself the bearer's state; whether shelf spares belong to the
bearer is supplied.  `occ` is total and `install` does not evict, so one constituent can fill two
roles; Book II's μ is the more faithful occupancy.  Commutation of repair and install depends on
repair being addressed to a constituent: role-addressed repair does not commute
(critique `repairRole_install_not_comm`).

Scope.  Fixed sets of roles and constituents (installation moves constituents between roles but
creates none); a single condition type; no law constraining repairs; no time beyond operation
sequences.
-/

set_option autoImplicit false

namespace B3A13.Replacement

variable {R K V : Type}

/-- Occupancy (organization) and constituent conditions. -/
structure Config (R K V : Type) where
  occ : R → K
  cond : K → V

/-- Role-level state. -/
def roleState (σ : Config R K V) : R → V := σ.cond ∘ σ.occ

/-- Change the condition of constituent `k`. -/
def repair [DecidableEq K] (k : K) (v : V) (σ : Config R K V) : Config R K V :=
  ⟨σ.occ, Function.update σ.cond k v⟩

/-- Repair addressed to a role: repair whatever constituent fills `r`. -/
def repairRole [DecidableEq K] (r : R) (v : V) (σ : Config R K V) : Config R K V :=
  repair (σ.occ r) v σ

/-- Put constituent `k` into role `r`. -/
def install [DecidableEq R] (r : R) (k : K) (σ : Config R K V) : Config R K V :=
  ⟨Function.update σ.occ r k, σ.cond⟩

theorem repair_install_comm [DecidableEq R] [DecidableEq K] (k : K) (v : V) (r : R) (k' : K)
    (σ : Config R K V) : repair k v (install r k' σ) = install r k' (repair k v σ) := rfl

/-- **Repair is visible at role level exactly where `k` is installed with another condition.** -/
theorem repair_invisible_iff [DecidableEq K] (k : K) (v : V) (σ : Config R K V) :
    roleState (repair k v σ) = roleState σ ↔ ∀ r, σ.occ r = k → σ.cond k = v := by
  constructor
  · intro h r hr
    have := congrFun h r
    simp only [roleState, repair, Function.comp, hr, Function.update_self] at this
    exact this.symm
  · intro h
    funext r
    simp only [roleState, repair, Function.comp]
    by_cases hr : σ.occ r = k
    · rw [hr, Function.update_self]; exact (h r hr).symm
    · rw [Function.update_of_ne hr]

/-! ## The pump -/

namespace Pump

/-- One role, two pumps (`0` original, `1` spare), working or not. -/
abbrev Cfg := Config Unit (Fin 2) Bool

/-- The original pump is installed and failed; the spare works. -/
def start : Cfg := ⟨fun _ => 0, ![false, true]⟩

def repaired : Cfg := repair 0 true start
def replaced : Cfg := install () 1 start

theorem same_role_history :
    roleState start = (fun _ => false) ∧ roleState repaired = (fun _ => true) ∧
      roleState replaced = (fun _ => true) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext u <;> rfl

/-- **Reinstalling the original pump separates the two histories.** -/
theorem reinstall_separates :
    roleState (install () 0 repaired) = (fun _ => true) ∧
      roleState (install () 0 replaced) = (fun _ => false) := by
  refine ⟨?_, ?_⟩ <;> funext u <;> rfl

/-- **The effect of a constituent change on the bearer is not a function of role-level state.**
Repaired and replaced agree at role level; breaking the original pump afterwards fails the role in one
and leaves it working in the other. -/
theorem role_state_insufficient :
    roleState repaired = roleState replaced ∧
      roleState (repair 0 false repaired) = (fun _ => false) ∧
      roleState (repair 0 false replaced) = (fun _ => true) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext u <;> rfl

end Pump

/-! ## Two roles

The configurations of the two-role examples (`Openings.lean`, and the target-trace witnesses of
`Research/ReplacementTargetTrace.lean`). -/

namespace TwoRoles

/-- Two roles `false`, `true`; two constituents `0`, `1`; Boolean conditions. -/
abbrev Cfg := Config Bool (Fin 2) Bool

/-- One constituent, `0`, fills both roles; all conditions `false`. -/
def shared : Cfg := ⟨fun _ => 0, fun _ => false⟩

/-- Each role has its own constituent (`0` for `false`, `1` for `true`); all conditions `false`. -/
def separate : Cfg := ⟨fun r => if r then 1 else 0, fun _ => false⟩

end TwoRoles

end B3A13.Replacement
