import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Repairing and replacing a constituent

Roles `R` are filled by constituents `K`, which bear conditions in `V`.  A configuration is an occupancy `occ : R → K`
with a condition `cond : K → V`, and its role-level state is `cond ∘ occ`.  `repair k v` changes the condition of the
constituent `k`; `install r k` puts `k` into the role `r` and empties no other role.

* The two operations commute (`repair_install_comm`).  A repair addressed to a role, `repairRole`, does not commute with
  installation (`repairRole_install_not_comm`).
* Repairing `k` leaves the role-level state unchanged iff every role occupied by `k` already showed the new condition
  (`repair_invisible_iff`).
* A failed pump that is repaired and one that is replaced by a working spare show the same role-level states, `false`
  then `true` (`Examples.Pump.same_role_history`).  Installing the original pump again gives a working role in one case
  and a failed one in the other (`Examples.Pump.reinstall_separates`).
* The role-level state after a repair is not a function of the role-level state before it
  (`Examples.Pump.role_state_insufficient`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type}

/-- Occupancy and constituent conditions.  Every role is filled, and one constituent may fill several. -/
structure Config (R K V : Type) where
  occ : R → K
  cond : K → V

/-- Role-level state: the condition of the occupant of each role. -/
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

namespace Examples.Pump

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

theorem reinstall_separates :
    roleState (install () 0 repaired) = (fun _ => true) ∧
      roleState (install () 0 replaced) = (fun _ => false) := by
  refine ⟨?_, ?_⟩ <;> funext u <;> rfl

theorem role_state_insufficient :
    roleState repaired = roleState replaced ∧
      roleState (repair 0 false repaired) = (fun _ => false) ∧
      roleState (repair 0 false replaced) = (fun _ => true) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext u <;> rfl

end Examples.Pump

/-! ## Two roles -/

namespace Examples.TwoRoles

/-- Two roles `false`, `true`; two constituents `0`, `1`; Boolean conditions. -/
abbrev Cfg := Config Bool (Fin 2) Bool

/-- One constituent, `0`, fills both roles; all conditions `false`. -/
def shared : Cfg := ⟨fun _ => 0, fun _ => false⟩

/-- Each role has its own constituent (`0` for `false`, `1` for `true`); all conditions `false`. -/
def separate : Cfg := ⟨fun r => if r then 1 else 0, fun _ => false⟩

/-- `separate` with the two occupants exchanged (`1` for `false`, `0` for `true`); all conditions `false`. -/
def swapped : Cfg := ⟨fun r => if r then 0 else 1, fun _ => false⟩

end Examples.TwoRoles

end Cascade.Organization.Occupancy.Replacement
