import CascadeMemory.Organization.Occupancy.Attribution
import CascadeMemory.Organization.Occupancy.Replacement.RepairVersusReplacement
import CascadeMemory.Organization.Correspondence.Wholes

/-!
# Continuity of a role and continuity of its occupant

The condition of a role at every time tells a succession of `a` by `b` from the continuing `a` iff the two
conditions differ (`Attribution.roleState_repl_eq_iff`).  Conversely, a system with the same place before and after a
replacement can differ in contents and in answers (`Replacement.continuing_system_not_preserving`, where `Unit` is the
one place and `Eq` identifies it before and after).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy

theorem Attribution.roleState_repl_eq_iff {T K V : Type*} [LinearOrder T] (a b : K) (d : T) (c : K → V) :
    roleState (repl a b d) c = roleState (fun _ => a) c ↔ c a = c b := by
  refine ⟨fun h => by simpa [roleState, repl] using (congrFun h d).symm, fun h => funext fun t => ?_⟩
  by_cases ht : t < d <;> simp [roleState, repl, ht, h]

open Replacement Replacement.Examples.Pump in
theorem Replacement.continuing_system_not_preserving :
    start.occ ≠ replaced.occ ∧
      ¬ Correspondence.Wholes.Pres1 (Eq : Unit → Unit → Prop) (roleState start) (roleState replaced) :=
  ⟨fun h => absurd (congrFun h ()) (by decide), fun h => absurd (h () () rfl) (by decide)⟩

end Cascade.Organization.Occupancy
