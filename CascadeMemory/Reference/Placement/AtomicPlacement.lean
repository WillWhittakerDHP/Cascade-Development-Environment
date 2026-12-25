import Cascade.Correspondence.Harel
import Cascade.Org
import CascadeMemory.Correspondence.Harel.Configurations
import CascadeMemory.Correspondence.Harel.Configurations.Counterexamples

open Cascade.Correspondence.Harel.Configurations (Cfg Y19)
open Cascade.Correspondence.Harel.Configurations.Counterexamples (cond0 occ)

/-!
# Uniqueness of atomic placement, for a bearer and for its occurrences

`Y19` is a higraph with two orthogonal components, in which one situation of a bearer occupies two atomic blobs at once,
`B` = 3 and `E` = 5.  Two organizations over it place different things: `OrgOcc` places the occurrences of the bearer,
and `OrgBearer` the bearer itself.  Uniqueness of atomic placement (`Org.atomic_disjoint`) concerns what `μ` places.  It
holds of the occurrences (`occ_wellFormed`), though one situation of the bearer has occurrences at two atomic blobs
(`one_situation_two_atoms`), and fails for the bearer (`bearer_not_wellFormed`).
-/

namespace Cascade.Reference.Placement.AtomicPlacement
open Cascade

/-- The occurrence `(w, aspect)`, coded as a number so that `μ` can place it. -/
def code (p : Fin 2 × Bool) : Nat := 2 * p.1.val + (if p.2 then 1 else 0)

/-- The occurrences are the elements of `μ`. -/
def OrgOcc : Org := ⟨8, Y19, fun x => (occ x).map code⟩

/-- The one bearer, coded 0, is put in `μ` of every atomic blob that its situation-0 condition `(B, E)` is in. -/
def OrgBearer : Org := ⟨8, Y19, fun x => if x = 3 ∨ x = 5 then [0] else []⟩

theorem occ_wellFormed : OrgOcc.wellFormed = «true» := by decide

theorem bearer_not_wellFormed : OrgBearer.wellFormed = «false» := by decide

theorem one_situation_two_atoms :
    code (0, false) ∈ OrgOcc.μ (3 : Fin 8) ∧ code (0, true) ∈ OrgOcc.μ (5 : Fin 8) ∧ (3 : Fin 8) ≠ 5 := by decide

end Cascade.Reference.Placement.AtomicPlacement
