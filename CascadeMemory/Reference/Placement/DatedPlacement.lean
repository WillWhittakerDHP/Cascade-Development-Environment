import Cascade.Reorganization
import Cascade.Org

/-!
# Placement that changes with time

An occupancy history says which bearer fills each role at each time.  With the blobs, their nesting and the roles of the
blobs fixed, it gives one organization for each time (`datedOrg`), and that organization is well formed exactly when the
fixed blob structure passes its own checks and different atomic blobs with roles have different occupants at that time.
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.FinHigraph

variable {n : ℕ} {T R : Type*}

/-- The organization at time `t` when the blob `x` carries the role `role x` and `occ t r` fills the role `r` at `t`.
Only the placement depends on `t`. -/
def datedOrg (H : FinHigraph n) (role : Fin n → Option R) (occ : T → R → Nat) (t : T) : Org :=
  ⟨n, H, fun x => ((role x).map (occ t)).toList⟩

theorem datedOrg_wellFormed_iff (H : FinHigraph n) (role : Fin n → Option R) (occ : T → R → Nat) (t : T) :
    (datedOrg H role occ t).wellFormed = true ↔
      (H.acyclicCheck = true ∧ H.disjointSource = true) ∧
        ∀ x y r s, x ≠ y → H.sub x = [] → H.sub y = [] → role x = some r → role y = some s → occ t r ≠ occ t s := by
  have key (O : Org) : O.wellFormed = true ↔ (O.H.acyclicCheck = true ∧ O.H.disjointSource = true) ∧
      ∀ x y, x ≠ y → O.H.sub x = [] → O.H.sub y = [] → ∀ b ∈ O.μ x, b ∉ O.μ y := by
    simp [Org.wellFormed, or_iff_not_imp_left]
  rw [key]
  refine and_congr_right fun _ => ⟨fun h x y r s hxy hx hy hr hs e => ?_, fun h x y hxy hx hy b hb hb' => ?_⟩
  · exact h x y hxy hx hy (occ t r) (by simp [datedOrg, hr]) (by simp [datedOrg, hs, e])
  · obtain ⟨r, hr, rfl⟩ : ∃ r, role x = some r ∧ occ t r = b := by simpa [datedOrg] using hb
    obtain ⟨s, hs, e⟩ : ∃ s, role y = some s ∧ occ t s = occ t r := by simpa [datedOrg] using hb'
    exact h x y r s hxy hx hy hr hs e.symm

end Cascade.Reference.Placement
