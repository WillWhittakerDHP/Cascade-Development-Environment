import Mathlib
import CascadeMemory.Observation.Plateau.ShiftPlateau
import CascadeMemory.Observation.Recovery.LinearRecovery

open Cascade.Observation.Recovery (unobSub histMap)


/-!
# The shift with zero fill as a linear system

* `shiftEnd k`: the left shift with zero fill as a `Module.End ℚ (State k)`, with `pow_apply`:
  `(shiftEnd k ^ n) x = (shift k)^[n] x`; `obsMap k`: the first coordinate as a linear map.
* `hist_eq_reading`: the `t`-th entry of the history of `x` is `reading k t x`.
* `obs_pow_lastBasis_ne`: `C ((A ^ k) e_k) ≠ 0`.
* `lastBasis_unob`: `e_k` lies in `unobSub A C k` and not in `unobSub A C (k+1)`, for every `k`; at `k = 0` the
  first is the whole space.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Observation.Plateau.LinearBridge

open Plateau

/-- The left shift with zero fill, as a linear endomorphism. -/
def shiftEnd (k : ℕ) : Module.End ℚ (State k) where
  toFun := shift k
  map_add' x y := by
    funext i; simp only [shift, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    funext i; simp only [shift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- The first-coordinate reading, as a linear map. -/
def obsMap (k : ℕ) : State k →ₗ[ℚ] ℚ := LinearMap.proj 0

theorem pow_apply (k n : ℕ) (x : State k) : (shiftEnd k ^ n) x = (shift k)^[n] x := by
  rw [Module.End.coe_pow]
  rfl

theorem hist_eq_reading (k N : ℕ) (x : State k) (t : Fin N) :
    histMap (shiftEnd k) (obsMap k) N x t = reading k t x := by
  simp [histMap, pow_apply, obsMap, obs, reading]

theorem obs_pow_eq_reading (k n : ℕ) (x : State k) :
    obsMap k ((shiftEnd k ^ n) x) = reading k n x := by
  rw [pow_apply]; rfl

theorem obs_pow_lastBasis_ne (k : ℕ) : obsMap k ((shiftEnd k ^ k) (lastBasis k)) ≠ 0 := by
  rw [obs_pow_eq_reading]
  have h := (plateau_then_split k).2
  have hz : reading k k (0 : State k) = 0 := by rw [reading_eq]; split_ifs <;> rfl
  rw [hz] at h
  exact fun h' => h h'.symm

theorem lastBasis_unob (k : ℕ) :
    lastBasis k ∈ unobSub (shiftEnd k) (obsMap k) k ∧
      lastBasis k ∉ unobSub (shiftEnd k) (obsMap k) (k + 1) := by
  refine ⟨fun n hn => ?_, fun h => obs_pow_lastBasis_ne k (h k (Nat.lt_succ_self k))⟩
  have h1 := (plateau_then_split k).1 n hn
  have hz : reading k n (0 : State k) = 0 := by rw [reading_eq]; split_ifs <;> rfl
  rw [obs_pow_eq_reading, ← h1, hz]

end Cascade.Observation.Plateau.LinearBridge
