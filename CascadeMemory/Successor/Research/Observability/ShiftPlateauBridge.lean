import Mathlib
import Research.Observability.ShiftPlateau

/-!
# Bridge from `RR18.ShiftPlateau` to the B3-A06 linear observability vocabulary

Card dfq72kq3.  `hist` and `Unob` are copied verbatim (statements only) from `B3A06.Linear`
(lab/rr15-a06-a09 669544bb, `COMMISSIONS/B3-A06/observability/Linear.lean`, sha256 a9de8f8f…).  That
file lives on a historical branch and is not part of the adopted release (Cascade 1.0.1), so it cannot
be imported here; the copies below are character-for-character the same definitions, under this
namespace.  Nothing else of the B3-A06 file is used.

* `shiftEnd k`: the left shift with zero fill as a `Module.End ℚ (State k)`, with `pow_apply`:
  `(shiftEnd k ^ n) x = (shift k)^[n] x`; `obsMap k`: the first coordinate as a linear map.
* `hist_eq_reading`: `hist (shiftEnd k) (obsMap k) N x t = reading k t x`.
* `hist_zero_eq_lastBasis`: `hist A C k 0 = hist A C k e_k`.
* `obs_pow_lastBasis_ne`: `C ((A ^ k) e_k) ≠ 0`.
* `lastBasis_unob`: `e_k ∈ Unob A C k ∧ e_k ∉ Unob A C (k+1)`, for every `k` (the card states `k ≥ 1`;
  the statement also holds at `k = 0`, where `Unob A C 0` is vacuous).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.ShiftPlateauBridge

open RR18.ShiftPlateau

section Copied

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Verbatim copy of `B3A06.Linear.hist`. -/
def hist (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x : V) : Fin N → W :=
  fun k => C ((A ^ (k : ℕ)) x)

/-- Verbatim copy of `B3A06.Linear.Unob`. -/
def Unob (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x : V) : Prop :=
  ∀ k < N, C ((A ^ k) x) = 0

end Copied

/-- The left shift with zero fill, as a linear endomorphism. -/
def shiftEnd (k : ℕ) : Module.End ℚ (State k) where
  toFun := shift k
  map_add' x y := by
    funext i; simp only [shift, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    funext i; simp only [shift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- The first-coordinate reading, as a linear map. -/
def obsMap (k : ℕ) : State k →ₗ[ℚ] ℚ := LinearMap.proj 0

theorem shiftEnd_apply (k : ℕ) (x : State k) : shiftEnd k x = shift k x := rfl

theorem obsMap_apply (k : ℕ) (x : State k) : obsMap k x = obs k x := rfl

theorem pow_apply (k n : ℕ) (x : State k) : (shiftEnd k ^ n) x = (shift k)^[n] x := by
  rw [Module.End.coe_pow]
  rfl

/-- The history of the linear system is the sequence of `ShiftPlateau` readings. -/
theorem hist_eq_reading (k N : ℕ) (x : State k) (t : Fin N) :
    hist (shiftEnd k) (obsMap k) N x t = reading k t x := by
  simp only [hist, pow_apply, obsMap_apply, reading]

theorem obs_pow_eq_reading (k n : ℕ) (x : State k) :
    obsMap k ((shiftEnd k ^ n) x) = reading k n x := by
  rw [pow_apply]; rfl

/-- **The first `k` outputs of `0` and `e_k` agree.** -/
theorem hist_zero_eq_lastBasis (k : ℕ) :
    hist (shiftEnd k) (obsMap k) k 0 = hist (shiftEnd k) (obsMap k) k (lastBasis k) := by
  funext t
  rw [hist_eq_reading, hist_eq_reading]
  exact (plateau_then_split k).1 t t.isLt

/-- **The `k`-th output of `e_k` is nonzero.** -/
theorem obs_pow_lastBasis_ne (k : ℕ) : obsMap k ((shiftEnd k ^ k) (lastBasis k)) ≠ 0 := by
  rw [obs_pow_eq_reading]
  have h := (plateau_then_split k).2
  have hz : reading k k (0 : State k) = 0 := by rw [reading_eq]; split_ifs <;> rfl
  rw [hz] at h
  exact fun h' => h h'.symm

/-- **dfq72kq3, Unob corollary.**  For every `k`, `e_k` is unobservable in `k` steps but not in
`k + 1` steps. -/
theorem lastBasis_unob (k : ℕ) :
    Unob (shiftEnd k) (obsMap k) k (lastBasis k) ∧
      ¬ Unob (shiftEnd k) (obsMap k) (k + 1) (lastBasis k) := by
  refine ⟨fun n hn => ?_, fun h => obs_pow_lastBasis_ne k (h k (Nat.lt_succ_self k))⟩
  have h1 := (plateau_then_split k).1 n hn
  have hz : reading k n (0 : State k) = 0 := by rw [reading_eq]; split_ifs <;> rfl
  rw [obs_pow_eq_reading, ← h1, hz]

/-- The card's form, with its `k ≥ 1` hypothesis (a specialization of `lastBasis_unob`). -/
theorem card_target (k : ℕ) (_hk : 1 ≤ k) :
    hist (shiftEnd k) (obsMap k) k 0 = hist (shiftEnd k) (obsMap k) k (lastBasis k) ∧
      obsMap k ((shiftEnd k ^ k) (lastBasis k)) ≠ 0 ∧
      Unob (shiftEnd k) (obsMap k) k (lastBasis k) ∧
      ¬ Unob (shiftEnd k) (obsMap k) (k + 1) (lastBasis k) :=
  ⟨hist_zero_eq_lastBasis k, obs_pow_lastBasis_ne k, lastBasis_unob k⟩

end RR18.ShiftPlateauBridge
