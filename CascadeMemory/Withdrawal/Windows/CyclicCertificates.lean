import CascadeMemory.Withdrawal.Windows.AffineSupports
import Mathlib.Algebra.Field.ZMod

/-!
# An affine certificate that is not local

Around a cycle, equations `x i + x (i + 1) = b i` over two elements with an odd number of right sides `1` have no common
solution, but any proper subfamily has one (`cycle_excludes_iff`).  So every certificate of unsatisfiability uses every
equation.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows

open Module

theorem cycle_excludes_iff {n : ℕ} {b : Fin (n + 2) → ZMod 2} (hb : ∑ i, b i = 1) (C : Finset (Fin (n + 2))) :
    Cascade.Support.Excludes Set.univ (fun i (x : Fin (n + 2) → ZMod 2) => x i + x (i + 1) = b i) (fun _ => ()) {()} C ↔
      C = Finset.univ := by
  have shift (x : Fin (n + 2) → ZMod 2) : ∑ i, x (i + 1) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight 1) x
  constructor
  · intro h
    let a (i : Fin (n + 2)) : Dual (ZMod 2) (Fin (n + 2) → ZMod 2) :=
      (LinearMap.proj i : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (i + 1)
    obtain ⟨y, g, h0, h1⟩ := (excludes_affine_iff a b (0 : _ →ₗ[ZMod 2] PUnit) 0 C).1 h
    let z (i : Fin (n + 2)) : ZMod 2 := if i ∈ C then y i else 0
    have hz (u : Fin (n + 2) → ZMod 2) : ∑ i ∈ C, y i * u i = ∑ i, z i * u i := by simp [z, ite_mul]
    have hg : g PUnit.unit = 0 := map_zero g
    have step i : z (i + 1) = z i := by
      have := h0 (Pi.single (i + 1) 1)
      rw [hz] at this
      simpa [a, Pi.single_apply, mul_add, Finset.sum_add_distrib, CharTwo.add_eq_zero, hg] using this
    have const i : z i = z 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← Fin.coeSucc_eq_succ, step, ih]
    refine Finset.eq_univ_iff_forall.2 fun m => by_contra fun hm => h1 ?_
    have h i : z i = 0 := (const i).trans ((const m).symm.trans (if_neg hm))
    simp [hz, h, hg]
  · rintro rfl x ⟨-, hx⟩ -
    have : ∑ i, (x i + x (i + 1)) = 1 := hb ▸ Finset.sum_congr rfl fun i hi => hx i hi
    rw [Finset.sum_add_distrib, shift, CharTwo.add_self_eq_zero] at this
    exact zero_ne_one this

end Cascade.Withdrawal.Windows
