import CascadeMemory.Withdrawal.Windows.JointField
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Certificates for affine windows

When each window is a linear equation over a field, finitely many equations exclude a reading iff a linear combination
of them with the equations that fix the reading says `0 = c` for some `c ≠ 0` (`excludes_affine_iff`).  Equations around
a cycle can be jointly unsatisfiable while every proper subfamily is satisfiable
(`Form.Glue.Windows.CyclicConsistency.cycle_realized_on_proper_only`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows

open Module

theorem excludes_affine_iff {F M N ι : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (a : ι → Dual F M) (b : ι → F) (ρ : M →ₗ[F] N) (r : N) (C : Finset ι) :
    Cascade.Support.Excludes Set.univ (fun i x => a i x = b i) ρ {r} (C : Set ι) ↔
      ∃ (y : ι → F) (g : Dual F N), (∀ x, ∑ i ∈ C, y i * a i x + g (ρ x) = 0) ∧ ∑ i ∈ C, y i * b i + g r ≠ 0 := by
  classical
  constructor
  · intro h
    let A : M →ₗ[F] (C → F) × N := (LinearMap.pi fun i : C => a i).prod ρ
    have hn : ((fun i : C => b i), r) ∉ LinearMap.range A := by
      rintro ⟨x, hx⟩
      obtain ⟨hb, hr⟩ := Prod.ext_iff.1 hx
      exact h x ⟨trivial, fun i hi => congrFun hb ⟨i, hi⟩⟩ hr
    obtain ⟨f, hf, h0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let y (i : ι) : F := if hi : i ∈ C then f (Pi.single ⟨i, hi⟩ 1, 0) else 0
    have key (u : ι → F) (n : N) : ∑ i ∈ C, y i * u i + f (0, n) = f ((fun i : C => u i), n) := by
      have e : ((fun i : C => u i), n) = ∑ i : C, u i • ((Pi.single i 1, 0) : (C → F) × N) + (0, n) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      simp_rw [e, map_add, map_sum, map_smul, ← Finset.sum_coe_sort C]
      simp [y, mul_comm]
    refine ⟨y, f ∘ₗ LinearMap.inr F _ N, fun x => ?_, by simpa using (key b r).trans_ne hf⟩
    have : f (A x) ∈ (LinearMap.range A).map f := ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact (key (fun i => a i x) (ρ x)).trans this
  · rintro ⟨y, g, h0, hne⟩ x ⟨-, hx⟩ rfl
    exact hne (h0 x ▸ by rw [Finset.sum_congr rfl fun i hi => by rw [← show a i x = b i from hx i hi]])

end Cascade.Withdrawal.Windows
