import CascadeMemory.Withdrawal.Cuts.Composition
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card

/-!
# How many minimal withdrawals one entry can have

Over `r` report names one entry of a side has at most `r.choose (r / 2)` minimal violation sets, by Sperner's theorem,
and some side attains this at its single entry (`isGreatest_label`).  The number is at least `2 ^ r / (r + 1)`
(`two_pow_le_label`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition

open Family.UpperSets.Boundary (minimals)
theorem isGreatest_label (r : ℕ) :
    IsGreatest {k | ∃ (X T U : Type) (σ : X → T) (q : X → U) (v : X → Set (Fin r)) (t : T) (u : U),
      (minimals (VS σ q v t u)).ncard = k} (r.choose (r / 2)) := by
  classical
  constructor
  · let F : Finset (Finset (Fin r)) := Finset.univ.powersetCard (r / 2)
    refine ⟨F, Unit, Unit, fun _ => (), fun _ => (), fun A => (A.1 : Set (Fin r)), (), (), ?_⟩
    have e : minimals (VS (fun _ : F => ()) (fun _ => ()) (fun A => (A.1 : Set (Fin r))) () ()) =
        (fun A : Finset (Fin r) => (A : Set (Fin r))) '' F := by
      ext S
      constructor
      · rintro ⟨⟨A, -, -, rfl⟩, -⟩
        exact ⟨A.1, A.2, rfl⟩
      · rintro ⟨A, hA, rfl⟩
        refine ⟨⟨⟨A, hA⟩, rfl, rfl, rfl⟩, ?_⟩
        rintro _ ⟨B, -, -, rfl⟩ h
        have hA' := (Finset.mem_powersetCard.1 hA).2
        have hB' := (Finset.mem_powersetCard.1 B.2).2
        exact (Finset.eq_of_subset_of_card_le (Finset.coe_subset.1 h) (by omega)).symm.subset
    rw [e, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    simp [F]
  · rintro _ ⟨X, T, U, σ, q, v, t, u, rfl⟩
    let G : Finset (Finset (Fin r)) := {A | (A : Set (Fin r)) ∈ minimals (VS σ q v t u)}
    have hG : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin r))) := by
      intro A hA B hB hne h
      simp only [G, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA hB
      exact hne (h.antisymm (Finset.coe_subset.1 (hB.2 hA.1 (Finset.coe_subset.2 h))))
    have e : minimals (VS σ q v t u) = (fun A : Finset (Fin r) => (A : Set (Fin r))) '' G := by
      ext S
      refine ⟨fun h => ⟨S.toFinite.toFinset, by simpa [G] using h, by simp⟩, ?_⟩
      rintro ⟨A, hA, rfl⟩
      simpa [G] using hA
    rw [e, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    simpa using hG.sperner

theorem two_pow_le_label (r : ℕ) : 2 ^ r ≤ (r + 1) * r.choose (r / 2) := by
  rw [← Nat.sum_range_choose]
  simpa using Finset.sum_le_card_nsmul (Finset.range (r + 1)) _ _ fun k _ => Nat.choose_le_middle k r

end Cascade.Withdrawal.Cuts.Composition
