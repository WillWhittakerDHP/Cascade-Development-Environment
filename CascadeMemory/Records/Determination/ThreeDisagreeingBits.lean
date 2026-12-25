import CascadeMemory.Records.Determination.AcyclicRecords

/-!
# Three pairwise consistent records without a common law

Of three bits each pair is recorded, and in each record the two values disagree, either way with probability `1 / 2`.
The records agree on every single bit, and no nonnegative law has all three (`compatible_no_law`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination.ThreeDisagreeingBits

/-- The pair of bits other than `j`. -/
def pair (j : Fin 3) : Finset (Fin 3) := {j}ᶜ

/-- The record of a pair: uniform on the two entries whose values disagree. -/
def table (j : Fin 3) (v : pair j → Bool) : ℚ := if ∃ a b, v a ≠ v b then 1 / 2 else 0

theorem compatible_no_law : CompatibleTables pair table ∧
    ¬ ∃ μ : (Fin 3 → Bool) → ℚ, (∀ ω, 0 ≤ μ ω) ∧ ∀ j, record μ (pair j) = table j := by
  refine ⟨⟨fun j v => by unfold table; split <;> norm_num, by decide +kernel⟩, ?_⟩
  rintro ⟨μ, h0, h⟩
  have key : ∀ ω, μ ω = 0 := fun ω => by
    obtain ⟨j, hj⟩ : ∃ j, ∀ a b : pair j, ω a = ω b := by revert ω; decide +kernel
    have ht : table j (res (pair j) ω) = 0 := if_neg fun ⟨a, b, hab⟩ => hab (hj a b)
    have := (record_apply _ _ _).symm.trans ((congrFun (h j) _).trans ht)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ => by split <;> simp [h0]).1 this ω (Finset.mem_univ _)
  have := congrFun (h 0) fun a => decide (a.1 = 1)
  rw [show table 0 (fun a => decide (a.1 = 1)) = 1 / 2 by decide +kernel] at this
  simp [record_apply, key] at this

end Cascade.Records.Determination.ThreeDisagreeingBits
