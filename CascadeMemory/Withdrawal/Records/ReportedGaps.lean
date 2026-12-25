import CascadeMemory.Withdrawal.Records.Ties

/-!
# Gaps between two diagnoses after `t` reports

From gap 0 there are `t + 1` gaps after `t` reports (`ncard_totals`), all of one parity.  With at most `r` reports to
come they fall into `min (t + 1) (r + 2 + (t + r + 1) % 2)` classes (`ncard_clamp_totals`).  A report lowers the number
still to come by one and updates the class (`clamp_add_step`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ties

theorem totals_eq (t : ℕ) : total '' {h | h.length = t} = (fun j : ℕ => (t : ℤ) - 2 * j) '' Set.Iic t := by
  ext m
  constructor
  · rintro ⟨h, rfl, rfl⟩
    induction h with
    | nil => exact ⟨0, by simp, by simp [total]⟩
    | cons b h ih =>
      obtain ⟨j, hj, e⟩ := ih
      have e' : total (b :: h) = step b + total h := by simp [total]
      simp only [Set.mem_Iic, List.length_cons, Set.mem_image] at hj e ⊢
      cases b
      · exact ⟨j + 1, by omega, by simp [e', ← e, step]; ring⟩
      · exact ⟨j, by omega, by simp [e', ← e, step]; ring⟩
  · rintro ⟨j, hj, rfl⟩
    have hj : j ≤ t := hj
    refine ⟨List.replicate (t - j) true ++ List.replicate j false, by simp [hj], ?_⟩
    rw [total_append, total_replicate, total_replicate]
    simp [step]; omega

theorem ncard_totals (t : ℕ) : (total '' {h | h.length = t}).ncard = t + 1 := by
  rw [totals_eq, Set.ncard_image_of_injective _ fun i j h => by simpa using h]
  simp

theorem ncard_clamp_totals (r t : ℕ) :
    (clamp r '' (total '' {h | h.length = t})).ncard = min (t + 1) (r + 2 + (t + r + 1) % 2) := by
  obtain ⟨k, d, hk, rfl, h, hr⟩ : ∃ k d, min (t + 1) (r + 2 + (t + r + 1) % 2) = k + 1 ∧ t = k + 2 * d ∧
      (d = 0 ∨ r + 1 ≤ k) ∧ k ≤ r + 2 := by
    by_cases h : t ≤ r + 2
    · exact ⟨t, 0, by omega⟩
    · exact ⟨r + 1 + (t + r + 1) % 2, (t - (r + 1)) / 2, by omega⟩
  have e : clamp r '' (total '' {h | h.length = k + 2 * d}) = (fun j : ℕ => clamp r (k - 2 * j)) '' Set.Iic k := by
    rw [totals_eq, Set.image_image]
    ext m
    simp only [Set.mem_image, Set.mem_Iic, clamp]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases h₁ : j < d
      · exact ⟨0, by omega, by omega⟩
      by_cases h₂ : j ≤ d + k
      exacts [⟨j - d, by omega, by omega⟩, ⟨k, le_rfl, by omega⟩]
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j + d, by omega, by omega⟩
  rw [e, hk, Set.InjOn.ncard_image]
  · simp
  · intro i hi j hj h'
    simp only [Set.mem_Iic, clamp] at hi hj h'
    omega

theorem clamp_add_step (r : ℕ) (Δ : ℤ) (b : Bool) : clamp r (Δ + step b) = clamp r (clamp (r + 1) Δ + step b) := by
  cases b <;> simp only [clamp, step] <;> push_cast <;> simp <;> omega

end Cascade.Withdrawal.Ties
