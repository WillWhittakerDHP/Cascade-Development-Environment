import CascadeMemory.Dynamics.Breaking.Damage
import Mathlib.Analysis.PSeries

/-!
# A demand shared equally by the parts that remain

A demand `W` is divided equally among the surviving parts, and a part `p` gives way when its share exceeds `c p`
(`pool`).

* Something survives iff some nonempty set of parts, each at least as strong as the share it would then have, can carry
  the demand (`pool_survives_iff`).
* Equal parts are all or nothing (`pool_uniform_damage`): what is already lost stays the only loss as long as the
  remaining strength suffices, and beyond that everything goes.
* Equal sharing can waste any factor of the total strength (`pool_waste`): with strengths `1, 1/2, …, 1/n` the parts
  could together carry their whole sum, which is unbounded in `n`, and shared equally every demand above `1` breaks all.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Breaking

variable {P : Type*} [Finite P]

/-- A demand `W` shared equally among the surviving parts, part `p` having strength `c p`. -/
noncomputable def pool (c : P → ℚ) : Breaking ℚ≥0 P :=
  Breaking.ofLoad (fun W F _ => (W : ℚ) / (Fᶜ.ncard : ℚ)) c
    (fun _ _ h _ _ => div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))
    (fun W F G h p hp => by
      have h0 : 0 < Gᶜ.ncard := (Set.ncard_pos).2 ⟨p, hp⟩
      have h1 : Gᶜ.ncard ≤ Fᶜ.ncard := Set.ncard_le_ncard (Set.compl_subset_compl.2 h)
      exact div_le_div_of_nonneg_left W.coe_nonneg (by exact_mod_cast h0) (by exact_mod_cast h1))

theorem pool_stable_iff (c : P → ℚ) (W : ℚ≥0) (F : Set P) :
    (pool c).Stable W F ↔ ∀ p ∉ F, (W : ℚ) ≤ Fᶜ.ncard * c p := by
  refine forall_congr' fun p => ?_
  show (c p < (W : ℚ) / Fᶜ.ncard → p ∈ F) ↔ (p ∉ F → (W : ℚ) ≤ Fᶜ.ncard * c p)
  by_cases hp : p ∈ F
  · simp [hp]
  have h0 : (0 : ℚ) < Fᶜ.ncard := by exact_mod_cast (Set.ncard_pos).2 ⟨p, hp⟩
  simp [hp, div_le_iff₀' h0]

theorem pool_survives_iff (c : P → ℚ) (W : ℚ≥0) :
    (pool c).damage W ∅ ≠ Set.univ ↔ ∃ S : Set P, S.Nonempty ∧ ∀ p ∈ S, (W : ℚ) ≤ S.ncard * c p := by
  constructor
  · intro h
    refine ⟨((pool c).damage W ∅)ᶜ, Set.nonempty_compl.2 h, ?_⟩
    exact (pool_stable_iff c W _).1 ((pool c).stable_damage W ∅)
  · rintro ⟨S, ⟨p, hp⟩, hS⟩ h
    have : (pool c).Stable W Sᶜ := (pool_stable_iff c W _).2 fun q hq => by
      rw [compl_compl]; exact hS q (not_not.1 hq)
    have := (pool c).damage_subset (Set.empty_subset _) this
    rw [h] at this
    exact this (Set.mem_univ p) hp

theorem pool_uniform_damage (κ : ℚ) (W : ℚ≥0) (F : Set P) :
    (pool fun _ : P => κ).damage W F = if (W : ℚ) ≤ Fᶜ.ncard * κ then F else Set.univ := by
  split_ifs with h
  · exact damage_eq_self _ ((pool_stable_iff _ _ _).2 fun _ _ => h)
  · by_contra hu
    obtain ⟨p, hp⟩ := Set.nonempty_compl.2 hu
    have hs := (pool_stable_iff _ _ _).1 ((pool fun _ : P => κ).stable_damage W F) p hp
    have h0 : (0 : ℚ) < (((pool fun _ : P => κ).damage W F)ᶜ).ncard := by
      exact_mod_cast (Set.ncard_pos).2 ⟨p, hp⟩
    have h1 : ((((pool fun _ : P => κ).damage W F)ᶜ).ncard : ℚ) ≤ Fᶜ.ncard := by
      exact_mod_cast Set.ncard_le_ncard (Set.compl_subset_compl.2 ((pool fun _ : P => κ).subset_damage W F))
    have hκ : 0 ≤ κ := by
      by_contra hk
      exact absurd (hs.trans_lt (mul_neg_of_pos_of_neg h0 (not_le.1 hk))) (not_lt.2 W.coe_nonneg)
    exact h (hs.trans (mul_le_mul_of_nonneg_right h1 hκ))

theorem pool_waste (K : ℚ) : ∃ n : ℕ,
    K ≤ ∑ k : Fin n, 1 / ((k : ℚ) + 1) ∧
    (∀ W : ℚ, 0 ≤ W → W ≤ ∑ k : Fin n, 1 / ((k : ℚ) + 1) →
      ∃ x : Fin n → ℚ, (∀ k, 0 ≤ x k ∧ x k ≤ 1 / ((k : ℚ) + 1)) ∧ ∑ k, x k = W) ∧
    ∀ W : ℚ≥0, 1 < W → (pool fun k : Fin n => 1 / ((k : ℚ) + 1)).damage W ∅ = Set.univ := by
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (K : ℝ)).exists
  refine ⟨n, ?_, fun W h0 hW => ?_, fun W hW => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range fun k => 1 / ((k : ℚ) + 1)]
    have : (K : ℝ) ≤ ((∑ k ∈ Finset.range n, 1 / ((k : ℚ) + 1) : ℚ) : ℝ) := by
      push_cast; exact hn
    exact_mod_cast this
  · set H := ∑ k : Fin n, 1 / ((k : ℚ) + 1) with hH
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun k _ => by positivity
    refine ⟨fun k => 1 / ((k : ℚ) + 1) * (W / H), fun k => ⟨by positivity, ?_⟩, ?_⟩
    · exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hW hH0)
    · rw [← Finset.sum_mul, ← hH]
      rcases eq_or_ne H 0 with h | h
      · have : W = 0 := le_antisymm (h ▸ hW) h0
        simp [this]
      · field_simp
  · by_contra h
    obtain ⟨S, hS, hc⟩ := (pool_survives_iff _ W).1 h
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image S (fun k : Fin n => (k : ℕ)) S.toFinite hS
    have hcard : S.ncard ≤ (m : ℕ) + 1 := by
      have := Set.ncard_le_ncard_of_injOn (t := Set.Iio ((m : ℕ) + 1)) (fun k : Fin n => (k : ℕ))
        (fun k hk => Nat.lt_succ_of_le (hmax k hk)) Fin.val_injective.injOn (Set.finite_Iio _)
      simpa [Set.ncard_eq_toFinset_card'] using this
    have h1 : (S.ncard : ℚ) * (1 / ((m : ℚ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hcard
    have h2 : (1 : ℚ) < W := by exact_mod_cast hW
    exact absurd ((hc m hm).trans h1) (not_le.2 h2)

end Cascade.Dynamics.Breaking
