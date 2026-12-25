import CascadeMemory.Balance.RecordedDifferences.UncappedOmission

/-!
# Totals passed by branches that each pass more than a threshold

A positive number `n` of branches, each passing more than `θ`, can pass `H` together iff `n * θ < H`
(`exists_shares_above_iff`). For `0 ≤ θ` a total is passed by some number of such branches iff it is `0` or exceeds `θ`
(`exists_card_shares_above_iff`). Of the totals in `[μ, M]`, with `0 < μ ≤ M` and `0 ≤ θ < M`, those passed by such
branches have infimum `max μ θ`, which is one of them iff `θ < μ` (`isGLB_shares_above`).

Only branches that passed something are counted. In `Examples.FourIntervals.numbers_above_half` each branch counted
passes more than `1/2` over the four intervals.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {θ H : F}

theorem exists_shares_above_iff {n : ℕ} : (∃ x : Fin n → F, (∀ j, θ < x j) ∧ ∑ j, x j = H) ↔
    n = 0 ∧ H = 0 ∨ n ≠ 0 ∧ n * θ < H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eq_comm]
  have hn' : (0 : F) < n := by exact_mod_cast hn
  simp only [hn.ne', false_and, false_or, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa using sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun j _ => hx j
  · exact fun h => ⟨fun _ => H / n, fun _ => (lt_div_iff₀ hn').2 (by linarith), by
      simp [mul_div_cancel₀ _ hn'.ne']⟩

theorem exists_card_shares_above_iff (hθ : 0 ≤ θ) :
    (∃ (n : ℕ) (x : Fin n → F), (∀ j, θ < x j) ∧ ∑ j, x j = H) ↔ H = 0 ∨ θ < H := by
  simp only [exists_shares_above_iff]
  constructor
  · rintro ⟨n, ⟨-, h⟩ | ⟨hn, h⟩⟩
    · exact .inl h
    · have : (1 : F) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      exact .inr ((le_mul_of_one_le_left hθ this).trans_lt h)
  · rintro (h | h)
    · exact ⟨0, .inl ⟨rfl, h⟩⟩
    · exact ⟨1, .inr ⟨one_ne_zero, by simpa using h⟩⟩

theorem isGLB_shares_above {μ M : F} (hθ : 0 ≤ θ) (hμ : 0 < μ) (hμM : μ ≤ M) (hθM : θ < M) :
    let S := {H | H ∈ Set.Icc μ M ∧ ∃ (n : ℕ) (x : Fin n → F), (∀ j, θ < x j) ∧ ∑ j, x j = H}
    IsGLB S (max μ θ) ∧ (max μ θ ∈ S ↔ θ < μ) := by
  intro S
  have mem : ∀ H, H ∈ S ↔ H ∈ Set.Icc μ M ∧ θ < H := fun H => by
    refine and_congr_right fun h => (exists_card_shares_above_iff hθ).trans (or_iff_right ?_)
    exact (hμ.trans_le h.1).ne'
  rcases lt_or_ge θ μ with h | h
  · have hm : μ ∈ S := (mem μ).2 ⟨⟨le_rfl, hμM⟩, h⟩
    rw [max_eq_left h.le]
    exact ⟨IsLeast.isGLB ⟨hm, fun H hH => hH.1.1⟩, iff_of_true hm h⟩
  · have e : S = Set.Ioc θ M := Set.ext fun H => (mem H).trans
      ⟨fun hH => ⟨hH.2, hH.1.2⟩, fun hH => ⟨⟨h.trans hH.1.le, hH.2⟩, hH.1⟩⟩
    rw [max_eq_right h, e]
    exact ⟨isGLB_Ioc hθM, iff_of_false (fun h' => lt_irrefl _ h'.1) h.not_gt⟩

namespace Examples.FourIntervals

theorem numbers_above_half :
    {n : ℕ | ∃ s h : ℕ → ℚ, IsHistory 4 La Ua r h s h ∧ ∃ x : Fin n → ℚ, (∀ j, 1 / 2 < x j) ∧ ∑ j, x j = R h 0 4} =
        {1} ∧
      {n : ℕ | ∃ s h : ℕ → ℚ, IsHistory 4 Lb Ub r h s h ∧ ∃ x : Fin n → ℚ, (∀ j, 1 / 2 < x j) ∧ ∑ j, x j = R h 0 4} =
        Set.Icc 1 5 := by
  simp only [exists_shares_above_iff]
  constructor <;> ext n <;> constructor
  · rintro ⟨s, h, H, hn⟩
    obtain ⟨h1, h23, h4, -⟩ := fixed_start_located H
    rw [R_h_04, show h 1 + h 2 + h 3 + h 4 = 1 by linarith] at hn
    obtain ⟨-, h⟩ | ⟨h0, h⟩ := hn
    · norm_num at h
    · have : n < 2 := by exact_mod_cast (by linarith : (n : ℚ) < 2)
      exact Set.mem_singleton_iff.2 (by omega)
  · rintro rfl
    refine ⟨sw, hw, ⟨witness_a.band, fun i h1 h2 => ?_⟩, .inr ⟨one_ne_zero, ?_⟩⟩
    · exact ⟨(witness_a.step i h1 h2).1, le_rfl, (witness_a.step i h1 h2).2.2⟩
    · norm_num [R_h_04, hw]
  · rintro ⟨s, h, H, hn⟩
    have b : R h 0 4 ∈ Set.Icc (1 : ℚ) 3 := omitted_free_start.2.2 ▸ ⟨s, h, H, rfl⟩
    obtain ⟨-, h⟩ | ⟨h0, h⟩ := hn
    · linarith [b.1]
    · have : n < 6 := by exact_mod_cast (by linarith [b.2] : (n : ℚ) < 6)
      exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h5⟩
    obtain ⟨s, h, H, e⟩ : (3 : ℚ) ∈ {x | ∃ s h : ℕ → ℚ, IsHistory 4 Lb Ub r h s h ∧ x = R h 0 4} :=
      omitted_free_start.2.2 ▸ ⟨by norm_num, le_rfl⟩
    have : (n : ℚ) ≤ 5 := by exact_mod_cast h5
    exact ⟨s, h, H, .inr ⟨by omega, by linarith⟩⟩

end Examples.FourIntervals

end Cascade.Balance.RecordedDifferences
