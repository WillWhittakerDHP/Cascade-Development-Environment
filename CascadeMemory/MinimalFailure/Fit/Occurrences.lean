import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# Several occurrences per round

(a) Exact values with at most `k` admissible values per round: witness size `k + 1` (`finC_helly`).

(b) Tolerance with two occurrences, `Icc (u i - 1) (u i + 1) ∪ Icc (v i - 1) (v i + 1)`:
no uniform bound, already for one hypothesis
(`twoC_minFail`; `twoC_unbounded_of_nonempty` in `SeparatedOccurrences.lean` for any nonempty type of
hypotheses). Round `j` excludes exactly the open hole
`(x_j - ε, x_j + ε)` inside its window `[x_j - ε - 2, x_j + ε + 2]`, with
`x_j = j ε`, `j = 0, …, n + 1`, `ε = 2 / n`. The spread of the hole centres is
`(n+1) ε = 2 + ε > 2`; that is needed: when the centres spread by at most `2`,
the whole record fits (`twoC_fits_of_spread_le_two`).
-/

namespace Cascade.MinimalFailure

open Finset

variable {ι P X : Type*}

/-! ## (a) finitely many exact values per round -/

/-- Exact constraints with a finite set of admissible values per round. -/
def finC (D : P → ι → Finset X) : P → ι → Set X := fun p i => (D p i : Set X)

variable [DecidableEq ι]

theorem finC_helly (D : P → ι → Finset X) (p : P) (k : ℕ)
    (hk : ∀ i, (D p i).card ≤ k) : HellyWitness (finC D) p (k + 1) := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · exact ⟨∅, subset_refl _, by simp, hS⟩
  have hw : ∀ x ∈ D p i0, ∃ i ∈ S, x ∉ D p i := by
    intro x _
    by_contra hcon
    push Not at hcon
    exact hS ⟨x, fun i hi => Finset.mem_coe.2 (hcon i hi)⟩
  choose f hfS hfx using hw
  refine ⟨insert i0 ((D p i0).attach.image fun x => f x.1 x.2), ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with rfl | ⟨⟨x, hx⟩, _, rfl⟩
    · exact hi0
    · exact hfS x hx
  · calc (insert i0 ((D p i0).attach.image fun x => f x.1 x.2)).card
        ≤ ((D p i0).attach.image fun x => f x.1 x.2).card + 1 := Finset.card_insert_le _ _
      _ ≤ (D p i0).attach.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ k + 1 := by rw [Finset.card_attach]; exact Nat.add_le_add_right (hk i0) 1
  · rintro ⟨x, hx⟩
    have hx0 : x ∈ D p i0 := Finset.mem_coe.1 (hx i0 (Finset.mem_insert_self _ _))
    have := hx (f x hx0) (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨⟨x, hx0⟩, Finset.mem_attach _ _, rfl⟩))
    exact hfx x hx0 (Finset.mem_coe.1 this)

/-! ## (b) tolerance with two occurrences -/

/-- Two tolerance occurrences per round, one hypothesis. -/
def twoC (u v : ι → ℝ) : Unit → ι → Set ℝ :=
  fun _ i => Set.Icc (u i - 1) (u i + 1) ∪ Set.Icc (v i - 1) (v i + 1)

/-- Hole centres `x_j = j ε` with `ε = 2 / n`. -/
noncomputable def holeX (n : ℕ) (j : Fin (n + 2)) : ℝ := (j : ℝ) * (2 / n)

/-- `u_j = x_j - ε - 1`. -/
noncomputable def holeU (n : ℕ) (j : Fin (n + 2)) : ℝ := holeX n j - 2 / n - 1

/-- `v_j = x_j + ε + 1`. -/
noncomputable def holeV (n : ℕ) (j : Fin (n + 2)) : ℝ := holeX n j + 2 / n + 1

theorem twoC_minFail (n : ℕ) (hn : 1 ≤ n) :
    MinFail (twoC (holeU n) (holeV n)) (Finset.univ : Finset (Fin (n + 2))) := by
  set ε : ℝ := 2 / n with hε_def
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : 0 < ε := by positivity
  have hnε : (n : ℝ) * ε = 2 := by rw [hε_def]; field_simp
  have mem_iff : ∀ (j : Fin (n + 2)) (y : ℝ),
      y ∈ twoC (holeU n) (holeV n) () j ↔
        ((j : ℝ) * ε - ε - 2 ≤ y ∧ y ≤ (j : ℝ) * ε - ε) ∨
        ((j : ℝ) * ε + ε ≤ y ∧ y ≤ (j : ℝ) * ε + ε + 2) := by
    intro j y
    simp only [twoC, holeU, holeV, holeX, Set.mem_union, Set.mem_Icc, ← hε_def]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨_, y, hy⟩
    by_cases hlo : y < 0
    · have := (mem_iff (Fin.last (n + 1)) y).1 (hy _ (Finset.mem_univ _))
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at this
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
    by_cases hhi : ((n : ℝ) + 1) * ε < y
    · have := (mem_iff 0 y).1 (hy _ (Finset.mem_univ _))
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul] at this
      rcases this with ⟨_, h2⟩ | ⟨_, h2⟩ <;> nlinarith
    push Not at hlo hhi
    set j := ⌊y / ε⌋₊ with hj
    have hjle : (j : ℝ) ≤ y / ε := Nat.floor_le (div_nonneg hlo hε.le)
    have hjlt : y / ε < j + 1 := Nat.lt_floor_add_one _
    have hyε : y / ε ≤ n + 1 := by rw [div_le_iff₀ hε]; linarith
    have hjn : j < n + 2 := by
      have : (j : ℝ) < n + 2 := by linarith
      exact_mod_cast this
    have h1 : (j : ℝ) * ε ≤ y := by rwa [le_div_iff₀ hε] at hjle
    have h2 : y < (j : ℝ) * ε + ε := by
      rw [div_lt_iff₀ hε] at hjlt; linarith
    have := (mem_iff ⟨j, hjn⟩ y).1 (hy _ (Finset.mem_univ _))
    simp only at this
    rcases this with ⟨_, h3⟩ | ⟨h3, _⟩ <;> linarith
  · intro r _
    refine ⟨(), (r : ℝ) * ε, fun k hk => ?_⟩
    have hne : k ≠ r := (Finset.mem_erase.1 hk).1
    rw [mem_iff]
    have hkn : (k : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hrn : (r : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 r.isLt
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · -- k < r : the point lies in the right interval of round k
      have hlt' : (k : ℝ) + 1 ≤ r := by exact_mod_cast hlt
      right
      constructor
      · nlinarith
      · have : ((r : ℝ) - k) * ε ≤ ((n : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hε.le
        nlinarith
    · have hlt' : (r : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      left
      constructor
      · have : ((k : ℝ) - r) * ε ≤ ((n : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hε.le
        nlinarith
      · nlinarith

omit [DecidableEq ι] in
theorem twoC_fits_of_spread_le_two (x : ι → ℝ) (ε : ℝ) (S : Finset ι)
    (hspread : ∀ i ∈ S, ∀ j ∈ S, x i - x j ≤ 2) :
    PFits (twoC (fun i => x i - ε - 1) (fun i => x i + ε + 1)) () S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha, hamax⟩ := S.exists_max_image x hne
  refine ⟨x a - ε - 2, fun i hi => Or.inl ⟨?_, ?_⟩⟩
  · linarith [hamax i hi]
  · linarith [hspread a ha i hi]

end Cascade.MinimalFailure
