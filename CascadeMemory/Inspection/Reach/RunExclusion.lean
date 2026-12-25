import CascadeMemory.Inspection.Reach.Basic

/-!
# When clear readings exclude a run of `k` affected positions

Positions `1, …, n`, every pattern admitted, any set of possible examined sets, `1 ≤ k`.  A run of `k` is excluded
exactly when no possible examined set leaves `k` unexamined positions in a row, before its first member, between two, or
after its last.  For passes that together examine every `p`-th position, with `p ≤ k`, only the two ends can fail.
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach

/-- Some `k` consecutive positions are affected. -/
def HasRun (k : ℕ) (P : Set ℕ) : Prop := ∃ j, Set.Ico j (j + k) ⊆ P

theorem run_excluded_iff {n k : ℕ} (hk : 1 ≤ k) (L : Set (Set ℕ)) :
    Excluded L {P | P ⊆ Set.Icc 1 n} (HasRun k) ↔
      ∀ S ∈ L, ∀ x ∈ insert 0 S, x + k ≤ n → ∃ y ∈ S, x < y ∧ y ≤ x + k := by
  classical
  rw [excluded_iff_hits]
  refine forall₂_congr fun S _ => ⟨fun h x _ hxn => ?_, ?_⟩
  · obtain ⟨y, hy, hyS⟩ := h (Set.Ico (x + 1) (x + 1 + k)) (fun y hy => ⟨by grind, by grind⟩) ⟨_, subset_rfl⟩
    exact ⟨y, hyS, by grind, by grind⟩
  · rintro h P hP ⟨j, hj⟩
    have h1 := hP (hj ⟨le_rfl, by omega⟩)
    have h2 := hP (hj (show j + k - 1 ∈ _ from ⟨by omega, by omega⟩))
    simp only [Set.mem_Icc] at h1 h2
    let x := Nat.findGreatest (· ∈ insert 0 S) (j - 1)
    have hx : x ∈ insert 0 S := Nat.findGreatest_spec (P := (· ∈ insert 0 S)) (Nat.zero_le _) (.inl rfl)
    have hxj : x ≤ j - 1 := Nat.findGreatest_le _
    obtain ⟨y, hyS, hxy, hyk⟩ := h x hx (by omega)
    refine ⟨y, hj ⟨?_, by omega⟩, hyS⟩
    by_contra hy
    exact absurd (Nat.le_findGreatest (P := (· ∈ insert 0 S)) (by omega : y ≤ j - 1) (.inr hyS)) (by omega)

theorem pitch_run_excluded_iff {n k p r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r) {D : Set ℕ}
    (hD : ∀ a ∈ D, 1 ≤ a ∧ a + p * (r - 1) ≤ n) :
    Excluded ((fun a => {x | ∃ i < r, x = a + p * i}) '' D) {P | P ⊆ Set.Icc 1 n} (HasRun k) ↔
      ∀ a ∈ D, a ≤ k ∧ (r = 1 ∨ p ≤ k) ∧ n < a + p * (r - 1) + k := by
  rw [run_excluded_iff hk, Set.forall_mem_image]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨h1, hn⟩ := hD a ha
  constructor
  · intro h
    have mono {i j : ℕ} (hij : i ≤ j) : p * i ≤ p * j := Nat.mul_le_mul_left p hij
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨_, ⟨i, -, rfl⟩, -, h⟩ := h 0 (.inl rfl) (by omega)
      omega
    · by_contra! hc
      have := mono (show 1 ≤ r - 1 by omega)
      obtain ⟨_, ⟨i, -, rfl⟩, h, h'⟩ := h a (.inr ⟨0, hr, by simp⟩) (by omega)
      rcases i.eq_zero_or_pos with rfl | hi
      · omega
      · have := mono hi
        omega
    · by_contra! hc
      obtain ⟨_, ⟨i, hi, rfl⟩, h, -⟩ := h _ (.inr ⟨r - 1, by omega, rfl⟩) hc
      have := mono (show i ≤ r - 1 by omega)
      omega
  · rintro ⟨hak, hp, hend⟩ x (rfl | ⟨i, hi, rfl⟩) hx
    · exact ⟨a, ⟨0, hr, by simp⟩, h1, by omega⟩
    · have hir : i ≠ r - 1 := by rintro rfl; omega
      have : p ≤ k := by omega
      have hp0 : p ≠ 0 := by rintro rfl; simp at hx hend; omega
      exact ⟨a + p * (i + 1), ⟨i + 1, by omega, rfl⟩, by rw [mul_add]; omega, by rw [mul_add]; omega⟩

end Cascade.Inspection.Reach
