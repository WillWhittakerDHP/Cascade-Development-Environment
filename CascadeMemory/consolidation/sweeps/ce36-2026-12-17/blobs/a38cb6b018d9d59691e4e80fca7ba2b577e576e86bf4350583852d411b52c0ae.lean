import Mathlib

/-! Pressure observations on finite series paths, and zero flow in parallel. -/
namespace PortMeasurements

/-- Propagate the pressure over the segments up to the next measured node. -/
def downstream (p : ℝ) : List ℝ → ℝ
  | [] => p
  | d :: ds => downstream (p - d) ds

theorem downstream_eq (p : ℝ) (ds : List ℝ) :
    downstream p ds = p - ds.sum := by
  induction ds generalizing p with
  | nil => simp [downstream]
  | cons d ds ih =>
    rw [downstream, ih, List.sum_cons]
    ring

/-- Read the end of each successive block, starting at the measured inlet. -/
def readings (p : ℝ) : List (List ℝ) → List ℝ
  | [] => []
  | ds :: blocks =>
    let q := downstream p ds
    q :: readings q blocks

def differences (p : ℝ) : List ℝ → List ℝ
  | [] => []
  | q :: qs => (p - q) :: differences q qs

/-- On any fixed block shape, restrict both sides to nonnegative drops to
obtain the product of the nonnegative block simplices. -/
theorem readings_iff_block_totals (p : ℝ) (blocks : List (List ℝ)) (qs : List ℝ) :
    readings p blocks = qs ↔ blocks.map List.sum = differences p qs := by
  induction blocks generalizing p qs with
  | nil => cases qs <;> simp [readings, differences]
  | cons b bs ih =>
    cases qs with
    | nil => simp [readings, differences]
    | cons q qs =>
      simp only [readings, downstream_eq, differences, List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨head, tail⟩
        rw [head] at tail
        exact ⟨by linarith, (ih q qs).mp tail⟩
      · rintro ⟨head, tail⟩
        have hq : p - b.sum = q := by linarith
        refine ⟨hq, ?_⟩
        rw [hq]
        exact (ih q qs).mpr tail

/-- A coordinate of a nonnegative finite allocation realizes precisely the
closed interval when the block has a second coordinate. -/
theorem share_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι)
    (hab : a ≠ b) (T t : ℝ) :
    (∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = T ∧ d a = t) ↔
      0 ≤ t ∧ t ≤ T := by
  constructor
  · rintro ⟨d, hn, hs, ha⟩
    rw [← ha, ← hs]
    exact ⟨hn a, Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ a)⟩
  · rintro ⟨ht, hT⟩
    let d := fun i : ι => (if i = a then t else 0) + (if i = b then T - t else 0)
    refine ⟨d, ?_, ?_, ?_⟩
    · intro i
      dsimp [d]
      exact add_nonneg (by split <;> linarith) (by split <;> linarith)
    · simp [d, Finset.sum_add_distrib] <;> ring
    · simp [d, hab]

abbrev Law := ℝ → ℝ → Prop

def passive (L : Law) := ∀ v i, L v i → 0 ≤ v * i

/-- With the same voltage and opposite currents, the total current is zero. -/
theorem passive_parallel_hold (L S : Law) (hL : passive L) (hS : passive S)
    (oL : L 0 0) (oS : S 0 0) (v : ℝ) :
    (∃ i, L v i ∧ S v (-i)) ↔ L v 0 ∧ S v 0 := by
  constructor
  · rintro ⟨i, hi, hj⟩
    by_cases hv : v = 0
    · subst v
      exact ⟨oL, oS⟩
    · have hz : v * i = 0 := by
        have hp := hL v i hi
        have hm := hS v (-i) hj
        rw [mul_neg] at hm
        linarith
      have hi0 := (mul_eq_zero.mp hz).resolve_left hv
      subst i
      simpa using And.intro hi hj
  · rintro ⟨hi, hj⟩
    exact ⟨0, hi, by simpa using hj⟩

end PortMeasurements
