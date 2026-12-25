import Mathlib

/-!
# Pressure readings on finite series paths, and zero flow in parallel

Readings at the block ends of a path fix exactly the block totals (`readings_iff_block_totals`).  In a block of two or
more nonnegative drops with total `T`, over any partially ordered commutative group, one drop takes exactly the values
in `[0, T]` (`share_iff`).  Two passive laws that admit `(0, 0)` pass zero total flow in parallel at `v` iff each admits
zero flow there (`passive_parallel_hold`).
-/
namespace Cascade.Assembly.Ports.SeriesParallel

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

/-- Read the end of each successive block, starting at the measured inlet.  The drops are those of the path while it is
read, with whatever flow the instruments draw. -/
def readings (p : ℝ) : List (List ℝ) → List ℝ
  | [] => []
  | ds :: blocks =>
    let q := downstream p ds
    q :: readings q blocks

def differences (p : ℝ) : List ℝ → List ℝ
  | [] => []
  | q :: qs => (p - q) :: differences q qs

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

theorem share_iff {G ι : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (T t : G) :
    (∃ d : ι → G, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = T ∧ d a = t) ↔ 0 ≤ t ∧ t ≤ T := by
  constructor
  · rintro ⟨d, h, rfl, rfl⟩
    exact ⟨h a, Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ a)⟩
  · rintro ⟨h0, h1⟩
    exact ⟨Pi.single a t + Pi.single b (T - t),
      fun i => add_nonneg ((Pi.single_nonneg.2 h0 : 0 ≤ (Pi.single a t : ι → G)) i)
        ((Pi.single_nonneg.2 (sub_nonneg.2 h1) : 0 ≤ (Pi.single b (T - t) : ι → G)) i),
      by simp [Finset.sum_add_distrib], by simp [hab]⟩

abbrev Law := ℝ → ℝ → Prop

def passive (L : SeriesParallel.Law) := ∀ v i, L v i → 0 ≤ v * i

theorem passive_parallel_hold (L S : SeriesParallel.Law) (hL : passive L) (hS : passive S)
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

end Cascade.Assembly.Ports.SeriesParallel
