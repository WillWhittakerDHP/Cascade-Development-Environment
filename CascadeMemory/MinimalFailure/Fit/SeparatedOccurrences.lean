import CascadeMemory.MinimalFailure.Fit.ConvexConstraints
import CascadeMemory.MinimalFailure.Fit.Occurrences

/-!
# Tolerance occurrences a fixed gap apart

A round allows the parameters within `1` of one of its at most `k` occurrences.  These intervals may overlap or touch.
When every gap they leave has length at least `g > 0`, so that two allowed parameters less than `g` apart have only
allowed parameters between them, minimal failures are bounded, by a quantity of order `1/g` for fixed `k`.  This covers
occurrences pairwise at least `2 + g` apart.  The order is attained: the `n + 2` rounds of `twoC_minFail` have gaps
`4 / n`.  Without a lower bound on the gaps there is no bound, for any positive number of hypotheses.
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open Finset

variable {ι P : Type*} [DecidableEq ι]

theorem separated_helly {D : P → ι → Finset ℝ} {p : P} {k : ℕ} {g : ℝ} (hg : 0 < g) (hk : ∀ i, (D p i).card ≤ k)
    (hD : ∀ i, ∀ x ∈ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1), ∀ z ∈ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1),
      z - x < g → Set.Icc x z ⊆ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) :
    HellyWitness (fun p i => ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) p (2 * k * (⌊2 / g⌋₊ + 1) + 1) := by
  intro S hS
  obtain rfl | ⟨i₀, h₀⟩ := S.eq_empty_or_nonempty
  · exact (hS ⟨0, by simp⟩).elim
  -- Cut the intervals of one round into pieces shorter than `g`; inside a piece every constraint is convex.
  let L (t : ℝ × ℤ) : Set ℝ := (fun x => ⌊(x - t.1 + 1) / g⌋) ⁻¹' {t.2}
  let F (t : ℝ × ℤ) (i : ι) : Set ℝ := (⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) ∩ L t
  have hF t i : Convex ℝ (F t i) := by
    refine Set.OrdConnected.convex ⟨fun x hx z hz y hy => ?_⟩
    have hL : (L t).OrdConnected := Set.ordConnected_singleton.preimage_mono fun x y h => by gcongr
    refine ⟨?_, hL.out hx.2 hz.2 hy⟩
    have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (hz.2.trans hx.2.symm)
    rw [← sub_div, abs_lt, div_lt_one hg] at hlt
    exact hD i x hx.1 z hz.1 (by linarith [hlt.2]) hy
  have hU t : ∃ U ⊆ S, U.card ≤ 2 ∧ ¬ PFits (fun _ : Unit => F t) () U := by
    simpa using convex_helly (C := fun _ : Unit => F t) (p := ()) (hF t) S
      fun ⟨x, hx⟩ => hS ⟨x, fun i hi => (hx i hi).1⟩
  choose U hUS hU2 hU using hU
  let T := D p i₀ ×ˢ Icc (0 : ℤ) ⌊2 / g⌋₊
  refine ⟨insert i₀ (T.biUnion U), insert_subset h₀ (biUnion_subset.2 fun t _ => hUS t), ?_, fun ⟨x, hx⟩ => ?_⟩
  · refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_biUnion_le_card_mul T U 2 fun t _ => hU2 t).trans ?_))
    have : T.card = (D p i₀).card * (⌊2 / g⌋₊ + 1) := by simp [T]
    rw [this, mul_comm _ 2, ← mul_assoc]
    gcongr
    exact hk i₀
  · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hx i₀ (mem_insert_self _ _))
    have h0 : 0 ≤ (x - c + 1) / g := div_nonneg (by linarith [hxc.1]) hg.le
    have hT : (c, ⌊(x - c + 1) / g⌋) ∈ T := by
      refine mem_product.2 ⟨hc, mem_Icc.2 ⟨Int.floor_nonneg.2 h0, ?_⟩⟩
      rw [Int.natCast_floor_eq_floor (by positivity)]
      dsimp only
      gcongr
      linarith [hxc.2]
    exact hU _ ⟨x, fun i hi => ⟨hx i (mem_insert_of_mem (mem_biUnion.2 ⟨_, hT, hi⟩)), rfl⟩⟩

theorem separated_minFail_card_le [Fintype P] {D : P → ι → Finset ℝ} {k : ℕ} {g : ℝ} (hg : 0 < g)
    (hk : ∀ p i, (D p i).card ≤ k)
    (hD : ∀ p i, ∀ x ∈ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1), ∀ z ∈ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1),
      z - x < g → Set.Icc x z ⊆ ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) {S : Finset ι}
    (h : MinFail (fun p i => ⋃ c ∈ D p i, Set.Icc (c - 1) (c + 1)) S) :
    S.card ≤ Fintype.card P * (2 * k * (⌊2 / g⌋₊ + 1) + 1) :=
  card_le_card_mul_helly _ (fun p => separated_helly hg (hk p) (hD p)) h

theorem holeV_sub_holeU (n : ℕ) (j : Fin (n + 2)) : holeV n j - holeU n j - 2 = 4 / n := by
  unfold holeV holeU; ring

theorem twoC_unbounded_of_nonempty (P : Type*) [Nonempty P] (N : ℕ) :
    ∃ (k : ℕ) (u v : Fin k → ℝ), N ≤ k ∧ MinFail (fun _ : P => twoC u v ()) (univ : Finset (Fin k)) := by
  have hf {k} (u v : Fin k → ℝ) (S) : Fits (fun _ : P => twoC u v ()) S ↔ Fits (twoC u v) S :=
    ⟨fun ⟨_, h⟩ => ⟨(), h⟩, fun ⟨_, h⟩ => ⟨Classical.arbitrary P, h⟩⟩
  exact ⟨N + 1 + 2, holeU (N + 1), holeV (N + 1), by omega,
    by simpa only [MinFail, hf] using twoC_minFail (N + 1) (by omega)⟩

end Cascade.MinimalFailure
