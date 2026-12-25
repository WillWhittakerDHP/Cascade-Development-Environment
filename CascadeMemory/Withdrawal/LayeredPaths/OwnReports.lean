import CascadeMemory.Withdrawal.LayeredPaths.LayeredProfiles

/-!
# The number of minimal withdrawals, and transitions with their own reports

The bound `M n k` is at least `2 ^ (n - 1)` once `n ≥ 1` and `k ≥ 4` (`two_pow_le_M`), and `sharp n k` attains it
(`SharpBound.minimal_encard`), so their number is exponential in `n`; at `k = 3` it is `n * (n + 1) / 2`
(`M_three`).

Without the separate opening of the two ends the bound fails. If every transition is blocked by its own report and
`n ≥ 1`, nothing is available under `∅` (`ownReports_not_avl`), and the minimal withdrawals are the report sets of the
`k ^ (n - 1)` paths between the ends (`ownReports_minimal_encard`); at `n = k = 3` that is `9 > M 3 3 = 6`
(`M_three_lt_ownReports`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

theorem two_pow_le_M {n k : ℕ} (hn : 1 ≤ n) (hk : 4 ≤ k) : 2 ^ (n - 1) ≤ M n k :=
  calc 2 ^ (n - 1) ≤ (n - (n - 1)) * (k - 2) ^ (n - 1) := by
        rw [show n - (n - 1) = 1 by omega, one_mul]; exact Nat.pow_le_pow_left (by omega) _
    _ ≤ M n k := single_le_sum (f := fun r => (n - r) * (k - 2) ^ r) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))

variable {n k : ℕ}

/-- Every transition between `k` values is possible and blocked by its own report. -/
abbrev ownReports (n k : ℕ) (a b : Fin k) : Layered n (Fin n × Fin k × Fin k) :=
  ofTable (fun i x y => some {(i, x, y)}) a b

/-- The reports of the transitions of `p`. -/
def pathReports (p : Fin (n + 1) → Fin k) : Finset (Fin n × Fin k × Fin k) :=
  univ.image fun i => (i, p i.castSucc, p i.succ)

theorem ownReports_avail_iff (a b : Fin k) (W : Finset (Fin n × Fin k × Fin k)) :
    (ownReports n k a b).Avail W ↔ ∃ p, p 0 = a ∧ p (Fin.last n) = b ∧ pathReports p ⊆ W := by
  simp [Layered.Avail, Layered.Avl, pathReports, image_subset_iff]
  exact exists_congr fun p => by tauto

theorem ownReports_not_avl (hn : 1 ≤ n) (a b : Fin k) (p : Fin (n + 1) → Fin k) : ¬ (ownReports n k a b).Avl ∅ p :=
  fun h => by simpa using (h ⟨0, hn⟩).2

theorem eq_of_pathReports_subset {p q : Fin (n + 1) → Fin k} (h0 : q 0 = p 0) (h : pathReports q ⊆ pathReports p) :
    q = p := by
  funext l
  induction l using Fin.cases with
  | zero => exact h0
  | succ i =>
    obtain ⟨j, -, hj⟩ := mem_image.1 (h (mem_image_of_mem _ (mem_univ i)))
    simp only [Prod.mk.injEq] at hj
    obtain ⟨rfl, -, h⟩ := hj
    exact h.symm

theorem ownReports_minimal_iff (a b : Fin k) {W : Finset (Fin n × Fin k × Fin k)} :
    Minimal (ownReports n k a b).Avail W ↔ ∃ p, p 0 = a ∧ p (Fin.last n) = b ∧ W = pathReports p := by
  simp only [Minimal, ownReports_avail_iff]
  constructor
  · rintro ⟨⟨p, h0, hn, hp⟩, hmin⟩
    exact ⟨p, h0, hn, hp.antisymm' (hmin ⟨p, h0, hn, subset_rfl⟩ hp)⟩
  · rintro ⟨p, h0, hn, rfl⟩
    refine ⟨⟨p, h0, hn, subset_rfl⟩, fun W ⟨q, hq0, _, hq⟩ hW => ?_⟩
    rwa [← eq_of_pathReports_subset (hq0.trans h0.symm) (hq.trans hW)]

theorem ownReports_minimal_encard (hn : 1 ≤ n) (a b : Fin k) :
    {W | Minimal (ownReports n k a b).Avail W}.encard = k ^ (n - 1) := by
  classical
  let T (l : Fin (n + 1)) : Finset (Fin k) := if l = 0 then {a} else if l = Fin.last n then {b} else univ
  have hl : Fin.last n ≠ 0 := fun h => by simp [Fin.ext_iff] at h; omega
  have hset : {W | Minimal (ownReports n k a b).Avail W} = pathReports '' ↑(Fintype.piFinset T) := by
    ext W
    simp only [Set.mem_setOf_eq, ownReports_minimal_iff, Set.mem_image, mem_coe, Fintype.mem_piFinset]
    refine exists_congr fun p => ⟨fun ⟨h0, hn, h⟩ => ⟨fun l => ?_, h.symm⟩, fun ⟨hp, h⟩ => ⟨?_, ?_, h.symm⟩⟩
    · simp only [T]; split_ifs with h1 h2
      · subst h1; simp [h0]
      · subst h2; simp [hn]
      · exact mem_univ _
    · simpa [T] using hp 0
    · simpa [T, hl] using hp (Fin.last n)
  rw [hset, Set.InjOn.encard_image fun p hp q hq h => (eq_of_pathReports_subset ?_ h.ge).symm,
    Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
  · rw [prod_congr rfl fun l _ => show (T l).card = if l ∈ Ioo 0 (Fin.last n) then k else 1 by
      simp only [T, mem_Ioo, Fin.pos_iff_ne_zero, Fin.lt_last_iff_ne_last]
      by_cases h1 : l = 0
      · simp [h1]
      by_cases h2 : l = Fin.last n
      · simp [h2, hl]
      simp [h1, h2], prod_ite_mem, univ_inter, prod_const, Fin.card_Ioo]
    simp
  · have h1 := Fintype.mem_piFinset.1 (mem_coe.1 hp) 0
    have h2 := Fintype.mem_piFinset.1 (mem_coe.1 hq) 0
    simp only [T, if_true, mem_singleton] at h1 h2
    rw [h1, h2]

theorem M_three_lt_ownReports : (M 3 3 : ℕ∞) < {W | Minimal (ownReports 3 3 0 0).Avail W}.encard := by
  rw [ownReports_minimal_encard (by norm_num)]; decide

end Cascade.Withdrawal.LayeredPaths
