import CascadeMemory.MinimalFailure.Fit.Attainment
import CascadeMemory.MinimalFailure.Fit.Occurrences

/-!
# Sharp bound for finitely many exact values per round

With at most `k` admissible values per round, a minimal failure under `m` hypotheses has at most `max (k + 1) (m k)`
rounds (`finC_minFail_card_le_max`).  A hypothesis with a non-critical round in `S` has at most `k` critical rounds
(`finC_crit_card_le_of_noncrit`), and so has every hypothesis once `S` has at least `k + 2` rounds
(`finC_crit_card_le`).  In any type with `k + 1` values the bound is attained: `finC_sharp` (`m ≥ 2`, `k ≥ 1`, `m k`
rounds) and `finC_allButOne` (`m = 1`, `k + 1` rounds, each allowing all of `k + 1` values but its own).

Exact offsets, one value `d i p` for round `i` under hypothesis `p`, are the case `k = 1`: at most one critical round
among three or more, and at most `max 2 m` rounds in a minimal failure.
-/

namespace Cascade.MinimalFailure

open Finset

variable {ι P X : Type*} [DecidableEq ι]

theorem finC_crit_card_le_of_noncrit (D : P → ι → Finset X) (p : P) (k : ℕ)
    (hk : ∀ i, (D p i).card ≤ k) {S : Finset ι} {t : ι} (ht : t ∈ S)
    (htc : t ∉ crit (finC D) p S) : (crit (finC D) p S).card ≤ k := by
  have h := crit_card_le_encard ht htc
  rw [finC, Set.encard_coe_eq_coe_finsetCard] at h
  exact (Nat.cast_le.1 h).trans (hk t)

theorem finC_crit_card_le (D : P → ι → Finset X) (p : P) (k : ℕ) (hk : ∀ i, (D p i).card ≤ k) {S : Finset ι}
    (hS : k + 2 ≤ S.card) : (crit (finC D) p S).card ≤ k := by
  classical
  by_cases h : S ⊆ crit (finC D) p S
  · have := (card_le_card h).trans (crit_card_le_of_helly (finC_helly D p k hk) S)
    omega
  · obtain ⟨t, ht, htc⟩ := not_subset.1 h
    exact finC_crit_card_le_of_noncrit D p k hk ht htc

theorem finC_minFail_card_le_max [Fintype P] (D : P → ι → Finset X) (k : ℕ)
    (hk : ∀ p i, (D p i).card ≤ k) {S : Finset ι} (h : MinFail (finC D) S) :
    S.card ≤ max (k + 1) (Fintype.card P * k) := by
  classical
  by_cases hall : ∃ p, ∀ t ∈ S, t ∈ crit (finC D) p S
  · obtain ⟨p, hp⟩ := hall
    have h1 : S ⊆ crit (finC D) p S := hp
    have h2 := crit_card_le_of_helly (finC_helly D p k (hk p)) S
    exact le_max_of_le_left ((Finset.card_le_card h1).trans h2)
  · push Not at hall
    have := (card_le_sum_crit h).trans (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => by
      obtain ⟨t, ht, htc⟩ := hall p
      exact finC_crit_card_le_of_noncrit D p k (hk p) ht htc)
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ] at this
    exact le_max_of_le_right this

/-- `f` lists `k + 1` values.  Hypothesis `p` has the block `{p} × Fin k`; under `p`, round `(p, j)` allows every listed
value but the `j`-th, and every other round every listed value but the last. -/
def finSharp {k : ℕ} (f : Fin (k + 1) ↪ X) (m : ℕ) : Fin m → Fin m × Fin k → Finset X :=
  fun p r => (univ.erase (if r.1 = p then r.2.castSucc else Fin.last k)).map f

theorem finSharp_card {k : ℕ} (f : Fin (k + 1) ↪ X) (m : ℕ) (p : Fin m) (r : Fin m × Fin k) :
    (finSharp f m p r).card = k := by
  simp [finSharp]

theorem finC_sharp {k : ℕ} (f : Fin (k + 1) ↪ X) (m : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    MinFail (finC (finSharp f m)) (univ : Finset (Fin m × Fin k)) ∧
      (univ : Finset (Fin m × Fin k)).card = m * k := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rintro ⟨p, x, hx⟩
    obtain ⟨q, hq⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega : 1 < Fintype.card (Fin m)) p
    have h1 : x ∈ finSharp f m p (q, ⟨0, hk⟩) := mem_coe.1 (hx _ (mem_univ _))
    simp only [finSharp, hq, if_false, mem_map, mem_erase, mem_univ, and_true] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hy
    have h2 : f j.castSucc ∈ finSharp f m p (p, j) := mem_coe.1 (hx _ (mem_univ _))
    simp [finSharp] at h2
  · rintro ⟨p, j⟩ _
    refine ⟨p, f j.castSucc, fun ⟨q, i⟩ hr => mem_coe.2 (mem_map_of_mem f (mem_erase.2 ⟨?_, mem_univ _⟩))⟩
    split_ifs with hqp
    · rintro h
      exact (mem_erase.1 hr).1 (Prod.ext hqp (Fin.castSucc_injective k h).symm)
    · exact (Fin.castSucc_lt_last j).ne

theorem finC_allButOne {k : ℕ} (f : Fin (k + 1) ↪ X) :
    MinFail (finC fun (_ : Unit) (j : Fin (k + 1)) => (univ.erase j).map f) univ ∧
      ∀ j : Fin (k + 1), ((univ.erase j).map f).card = k := by
  refine ⟨⟨?_, fun r _ => ⟨(), f r, fun i hi => ?_⟩⟩, by simp⟩
  · rintro ⟨_, x, hx⟩
    obtain ⟨y, -, rfl⟩ := mem_map.1 (mem_coe.1 (hx 0 (mem_univ 0)))
    simpa [finC] using hx y (mem_univ y)
  · simpa [finC, eq_comm] using hi

end Cascade.MinimalFailure
