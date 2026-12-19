import Research.MinimalFailure.Offsets
import Research.MinimalFailure.Occurrences

/-!
# Sharp bound for finitely many exact values per round (critic, B047)

`finC_minFail_card_le` gives `m (k + 1)`. The sharp bound is `max (k + 1) (m k)`:
a hypothesis with a non-critical round in `S` has at most `k` critical rounds
(the rescuing parameters of distinct critical rounds are distinct and all lie in
the non-critical round's `k` values). For `k = 1` this is the exact-offset bound
`max 2 m`. Attained: `finC_sharp` (`m ≥ 2`, `k ≥ 1`, `m k` rounds); for `m = 1`
the classical `k + 1` example. Also `offsets_sharp_one`: `max 2 m` is attained at `m = 1`.
-/

namespace MinimalFailure

open Finset

variable {ι P X : Type*} [DecidableEq ι]

theorem finC_crit_card_le_of_noncrit (D : P → ι → Finset X) (p : P) (k : ℕ)
    (hk : ∀ i, (D p i).card ≤ k) {S : Finset ι} {t : ι} (ht : t ∈ S)
    (htc : t ∉ crit (finC D) p S) : (crit (finC D) p S).card ≤ k := by
  classical
  have hw : ∀ a ∈ crit (finC D) p S, ∃ x : X, (∀ i ∈ S.erase a, x ∈ D p i) := by
    intro a ha
    obtain ⟨x, hx⟩ := (mem_crit.1 ha).2.2
    exact ⟨x, fun i hi => Finset.mem_coe.1 (hx i hi)⟩
  choose f hf using hw
  have hnot : ∀ a (ha : a ∈ crit (finC D) p S), f a ha ∉ D p a := by
    intro a ha hxa
    apply (mem_crit.1 ha).2.1
    refine ⟨f a ha, fun i hi => ?_⟩
    by_cases hia : i = a
    · subst hia; exact Finset.mem_coe.2 hxa
    · exact Finset.mem_coe.2 (hf a ha i (Finset.mem_erase.2 ⟨hia, hi⟩))
  have hta : ∀ a ∈ crit (finC D) p S, t ≠ a := by
    rintro a ha rfl; exact htc ha
  calc (crit (finC D) p S).card = (crit (finC D) p S).attach.card := (card_attach).symm
    _ ≤ (D p t).card := by
        apply Finset.card_le_card_of_injOn (fun a => f a.1 a.2)
        · intro a _
          exact hf a.1 a.2 t (Finset.mem_erase.2 ⟨hta a.1 a.2, ht⟩)
        · intro a _ b _ hab
          by_contra hne
          have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
          apply hnot a.1 a.2
          simp only at hab
          rw [hab]
          exact hf b.1 b.2 a.1 (Finset.mem_erase.2 ⟨hne', (mem_crit.1 a.2).1⟩)
    _ ≤ k := hk t

/-- **Sharp finite-values bound**: `|S| ≤ max (k + 1) (m k)`. -/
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

/-- Sharpness data: hypothesis `p` owns the block `{p} × Fin k`; round `(p, j)` allows
`{0..k} \ {j}` under `p`; every other round allows `{0..k-1}` under `p`. -/
def finSharp (m k : ℕ) : Fin m → Fin m × Fin k → Finset ℕ :=
  fun p r => if r.1 = p then (Finset.range (k + 1)).erase r.2 else Finset.range k

theorem finSharp_card_le (m k : ℕ) (p : Fin m) (r : Fin m × Fin k) :
    (finSharp m k p r).card ≤ k := by
  unfold finSharp
  split_ifs
  · have := r.2.isLt
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega)]; simp
  · simp

theorem finC_sharp (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    MinFail (finC (finSharp m k)) (Finset.univ : Finset (Fin m × Fin k)) ∧
      (Finset.univ : Finset (Fin m × Fin k)).card = m * k := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rintro ⟨p, x, hx⟩
    obtain ⟨q, hq⟩ :=
      Fintype.exists_ne_of_one_lt_card (by simp; omega : 1 < Fintype.card (Fin m)) p
    have h1 : x ∈ finSharp m k p (q, ⟨0, hk⟩) := Finset.mem_coe.1 (hx _ (Finset.mem_univ _))
    simp [finSharp, hq] at h1
    have h2 : x ∈ finSharp m k p (p, ⟨x, h1⟩) := Finset.mem_coe.1 (hx _ (Finset.mem_univ _))
    simp [finSharp] at h2
  · rintro ⟨p, j⟩ _
    refine ⟨p, (j : ℕ), fun r hr => ?_⟩
    have hne : r ≠ (p, j) := (Finset.mem_erase.1 hr).1
    show (j : ℕ) ∈ (finSharp m k p r : Set ℕ)
    rw [Finset.mem_coe]
    obtain ⟨q, j'⟩ := r
    have := j.isLt
    unfold finSharp
    by_cases hqp : q = p
    · subst hqp
      have hjj : j' ≠ j := fun h => hne (by rw [h])
      simp only [ite_true, Finset.mem_erase, Finset.mem_range]
      exact ⟨fun h => hjj (Fin.ext h.symm), by omega⟩
    · simp [hqp]

/-- `max 2 m` is attained at `m = 1` too (two rounds with different exact values). -/
theorem offsets_sharp_one :
    MinFail (offC (fun (i : Fin 2) (_ : Unit) => (i : ℝ))) (Finset.univ : Finset (Fin 2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, x, hx⟩
    have h0 : x = ((0 : Fin 2) : ℝ) := hx 0 (by simp)
    have h1 : x = ((1 : Fin 2) : ℝ) := hx 1 (by simp)
    rw [h0] at h1; norm_num at h1
  · intro r _
    fin_cases r
    · exact ⟨(), 1, fun i hi => by fin_cases i <;> simp_all [offC]⟩
    · exact ⟨(), 0, fun i hi => by fin_cases i <;> simp_all [offC]⟩

end MinimalFailure
