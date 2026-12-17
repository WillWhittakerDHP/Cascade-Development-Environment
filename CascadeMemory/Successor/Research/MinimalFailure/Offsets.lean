import Research.MinimalFailure.Basic

/-!
# Exact offsets and tolerance intervals (B047, items 2 and 3)

* Exact offsets: `C p i = {d i p}`. On a failing sub-record of at least three rounds,
  at most one round is critical; minimal failures have at most `max 2 m` rounds,
  and `m` is attained for every `m ≥ 2`.
* Tolerance: `C p i = Icc (d i p - 1) (d i p + 1)` in `ℝ`. Witness size 2 (Helly number
  of closed intervals); minimal failures have at most `2 m` rounds, attained for every `m`.
-/

namespace MinimalFailure

open Finset

variable {ι P X : Type*}

/-! ## Exact offsets -/

/-- Exact-offset constraints: round `i` under hypothesis `p` forces the value `d i p`. -/
def offC (d : ι → P → X) : P → ι → Set X := fun p i => {d i p}

variable [DecidableEq ι]

/-- With at least three rounds, a failing hypothesis has at most one critical round. -/
theorem offsets_crit_card_le_one (d : ι → P → X) {p : P} {S : Finset ι}
    (hS : 3 ≤ S.card) : (crit (offC d) p S).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rw [mem_crit] at ha hb
  obtain ⟨x, hx⟩ := ha.2.2
  obtain ⟨y, hy⟩ := hb.2.2
  have hc : 1 ≤ ((S.erase a).erase b).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := a)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase a) (a := b)
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < ((S.erase a).erase b).card)
  simp only [Finset.mem_erase] at ht
  obtain ⟨htb, hta, htS⟩ := ht
  have hxt : x = d t p := hx t (Finset.mem_erase.2 ⟨hta, htS⟩)
  have hyt : y = d t p := hy t (Finset.mem_erase.2 ⟨htb, htS⟩)
  apply ha.2.1
  refine ⟨x, fun i hi => ?_⟩
  by_cases hia : i = a
  · subst hia
    have : y = d i p := hy i (Finset.mem_erase.2 ⟨hab, hi⟩)
    show x = d i p
    rw [hxt, ← hyt, this]
  · exact hx i (Finset.mem_erase.2 ⟨hia, hi⟩)

/-- **Exact offsets.** Every minimal failure has at most `max 2 m` rounds. -/
theorem offsets_minFail_card_le [Fintype P] (d : ι → P → X) {S : Finset ι}
    (h : MinFail (offC d) S) : S.card ≤ max 2 (Fintype.card P) := by
  by_cases hS : 3 ≤ S.card
  · have := (card_le_sum_crit h).trans
      (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => offsets_crit_card_le_one d (p := p) hS)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at this
    exact le_max_of_le_right this
  · exact le_max_of_le_left (by omega)

/-- Sharpness data: pump `j` reads `1` in round `j` and `0` elsewhere. -/
def offSharp (m : ℕ) : Fin m → Fin m → ℝ := fun i j => if i = j then 1 else 0

/-- **Sharpness (exact offsets).** For `m ≥ 2`, all `m` rounds form a minimal failure;
for `m ≥ 3` this exceeds `2`, so `max 2 m` is attained. -/
theorem offsets_sharp (m : ℕ) (hm : 2 ≤ m) :
    MinFail (offC (offSharp m)) (Finset.univ : Finset (Fin m)) ∧
      (Finset.univ : Finset (Fin m)).card = m := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · rintro ⟨j, x, hx⟩
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega : 1 < Fintype.card (Fin m)) j
    have h1 : x = offSharp m j j := hx j (Finset.mem_univ _)
    have h2 : x = offSharp m k j := hx k (Finset.mem_univ _)
    simp [offSharp, hk] at h1 h2
    rw [h1] at h2
    exact one_ne_zero h2
  · intro r _
    refine ⟨r, 0, fun i hi => ?_⟩
    have hne : i ≠ r := (Finset.mem_erase.1 hi).1
    show (0 : ℝ) = offSharp m i r
    simp [offSharp, hne]

/-! ## Tolerance intervals -/

/-- Tolerance constraints in `ℝ`: `Icc (d i p - 1) (d i p + 1)`. -/
def tolC (d : ι → P → ℝ) : P → ι → Set ℝ := fun p i => Set.Icc (d i p - 1) (d i p + 1)

omit [DecidableEq ι] in
/-- A hypothesis fits a sub-record iff the readings pairwise lie within `2`. -/
theorem tol_pfits_iff (d : ι → P → ℝ) (p : P) (S : Finset ι) :
    PFits (tolC d) p S ↔ ∀ i ∈ S, ∀ j ∈ S, d i p - 1 ≤ d j p + 1 := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    exact (hx i hi).1.trans (hx j hj).2
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by simp⟩
    obtain ⟨a, ha, hamax⟩ := S.exists_max_image (fun i => d i p) hne
    exact ⟨d a p - 1, fun i hi => ⟨by linarith [hamax i hi], h a ha i hi⟩⟩

/-- Helly number 2: a failing hypothesis fails already on two rounds. -/
theorem tol_helly (d : ι → P → ℝ) (p : P) : HellyWitness (tolC d) p 2 := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact absurd ⟨0, by simp⟩ hS
  obtain ⟨a, ha, hamax⟩ := S.exists_max_image (fun i => d i p) hne
  obtain ⟨b, hb, hbmin⟩ := S.exists_min_image (fun i => d i p) hne
  refine ⟨{a, b}, ?_, Finset.card_le_two, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  · intro hT
    apply hS
    rw [tol_pfits_iff] at hT ⊢
    have hab := hT a (by simp) b (by simp)
    intro i hi j hj
    linarith [hamax i hi, hbmin j hj]

/-- **Tolerance.** Every minimal failure has at most `2 m` rounds. -/
theorem tol_minFail_card_le [Fintype P] (d : ι → P → ℝ) {S : Finset ι}
    (h : MinFail (tolC d) S) : S.card ≤ 2 * Fintype.card P := by
  rw [mul_comm]
  exact card_le_card_mul_helly 2 (tol_helly d) h

/-- Sharpness data on rounds `Fin m × Bool`: pump `j` reads `+2` at `(j, true)`,
`-2` at `(j, false)` and `0` elsewhere. -/
def tolSharp (m : ℕ) : Fin m × Bool → Fin m → ℝ :=
  fun r j => if r.1 = j then (if r.2 then 2 else -2) else 0

/-- **Sharpness (tolerance).** The `2 m` rounds form a minimal failure. -/
theorem tol_sharp (m : ℕ) :
    MinFail (tolC (tolSharp m)) (Finset.univ : Finset (Fin m × Bool)) ∧
      (Finset.univ : Finset (Fin m × Bool)).card = 2 * m := by
  refine ⟨⟨?_, ?_⟩, by simp [mul_comm]⟩
  · rintro ⟨j, x, hx⟩
    have h1 := hx (j, true) (Finset.mem_univ _)
    have h2 := hx (j, false) (Finset.mem_univ _)
    simp only [tolC, tolSharp, ite_true, Set.mem_Icc] at h1 h2
    norm_num at h1 h2
    linarith [h1.1, h2.2]
  · rintro ⟨j, b⟩ _
    refine ⟨j, if b then -1 else 1, ?_⟩
    rintro ⟨k, c⟩ hi
    have hne : (k, c) ≠ (j, b) := (Finset.mem_erase.1 hi).1
    simp only [tolC, tolSharp, Set.mem_Icc]
    by_cases hk : k = j
    · subst hk
      have hcb : c ≠ b := fun h => hne (by rw [h])
      cases b <;> cases c <;> simp_all <;> norm_num
    · cases b <;> simp [hk]

/-- The `m = 2` instance with rows `(8,10), (12,10), (10,8), (10,12)`. -/
def tolEx : Fin 4 → Fin 2 → ℝ := ![![8, 10], ![12, 10], ![10, 8], ![10, 12]]

theorem tolEx_minFail : MinFail (tolC tolEx) (Finset.univ : Finset (Fin 4)) := by
  constructor
  · rintro ⟨p, hp⟩
    rw [tol_pfits_iff] at hp
    fin_cases p
    · have := hp 1 (by simp) 0 (by simp)
      norm_num [tolEx] at this
    · have := hp 3 (by simp) 2 (by simp)
      norm_num [tolEx] at this
  · intro r _
    fin_cases r
    · refine ⟨0, (tol_pfits_iff _ _ _).2 ?_⟩
      intro i hi j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi hj
      fin_cases i <;> fin_cases j <;> simp_all [tolEx] <;> norm_num
    · refine ⟨0, (tol_pfits_iff _ _ _).2 ?_⟩
      intro i hi j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi hj
      fin_cases i <;> fin_cases j <;> simp_all [tolEx] <;> norm_num
    · refine ⟨1, (tol_pfits_iff _ _ _).2 ?_⟩
      intro i hi j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi hj
      fin_cases i <;> fin_cases j <;> simp_all [tolEx] <;> norm_num
    · refine ⟨1, (tol_pfits_iff _ _ _).2 ?_⟩
      intro i hi j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi hj
      fin_cases i <;> fin_cases j <;> simp_all [tolEx] <;> norm_num

end MinimalFailure
