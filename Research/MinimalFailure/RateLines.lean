import Research.MinimalFailure.Basic

/-!
# Common unknown rate error, exact stamps (critic check of yh42ktsw §6)

Round `i` under hypothesis `p` constrains the (rate, offset) pair `x = (r, δ)` to the line
`δ = b i - r * a i p` (B's reading `b i`, A's start `a i p`).

* `lines_crit_card_le_one`: if the lines of hypothesis `p` on `S` are pairwise distinct and
  `|S| ≥ 4`, at most one round of `S` is critical for `p`; hence
  `lines_minFail_card_le`: minimal failures have at most `max 3 m` rounds.
* `rateDup_minFail`: without distinctness the bound fails: two hypotheses, four rounds,
  a minimal failure of size `4 > max 3 2`.
-/

namespace MinimalFailure

open Finset

variable {ι P K : Type*} [Field K]

/-- Rate-and-offset line constraints. -/
def lineC (a : ι → P → K) (b : ι → K) : P → ι → Set (K × K) :=
  fun p i => {x | x.2 = b i - x.1 * a i p}

variable [DecidableEq ι]

/-- Pairwise distinct lines and at least four rounds: at most one critical round. -/
theorem lines_crit_card_le_one (a : ι → P → K) (b : ι → K) {p : P} {S : Finset ι}
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (a i p, b i) ≠ (a j p, b j))
    (hS : 4 ≤ S.card) : (crit (lineC a b) p S).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra huv
  rw [mem_crit] at hu hv
  obtain ⟨x, hx⟩ := hu.2.2
  obtain ⟨y, hy⟩ := hv.2.2
  have hc : 1 < ((S.erase u).erase v).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := u)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase u) (a := v)
    omega
  obtain ⟨t₁, ht₁, t₂, ht₂, ht⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_erase] at ht₁ ht₂
  obtain ⟨h1v, h1u, h1S⟩ := ht₁
  obtain ⟨h2v, h2u, h2S⟩ := ht₂
  have hx1 : x.2 = b t₁ - x.1 * a t₁ p := hx t₁ (Finset.mem_erase.2 ⟨h1u, h1S⟩)
  have hx2 : x.2 = b t₂ - x.1 * a t₂ p := hx t₂ (Finset.mem_erase.2 ⟨h2u, h2S⟩)
  have hy1 : y.2 = b t₁ - y.1 * a t₁ p := hy t₁ (Finset.mem_erase.2 ⟨h1v, h1S⟩)
  have hy2 : y.2 = b t₂ - y.1 * a t₂ p := hy t₂ (Finset.mem_erase.2 ⟨h2v, h2S⟩)
  have hne := hdist t₁ h1S t₂ h2S ht
  have ha : a t₁ p ≠ a t₂ p := by
    intro hae
    apply hne
    have : b t₁ = b t₂ := by
      have := hx1.symm.trans hx2
      rw [hae] at this
      linear_combination this
    rw [hae, this]
  have hxy1 : x.1 = y.1 := by
    have key : (x.1 - y.1) * (a t₁ p - a t₂ p) = 0 := by
      linear_combination hx1 - hx2 - hy1 + hy2
    rcases mul_eq_zero.1 key with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) ha
  have hxy : x = y := by
    have h2 : x.2 = y.2 := by rw [hx1, hy1, hxy1]
    exact Prod.ext hxy1 h2
  apply hu.2.1
  refine ⟨x, fun i hi => ?_⟩
  by_cases hiu : i = u
  · subst hiu
    rw [hxy]
    exact hy i (Finset.mem_erase.2 ⟨huv, hi⟩)
  · exact hx i (Finset.mem_erase.2 ⟨hiu, hi⟩)

/-- Every set of lines with no common point has a failing sub-family of at most three. -/
theorem lines_minFail_card_le [Fintype P] (a : ι → P → K) (b : ι → K) {S : Finset ι}
    (hdist : ∀ p, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (a i p, b i) ≠ (a j p, b j))
    (h : MinFail (lineC a b) S) : S.card ≤ max 3 (Fintype.card P) := by
  by_cases hS : 4 ≤ S.card
  · have := (card_le_sum_crit h).trans
      (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
        lines_crit_card_le_one a b (p := p) (hdist p) hS)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at this
    exact le_max_of_le_right this
  · exact le_max_of_le_left (by omega)

/-! ## Distinctness is needed -/

/-- B's readings in four rounds. -/
def rateB : Fin 4 → ℚ := ![0, 0, 1, 1]
/-- A's start times: rounds 0, 1 repeat pump 0's line; rounds 2, 3 repeat pump 1's line. -/
def rateA : Fin 4 → Fin 2 → ℚ := ![![1, 2], ![1, 3], ![2, 1], ![3, 1]]

theorem rateDup_minFail : MinFail (lineC rateA rateB) (Finset.univ : Finset (Fin 4)) := by
  constructor
  · rintro ⟨p, x, hx⟩
    have h0 := hx 0 (by simp)
    have h1 := hx 1 (by simp)
    have h2 := hx 2 (by simp)
    have h3 := hx 3 (by simp)
    fin_cases p <;> simp [lineC, rateA, rateB] at h0 h1 h2 h3 <;> linarith
  · intro r _
    fin_cases r
    · refine ⟨1, (-1/2, 3/2), fun i hi => ?_⟩
      fin_cases i <;> simp [lineC, rateA, rateB] at hi ⊢ <;> norm_num
    · refine ⟨1, (-1, 2), fun i hi => ?_⟩
      fin_cases i <;> simp [lineC, rateA, rateB] at hi ⊢ <;> norm_num
    · refine ⟨0, (1/2, -1/2), fun i hi => ?_⟩
      fin_cases i <;> simp [lineC, rateA, rateB] at hi ⊢ <;> norm_num
    · refine ⟨0, (1, -1), fun i hi => ?_⟩
      fin_cases i <;> simp [lineC, rateA, rateB] at hi ⊢ <;> norm_num

/-- The duplicate-line record exceeds `max 3 m` (here `m = 2`). -/
theorem rateDup_exceeds :
    MinFail (lineC rateA rateB) (Finset.univ : Finset (Fin 4)) ∧
      max 3 (Fintype.card (Fin 2)) < (Finset.univ : Finset (Fin 4)).card :=
  ⟨rateDup_minFail, by simp⟩

end MinimalFailure
