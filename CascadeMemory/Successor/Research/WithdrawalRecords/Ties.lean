import Mathlib

/-!
# Two diagnoses, ties (B051, Setting E)

`Δ : ℤ` is the cost of diagnosis 1 minus that of diagnosis 2. Each future report adds
`+1` (`true`) or `-1` (`false`). The answer at `Δ` is `(Δ ≤ 0, Δ ≥ 0)`: whether diagnosis 1,
resp. 2, is (weakly) preferred. Futures of length `≤ r` include all prefixes of each
other, so comparing final answers over all such futures is comparing answers at every step.
-/

namespace WithdrawalRecords.Ties

def step (b : Bool) : ℤ := if b then 1 else -1

def total (fut : List Bool) : ℤ := (fut.map step).sum

def answer (Δ : ℤ) : Bool × Bool := (decide (Δ ≤ 0), decide (0 ≤ Δ))

/-- `Δ` and `Δ'` give the same answers after every future of at most `r` reports. -/
def SameAnswers (r : ℕ) (Δ Δ' : ℤ) : Prop :=
  ∀ fut : List Bool, fut.length ≤ r → answer (Δ + total fut) = answer (Δ' + total fut)

lemma total_bounds (fut : List Bool) :
    -(fut.length : ℤ) ≤ total fut ∧ total fut ≤ fut.length := by
  induction fut with
  | nil => simp [total]
  | cons b L ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    cases b <;> simp [step] <;> omega

lemma total_replicate (k : ℕ) (b : Bool) : total (List.replicate k b) = k * step b := by
  simp [total, List.map_replicate, List.sum_replicate]

lemma total_append (a b : List Bool) : total (a ++ b) = total a + total b := by
  simp [total]

/-- A future of length `|Δ|` that brings `Δ` exactly to the tie. -/
lemma distinguish {r : ℕ} {Δ Δ' : ℤ} (hΔ : |Δ| ≤ r) (hne : Δ ≠ Δ') :
    ∃ fut : List Bool, fut.length ≤ r ∧ answer (Δ + total fut) ≠ answer (Δ' + total fut) := by
  refine ⟨List.replicate (-Δ).toNat true ++ List.replicate Δ.toNat false, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    rw [abs_le] at hΔ
    omega
  · rw [total_append, total_replicate, total_replicate]
    simp only [step, answer, ne_eq, Prod.mk.injEq, not_and_or]
    simp
    omega

/-- E: same answers on all futures of length `≤ r` iff equal, or both `≥ r+1`, or both
`≤ -(r+1)`. -/
theorem sameAnswers_iff (r : ℕ) (Δ Δ' : ℤ) :
    SameAnswers r Δ Δ' ↔
      Δ = Δ' ∨ ((r : ℤ) + 1 ≤ Δ ∧ (r : ℤ) + 1 ≤ Δ') ∨ (Δ ≤ -((r : ℤ) + 1) ∧ Δ' ≤ -((r : ℤ) + 1)) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨hne, hpos, hneg⟩ := hc
    by_cases h1 : |Δ| ≤ r
    · obtain ⟨fut, hl, hd⟩ := distinguish h1 hne
      exact hd (h fut hl)
    by_cases h2 : |Δ'| ≤ r
    · obtain ⟨fut, hl, hd⟩ := distinguish h2 (Ne.symm hne)
      exact hd (h fut hl).symm
    have := h [] (by simp)
    simp only [total, List.map_nil, List.sum_nil, add_zero, answer, Prod.mk.injEq,
      decide_eq_decide] at this
    rw [not_le, lt_abs] at h1 h2
    by_cases hp : (r : ℤ) + 1 ≤ Δ
    · have := hpos hp; omega
    · by_cases hq : Δ ≤ -((r : ℤ) + 1)
      · have := hneg hq; omega
      · omega
  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) fut hl
    · rfl
    all_goals
      have hb := total_bounds fut
      simp only [answer, Prod.mk.injEq, decide_eq_decide]
      constructor <;> constructor <;> intro <;> omega

/-- The canonical representative of a class: clamp to `[-(r+1), r+1]`. -/
def clamp (r : ℕ) (Δ : ℤ) : ℤ := max (-((r : ℤ) + 1)) (min Δ ((r : ℤ) + 1))

/-- E: the equivalence is exactly the kernel of `clamp r`. -/
theorem sameAnswers_iff_clamp (r : ℕ) (Δ Δ' : ℤ) :
    SameAnswers r Δ Δ' ↔ clamp r Δ = clamp r Δ' := by
  rw [sameAnswers_iff, clamp, clamp]
  omega

theorem clamp_mem (r : ℕ) (Δ : ℤ) : clamp r Δ ∈ Finset.Icc (-((r : ℤ) + 1)) ((r : ℤ) + 1) := by
  simp only [clamp, Finset.mem_Icc]; omega

theorem clamp_of_mem (r : ℕ) {m : ℤ} (hm : m ∈ Finset.Icc (-((r : ℤ) + 1)) ((r : ℤ) + 1)) :
    clamp r m = m := by
  simp only [clamp, Finset.mem_Icc] at hm ⊢; omega

/-- E: exactly `2r + 3` classes (the range of `clamp r` is this interval). -/
theorem card_classes (r : ℕ) : (Finset.Icc (-((r : ℤ) + 1)) ((r : ℤ) + 1)).card = 2 * r + 3 := by
  rw [Int.card_Icc]; omega

theorem range_clamp (r : ℕ) :
    Set.range (clamp r) = ↑(Finset.Icc (-((r : ℤ) + 1)) ((r : ℤ) + 1)) := by
  ext m
  constructor
  · rintro ⟨Δ, rfl⟩; exact clamp_mem r Δ
  · intro hm; exact ⟨m, clamp_of_mem r hm⟩

/-- E, unbounded future: distinct values are distinguishable by some finite future. -/
theorem distinguishable_of_ne {Δ Δ' : ℤ} (hne : Δ ≠ Δ') :
    ∃ fut : List Bool, answer (Δ + total fut) ≠ answer (Δ' + total fut) := by
  obtain ⟨fut, -, hd⟩ := distinguish (r := Δ.natAbs) (by simp) hne
  exact ⟨fut, hd⟩

/-- Example: with one future report, 2 and 3 are indistinguishable (both `≥ 2`). -/
example : SameAnswers 1 2 3 := (sameAnswers_iff 1 2 3).2 (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))

/-- Example: with one future report, 1 and 2 are distinguishable (report `-1` ties 1). -/
example : ¬ SameAnswers 1 1 2 := by
  rw [sameAnswers_iff]; norm_num

/-- Boundary: with no future report (`r = 0`) there are exactly 3 classes `<0, =0, >0`. -/
example : (Finset.Icc (-((0 : ℕ) : ℤ) - 1) ((0 : ℕ) + 1)).card = 3 := by decide

end WithdrawalRecords.Ties
