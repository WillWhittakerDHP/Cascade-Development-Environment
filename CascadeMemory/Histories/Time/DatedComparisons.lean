import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# What a crossing or a comparison of two dates leaves open

Entering a condition that some value meets and some fails settles that it lasts for `k` occasions only for `k ≤ 1`
(`entered_settles_holds_iff`).  Two dated values leave the rate of change at any date open: some polynomial takes them
and has any given rate there (`exists_polynomial_rate`).  Where every value has a greater one, two dated values that do
not fall settle that the course between them never falls exactly when no date lies between
(`two_dates_settle_trend_iff`).  If `A` and `B` hold the grades possible at the earlier and at the later date, a law
that the later grade is not below the earlier one settles a strict rise exactly when `A` and `B` share no grade
(`strict_rise_of_law_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

theorem entered_settles_holds_iff {V : Type*} {P : V → Prop} (hP : ∃ v, P v) (hP' : ∃ v, ¬ P v) (i k : ℕ) :
    (∀ x : ℕ → V, ¬ P (x i) → P (x (i + 1)) → ∀ j < k, P (x (i + 1 + j))) ↔ k ≤ 1 := by
  obtain ⟨v, hv⟩ := hP
  obtain ⟨u, hu⟩ := hP'
  refine ⟨fun H => ?_, fun hk x _ h j hj => by obtain rfl : j = 0 := by omega
                                               exact h⟩
  by_contra! hk
  have := H (fun t => if t = i + 1 then v else u) (by simpa using hu) (by simpa using hv) 1 hk
  exact hu (by simpa using this)

theorem exists_polynomial_rate {K : Type*} [Field K] [CharZero K] {a b : K} (hab : a ≠ b) (v w t c : K) :
    ∃ p : Polynomial K, p.eval a = v ∧ p.eval b = w ∧ p.derivative.eval t = c := by
  open Polynomial in
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  let L : K[X] := C v + C ((w - v) / (b - a)) * (X - C a)
  obtain ⟨q, ha, hb, hq⟩ : ∃ q : K[X], q.eval a = 0 ∧ q.eval b = 0 ∧ q.derivative.eval t ≠ 0 := by
    by_cases h : t - a + (t - b) = 0
    · refine ⟨(X - C a) * (X - C b) * (X - C t), by simp, by simp, ?_⟩
      have h1 : t - a ≠ 0 := fun e => hab (by linear_combination h - 2 * e)
      have h2 : t - b ≠ 0 := fun e => hab (by linear_combination 2 * e - h)
      simpa [derivative_mul] using ⟨h1, h2⟩
    · refine ⟨(X - C a) * (X - C b), by simp, by simp, ?_⟩
      simpa [derivative_mul, add_comm] using h
  refine ⟨L + C ((c - L.derivative.eval t) / q.derivative.eval t) * q, by simp [L, ha], ?_, ?_⟩
  · simp [L, hb, hba]
  · simp [hq]

theorem two_dates_settle_trend_iff {T V : Type*} [LinearOrder T] [LinearOrder V] [NoMaxOrder V] {a b : T} {v w : V}
    (hab : a < b) (hvw : v ≤ w) :
    (∀ x : T → V, x a = v → x b = w → MonotoneOn x (Icc a b)) ↔ Ioo a b = ∅ := by
  classical
  constructor
  · rw [eq_empty_iff_forall_notMem]
    rintro H m ⟨ham, hmb⟩
    obtain ⟨z, hz⟩ := exists_gt w
    have := H (fun t => if t = m then z else if t = a then v else w) (by simp [ham.ne]) (by simp [hmb.ne', hab.ne'])
      ⟨ham.le, hmb.le⟩ ⟨hab.le, le_rfl⟩ hmb.le
    simp [hmb.ne', hab.ne'] at this
    exact this.not_gt hz
  · intro h x ha hb s hs t ht hst
    have key : ∀ u ∈ Icc a b, u = a ∨ u = b := fun u hu => by
      by_contra! hn
      exact h.subset ⟨hu.1.lt_of_ne hn.1.symm, hu.2.lt_of_ne hn.2⟩
    rcases key s hs with rfl | rfl <;> rcases key t ht with rfl | rfl
    exacts [le_rfl, by rwa [ha, hb], absurd hst hab.not_ge, le_rfl]

theorem strict_rise_of_law_iff {V : Type*} [PartialOrder V] {A B : Set V} :
    (∀ p ∈ A ×ˢ B, p.1 ≤ p.2 → p.1 < p.2) ↔ Disjoint A B := by
  rw [disjoint_left]
  exact ⟨fun H v hA hB => lt_irrefl v (H (v, v) ⟨hA, hB⟩ le_rfl),
    fun H p hp hle => hle.lt_of_ne fun e => H hp.1 (e ▸ hp.2)⟩

end Cascade.Histories.Time
