import CascadeMemory.Observation.Calibration.CarryOver
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Errors of a reference

* The difference of two corrected readings is the difference of the instruments' changes, whatever the reference and the
  subject (`corrected_xor_corrected`).
* In the model of `Support.Additivity`, where at most `k` units are faulty, let the reference supply the ground "my
  value is `false`" and each instrument the ground "I did not change".  However many instruments agree (at least one),
  their answer is established only for `k = 0` (`agreement_established_iff`); with the reference warranted it is
  established iff `k` is less than their number (`agreement_established_given_reference_iff`).
* Along a chain of calibrations, step `k` reads reference `k` with error `a k` and reference `k + 1` with error `b k`,
  and corrects the second reading by the first and the value `c k` already certified.  The error of the certified value
  is that of the first one plus the sum of the differences `b k - a k` (`chain_error`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration.CarryOver

namespace Mutual

theorem corrected_xor_corrected (z x a₁ b₁ a₂ b₂ : Bool) :
    (corrected z x a₁ b₁ ^^ corrected z x a₂ b₂) = ((a₁ ^^ b₁) ^^ (a₂ ^^ b₂)) := by
  revert z x a₁ b₁ a₂ b₂; decide

open Support.Additivity

variable {ι : Type*}

/-- What the units supply about `(z, x)`, reference and subject, given corrected readings `t`: the reference (`none`)
that `z = false`, instrument `i` that `t i` is the corrected reading of an unchanged instrument. -/
def ground (t : ι → Bool) : Option ι → Set (Bool × Bool)
  | none => {m | m.1 = false}
  | some i => {m | corrected m.1 m.2 false false = t i}

theorem mem_ground_some (z x : Bool) (a b : ι → Bool) (i : ι) :
    (z, x) ∈ ground (fun i => corrected z x (a i) (b i)) (some i) ↔ a i = b i := by
  simp only [ground, Set.mem_setOf_eq, corrected_eq]
  generalize a i = a, b i = b
  revert z x a b; decide

variable [Fintype ι] (v : Bool) (k : ℕ)

theorem agreement_established_iff [Nonempty ι] :
    Established (ground fun _ : ι => v) id {m | m.2 = v} k Finset.univ ↔ k = 0 := by
  constructor
  · refine fun h => by_contra fun hk => ?_
    have := h (true, !v) {none} trivial ⟨by simpa using Nat.one_le_iff_ne_zero.2 hk, ?_⟩
    · simp at this
    · rintro (_ | i) - hi
      · simp at hi
      · simp [ground, corrected]
  · rintro rfl ⟨z, x⟩ F - ⟨hF, h⟩
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hF)
    have h0 : z = false := h none (Finset.mem_univ _) (Finset.notMem_empty _)
    have h1 := h (some (Classical.arbitrary ι)) (Finset.mem_univ _) (Finset.notMem_empty _)
    simpa [ground, corrected, h0] using h1

theorem agreement_established_given_reference_iff :
    Established (ground fun _ : ι => v) id {m | m.2 = v} k Finset.univ (fun m _ => m.1 = false) ↔
      k < Fintype.card ι := by
  constructor
  · refine fun h => not_le.1 fun hk => ?_
    have := h (false, !v) (Finset.univ.map .some) rfl ⟨by simpa using hk, ?_⟩
    · simp at this
    · rintro (_ | i) - hi
      · rfl
      · simp at hi
  · rintro hk ⟨z, x⟩ F (rfl : z = false) ⟨hF, h⟩
    obtain ⟨i, hi⟩ : ∃ i, some i ∉ F := by
      by_contra! hn
      have := Finset.card_le_card (s := Finset.univ.map .some) (t := F) (by intro u; simp; rintro i rfl; exact hn i)
      simp at this; omega
    simpa [ground, corrected] using h (some i) (Finset.mem_univ _) hi

end Mutual

theorem chain_error {G : Type*} [AddCommGroup G] {r c a b : ℕ → G}
    (h : ∀ k, c (k + 1) = (r (k + 1) + b k) - (r k + a k) + c k) (n : ℕ) :
    c n - r n = c 0 - r 0 + ∑ k ∈ Finset.range n, (b k - a k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, h]; abel

end Cascade.Observation.Calibration.CarryOver
