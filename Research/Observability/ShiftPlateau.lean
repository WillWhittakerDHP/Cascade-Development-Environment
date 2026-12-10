import Mathlib

/-!
# A plateau of the compatible initial set can end after any number of readings

Card dfq72kq3 (B3-A06).  On rational `(k+1)`-tuples take the left shift with zero fill, read the first
coordinate, and admit two initial states: `0` and the last basis vector.  Along the all-zero record
both are compatible for the first `k` readings; reading `k` (the `(k+1)`st) separates them.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.ShiftPlateau

/-- States: rational `(k+1)`-tuples. -/
abbrev State (k : ℕ) := Fin (k + 1) → ℚ

/-- Left shift with zero fill. -/
def shift (k : ℕ) (x : State k) : State k := fun i =>
  if h : i.val + 1 < k + 1 then x ⟨i.val + 1, h⟩ else 0

/-- The reading: the first coordinate. -/
def obs (k : ℕ) (x : State k) : ℚ := x 0

/-- The reading at time `n` from initial state `x`. -/
def reading (k : ℕ) (n : ℕ) (x : State k) : ℚ := obs k ((shift k)^[n] x)

/-- The last basis vector. -/
def lastBasis (k : ℕ) : State k := Pi.single (Fin.last k) 1

theorem iterate_shift_apply (k n : ℕ) (x : State k) (i : Fin (k + 1)) :
    ((shift k)^[n] x) i = if h : i.val + n < k + 1 then x ⟨i.val + n, h⟩ else 0 := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    rw [dif_pos i.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [shift, ih, Fin.val_mk]
    split_ifs <;> first
      | (exfalso; omega)
      | rfl
      | exact congrArg x (Fin.ext (by simp; omega))

theorem reading_eq (k n : ℕ) (x : State k) :
    reading k n x = if h : n < k + 1 then x ⟨n, h⟩ else 0 := by
  simp [reading, obs, iterate_shift_apply]

/-- **The plateau and its end.**  The zero state and the last basis vector give the same first `k`
readings (times `0, …, k-1`), and the reading at time `k` distinguishes them. -/
theorem plateau_then_split (k : ℕ) :
    (∀ n < k, reading k n 0 = reading k n (lastBasis k)) ∧
      reading k k 0 ≠ reading k k (lastBasis k) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [reading_eq, reading_eq, dif_pos (by omega), dif_pos (by omega)]
    have : (⟨n, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
      intro h; rw [Fin.ext_iff] at h; simp at h; omega
    simp [lastBasis, Pi.single_apply, this]
  · rw [reading_eq, reading_eq, dif_pos (by omega), dif_pos (by omega)]
    have : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    simp [lastBasis, this]

/-- Initial states compatible with a record `r` on its first `m` readings. -/
def compatible (k : ℕ) (P : Set (State k)) (r : ℕ → ℚ) (m : ℕ) : Set (State k) :=
  {x | x ∈ P ∧ ∀ n < m, reading k n x = r n}

/-- The admitted pair. -/
def pair (k : ℕ) : Set (State k) := {0, lastBasis k}

/-- **Compatible-set form.**  Along the all-zero record, the compatible set of initial states is the
whole admitted pair after each of the first `k` readings, and shrinks to `{0}` at reading `k+1`. -/
theorem compatible_plateau (k : ℕ) :
    (∀ m ≤ k, compatible k (pair k) (fun _ => 0) m = pair k) ∧
      compatible k (pair k) (fun _ => 0) (k + 1) = {0} := by
  have hz : ∀ n, reading k n (0 : State k) = 0 := fun n => by
    rw [reading_eq]; split_ifs <;> rfl
  have hl : ∀ n < k, reading k n (lastBasis k) = 0 := fun n hn => by
    rw [← (plateau_then_split k).1 n hn, hz]
  refine ⟨fun m hm => ?_, ?_⟩
  · ext x
    simp only [compatible, pair, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun n _ => hz n⟩
      · exact ⟨Or.inr rfl, fun n hn => hl n (by omega)⟩
  · ext x
    simp only [compatible, pair, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exfalso
        have := (plateau_then_split k).2
        rw [hz, h k (by omega)] at this
        exact this rfl
    · rintro rfl
      exact ⟨Or.inl rfl, fun n _ => hz n⟩

/-- The two admitted states are distinct, so the plateau is a genuine two-element set. -/
theorem pair_distinct (k : ℕ) : (0 : State k) ≠ lastBasis k := by
  intro h
  have := congrFun h (Fin.last k)
  simp [lastBasis] at this

end RR18.ShiftPlateau
