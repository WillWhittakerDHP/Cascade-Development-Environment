import Mathlib

/-!
# B067 Part 4 — position weights

Reports `R`, histories `H`, a violation indicator `v : R → H → ℤ` (values `0`/`1` where
assumed) and position weights `w : R → ℕ → ℤ`. The cost of a delivery order `x₀, x₁, …` at `h` is
`Σᵢ w xᵢ i * v xᵢ h`.

* `swap_invariant_iff`: swapping neighbours `r, s` at positions `i, i+1` leaves the cost of every
  history unchanged iff `(w r (i+1) - w r i) * v r = (w s (i+1) - w s i) * v s` as functions.
* `swap_invariant_flat`: if the indicators are `0/1`, differ somewhere and each takes the value `1`
  somewhere, swap invariance at `i` forces both weights to be flat at `i`
  (`w r (i+1) = w r i`, `w s (i+1) = w s i`), so the common function vanishes; and conversely.
-/

namespace B067.PositionWeights

variable {R H : Type*} (w : R → ℕ → ℤ) (v : R → H → ℤ)

/-- Cost of a list read from position `n`. -/
def costFrom (h : H) : ℕ → List R → ℤ
  | _, [] => 0
  | n, x :: xs => w x n * v x h + costFrom h (n + 1) xs

/-- Cost of a delivery order. -/
def cost (h : H) (xs : List R) : ℤ := costFrom w v h 0 xs

lemma costFrom_append (h : H) (n : ℕ) (pre ys : List R) :
    costFrom w v h n (pre ++ ys) = costFrom w v h n pre + costFrom w v h (n + pre.length) ys := by
  induction pre generalizing n with
  | nil => simp [costFrom]
  | cons x xs ih =>
    simp only [List.cons_append, costFrom, ih, List.length_cons]
    rw [show n + 1 + xs.length = n + (xs.length + 1) by omega]
    ring

/-- **Swap of neighbours.** -/
theorem swap_invariant_iff (pre post : List R) (r s : R) :
    (∀ h, cost w v h (pre ++ r :: s :: post) = cost w v h (pre ++ s :: r :: post)) ↔
      ∀ h, (w r (pre.length + 1) - w r pre.length) * v r h =
        (w s (pre.length + 1) - w s pre.length) * v s h := by
  refine forall_congr' fun h => ?_
  simp only [cost, costFrom_append, costFrom, zero_add]
  constructor <;> intro e <;> linarith

/-- **Flat weights.** With `0/1` indicators that differ somewhere and each take the value `1`
somewhere, swap invariance at `i = pre.length` holds iff both weights are flat at `i`. -/
theorem swap_invariant_flat (pre post : List R) (r s : R)
    (hv : ∀ x h, v x h = 0 ∨ v x h = 1) (hdiff : ∃ h, v r h ≠ v s h)
    (hr : ∃ h, v r h = 1) (hs : ∃ h, v s h = 1) :
    (∀ h, cost w v h (pre ++ r :: s :: post) = cost w v h (pre ++ s :: r :: post)) ↔
      (w r (pre.length + 1) = w r pre.length ∧ w s (pre.length + 1) = w s pre.length) := by
  rw [swap_invariant_iff]
  set i := pre.length
  constructor
  · intro hc
    obtain ⟨h0, hne⟩ := hdiff
    rcases hv r h0 with e1 | e1 <;> rcases hv s h0 with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · -- v r h0 = 0, v s h0 = 1: the `s` increment vanishes
      have hb := hc h0
      rw [e1, e2] at hb
      obtain ⟨h1, e3⟩ := hr
      have ha := hc h1
      rw [e3] at ha
      rcases hv s h1 with e4 | e4 <;> rw [e4] at ha <;> constructor <;> linarith
    · -- v r h0 = 1, v s h0 = 0: the `r` increment vanishes
      have ha := hc h0
      rw [e1, e2] at ha
      obtain ⟨h1, e3⟩ := hs
      have hb := hc h1
      rw [e3] at hb
      rcases hv r h1 with e4 | e4 <;> rw [e4] at hb <;> constructor <;> linarith
    · exact absurd (e1.trans e2.symm) hne
  · rintro ⟨e1, e2⟩ h
    rw [e1, e2]; ring

/-- A boundary case: if `v r = v s`, swap invariance is equality of the two increments wherever
the common indicator is nonzero, and need not force flat weights. Example: `R = Bool`,
`H = Unit`, `v ≡ 1`, `w x i = i`: every swap is invariant, yet no weight is flat. -/
theorem swap_invariant_equal_indicators :
    (∀ (pre post : List Bool) (r s : Bool) (h : Unit),
      cost (fun _ i => (i : ℤ)) (fun _ _ => (1 : ℤ)) h (pre ++ r :: s :: post) =
        cost (fun _ i => (i : ℤ)) (fun _ _ => (1 : ℤ)) h (pre ++ s :: r :: post)) ∧
      ∀ i : ℕ, ((i + 1 : ℕ) : ℤ) ≠ (i : ℤ) := by
  refine ⟨fun pre post r s h => ?_, fun i => by push_cast; omega⟩
  have := (swap_invariant_iff (fun (_ : Bool) (i : ℕ) => (i : ℤ)) (fun (_ : Bool) (_ : Unit) => (1 : ℤ))
    pre post r s).2 (fun _ => rfl)
  exact this h

end B067.PositionWeights
