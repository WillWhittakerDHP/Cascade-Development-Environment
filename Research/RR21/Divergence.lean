import Mathlib

/-! RR-21: which linear questions about edge drops are determined by potential readings at a set
of measured nodes.

A finite oriented graph: nodes `V`, edges `E`, `head tail : E → V`. A potential `φ : V → ℝ` gives
the drop `φ (head e) - φ (tail e)` on each edge. A linear question with coefficients `c : E → ℝ`
asks for `Σ_e c e * drop e`. Its divergence at `v` is `Σ_e c e * ([head e = v] - [tail e = v])`.

`determined_iff_div`: the question has one value on all potentials agreeing on `S` exactly when its
divergence vanishes at every node outside `S`. No connectedness, sign or nonemptiness is used. -/

namespace RR21

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The value of the linear edge question `c` at potential `φ`. -/
def val (head tail : E → V) (c : E → ℝ) (φ : V → ℝ) : ℝ :=
  ∑ e, c e * (φ (head e) - φ (tail e))

/-- The divergence of `c` at node `v`. -/
def div (head tail : E → V) (c : E → ℝ) (v : V) : ℝ :=
  ∑ e, c e * ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0))

/-- Summation by parts: the question reads the potential through its divergence. -/
theorem val_eq_sum_div (head tail : E → V) (c : E → ℝ) (φ : V → ℝ) :
    val head tail c φ = ∑ v, div head tail c v * φ v := by
  unfold val div
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mul_sub, sub_mul, mul_assoc, Finset.sum_sub_distrib]
  simp [ite_mul]

theorem val_sub (head tail : E → V) (c : E → ℝ) (φ ψ : V → ℝ) :
    val head tail c φ - val head tail c ψ = ∑ v, div head tail c v * (φ v - ψ v) := by
  rw [val_eq_sum_div, val_eq_sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ => by ring)

/-- **Determination by readings at `S`.** -/
theorem determined_iff_div (head tail : E → V) (c : E → ℝ) (S : Set V) :
    (∀ φ ψ : V → ℝ, (∀ v ∈ S, φ v = ψ v) → val head tail c φ = val head tail c ψ) ↔
      ∀ v ∉ S, div head tail c v = 0 := by
  constructor
  · intro h v hv
    have key := h (fun w => if w = v then 1 else 0) (fun _ => 0)
      (fun w hw => by
        have : w ≠ v := fun h' => hv (h' ▸ hw)
        simp [this])
    have := val_sub head tail c (fun w => if w = v then 1 else 0) (fun _ => 0)
    rw [key, sub_self] at this
    simpa [Finset.sum_ite_eq'] using this.symm
  · intro h φ ψ hS
    have hz : ∑ v, div head tail c v * (φ v - ψ v) = 0 := by
      refine Finset.sum_eq_zero (fun v _ => ?_)
      by_cases hv : v ∈ S
      · simp [hS v hv]
      · simp [h v hv]
    have := val_sub head tail c φ ψ
    rw [hz] at this
    exact sub_eq_zero.mp this

/-- On a series path of `n + 1` segments (nodes `0..n+1`, segment `e` from node `e` to node
`e + 1`), the divergence at the inner node `i + 1` is `c i - c (i + 1)`. So it vanishes exactly
when the two segments meeting there carry the same coefficient: with the path's ends measured, a
linear question is determined by the readings iff its coefficients are constant on each block
between consecutive measured nodes. -/
theorem path_div_inner (n : ℕ) (c : Fin (n + 1) → ℝ) (i : Fin n) :
    div (fun e : Fin (n + 1) => (e.succ : Fin (n + 2))) (fun e => e.castSucc) c i.succ.castSucc
      = c i.castSucc - c i.succ := by
  have h1 : ∀ e : Fin (n + 1), (e.succ = i.succ.castSucc ↔ e = i.castSucc) := by
    intro e; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  have h2 : ∀ e : Fin (n + 1), (e.castSucc = i.succ.castSucc ↔ e = i.succ) := by
    intro e; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  unfold div
  simp only [h1, h2, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end RR21
