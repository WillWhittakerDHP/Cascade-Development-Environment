import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When two bundles of affine branches can replace one another

The branches of a bundle join one value `v` to fixed references `e i` by conductances `g i`, so together they draw
`∑ i, g i * (v - e i)`.  Two bundles draw the same at every value exactly when their total conductances agree and the
sums `∑ i, g i * e i` do; two values are enough to see it (`draw_eq_iff`).  The flow in one branch is not determined
(`branch_flow_not_determined`).

A bundle is driven from `x` through a conductance `a`.  `Bundle` keeps `a`, the total conductance `G`, the driving one
included, and the sum `W`.  The flows balance at the value `(a x + W) / G` (`balance_iff`).

* Two such bundles have the same value at every drive exactly when their data are proportional
  (`value_eq_iff`, `exists_scale_iff`).
* They need not then have the same value once one further branch is connected to both
  (`same_values_differ_when_connected`).  If they have, for one further branch of nonzero conductance, and `a ≠ 0`,
  their data are equal (`eq_of_value_eq_of_connect`).  So the values at all drives, before and after one known
  connection, determine `a`, `G` and `W`, and with them the values after every further connection.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

theorem draw_eq (g e : ι → K) (v : K) : ∑ i, g i * (v - e i) = (∑ i, g i) * v - ∑ i, g i * e i := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem draw_eq_iff {g e : ι → K} {h f : κ → K} {v w : K} (hvw : v ≠ w) :
    (∑ i, g i * (v - e i) = ∑ j, h j * (v - f j) ∧ ∑ i, g i * (w - e i) = ∑ j, h j * (w - f j)) ↔
      ∑ i, g i = ∑ j, h j ∧ ∑ i, g i * e i = ∑ j, h j * f j := by
  simp only [draw_eq]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => by simp only [h1, h2, and_self]⟩
  have hG : ∑ i, g i = ∑ j, h j := mul_right_cancel₀ (sub_ne_zero.2 hvw) (by linear_combination h1 - h2)
  exact ⟨hG, by rw [hG] at h1; linear_combination -h1⟩

theorem branch_flow_not_determined [LinearOrder K] [IsStrictOrderedRing K] {v e : K} (hv : v ≠ e) :
    ∃ g h : Fin 2 → K, (∀ i, 0 < g i ∧ 0 < h i) ∧
      (∀ w, ∑ i, g i * (w - e) = ∑ i, h i * (w - e)) ∧ g 0 * (v - e) ≠ h 0 * (v - e) := by
  refine ⟨![1, 2], ![2, 1], ?_, fun w => ?_, fun H => ?_⟩
  · simp [Fin.forall_fin_two]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have := mul_right_cancel₀ (sub_ne_zero.2 hv) H
    simp at this

/-- A bundle driven through the conductance `a`: its total conductance `G`, which includes `a`, and the sum `W` of
conductance times reference over the branches other than the driven one. -/
@[ext] structure Bundle (K : Type*) where
  a : K
  G : K
  W : K

namespace Bundle

/-- The value at which the flows balance when the drive is `x`, if `G ≠ 0`. -/
def value (s : Bundle K) (x : K) : K := (s.a * x + s.W) / s.G

/-- A further branch of conductance `c` to the reference `e`. -/
def connect (s : Bundle K) (c e : K) : Bundle K := ⟨s.a, s.G + c, s.W + c * e⟩

theorem balance_iff {a x v : K} {g e : ι → K} (h : a + ∑ i, g i ≠ 0) :
    a * (v - x) + ∑ i, g i * (v - e i) = 0 ↔ v = value ⟨a, a + ∑ i, g i, ∑ i, g i * e i⟩ x := by
  rw [draw_eq, value, eq_div_iff h]
  constructor <;> intro h <;> linear_combination h

variable {s t : Bundle K} {c e : K}

theorem value_eq_iff (hs : s.G ≠ 0) (ht : t.G ≠ 0) :
    (∀ x, s.value x = t.value x) ↔ s.a * t.G = t.a * s.G ∧ s.W * t.G = t.W * s.G := by
  simp only [value, div_eq_div_iff hs ht]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ x => by linear_combination x * h1 + h2⟩
  have h0 := h 0
  have h1 := h 1
  exact ⟨by linear_combination h1 - h0, by linear_combination h0⟩

theorem exists_scale_iff (hs : s.G ≠ 0) (ht : t.G ≠ 0) :
    (∀ x, s.value x = t.value x) ↔ ∃ r ≠ 0, t = ⟨r * s.a, r * s.G, r * s.W⟩ := by
  rw [value_eq_iff hs ht]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨t.G / s.G, div_ne_zero ht hs, Bundle.ext ?_ (div_mul_cancel₀ _ hs).symm ?_⟩
    · exact ((div_mul_eq_mul_div ..).trans ((div_eq_iff hs).2 (by linear_combination h1))).symm
    · exact ((div_mul_eq_mul_div ..).trans ((div_eq_iff hs).2 (by linear_combination h2))).symm
  · rintro ⟨r, -, rfl⟩
    constructor <;> ring

theorem eq_of_value_eq_of_connect (ha : s.a ≠ 0) (hc : c ≠ 0) (hs : s.G ≠ 0) (ht : t.G ≠ 0) (hs' : s.G + c ≠ 0)
    (ht' : t.G + c ≠ 0) (h : ∀ x, s.value x = t.value x)
    (h' : ∀ x, (s.connect c e).value x = (t.connect c e).value x) : s = t := by
  obtain ⟨h1, h2⟩ := (value_eq_iff hs ht).1 h
  obtain ⟨h3, -⟩ := (value_eq_iff (s := s.connect c e) (t := t.connect c e) hs' ht').1 h'
  simp only [connect] at h3
  have e1 : s.a = t.a := mul_right_cancel₀ hc (by linear_combination h3 - h1)
  have e2 : s.G = t.G := mul_left_cancel₀ ha (by rw [← e1] at h1; exact h1.symm)
  exact Bundle.ext e1 e2 (mul_right_cancel₀ ht (by rw [h2, e2]))

theorem same_values_differ_when_connected [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ s t : Bundle K, 0 < s.a ∧ s.a < s.G ∧ 0 < t.a ∧ t.a < t.G ∧ (∀ x, s.value x = t.value x) ∧
      ∀ x ≠ 0, (s.connect 1 0).value x ≠ (t.connect 1 0).value x := by
  refine ⟨⟨1, 2, 0⟩, ⟨2, 4, 0⟩, by norm_num, by norm_num, by norm_num, by norm_num, fun x => ?_, fun x hx h => hx ?_⟩
  · simp only [value]
    ring
  · simp only [value, connect] at h
    norm_num at h
    linarith

end Bundle

end Cascade.Assembly.Ports
