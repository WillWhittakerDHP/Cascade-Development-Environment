import Cascade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ASIInterp.ThermalR

/-!
# ASIInterp.LinkR — the real thermal interface against Cascade's `SeriesDivider`

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Uses Cascade (read-only) at `K = ℝ`; no Cascade file is modified.

Cascade's `SeriesDivider.interfaceValue g1 v0 v1 g0 = lineMap v0 v1 (g1/(g1 + g0)) = v0 + (v1 − v0)·g1/(g1 + g0)`
(`SeriesDivider.interfaceValue_eq`) is the interface
value of a two-element series with end values `v0 < v1`.  Here the **shared assignment of a formed
organized present** is identified with it:

* `sigma_eq_interfaceValue`: for any formed present of `ThermalR.spec` with member 2 absent,
  `σ = interfaceValue c₀ e x c₁` (hot end `x`, far end `e`, conductances `c₀, c₁`).
* `sigma_eq_pooled`: with member 2 present, far ends `e = 0` for members 1 and 2,
  `σ = interfaceValue c₀ 0 x (c₁ + c₂)` — the parallel members pool their conductances.
* `admission_strictly_lowers`: for positive hot end and conductances, admitting member 2 *strictly*
  lowers the interface value; this is the Cascade-vocabulary form of the (non-strict, hypothesis-light)
  `ThermalR.thermal_event_monotone`, obtained from `SeriesDivider.interfaceValue_strictAnti`.

Cascade 3.0.0 transport (V3Migration01): V2's core-field `interfaceValue` is V3's
`interfaceValueGeneral` (by `rfl`); over the mathlib field `ℝ` it equals V3's native `interfaceValue`
(`interfaceValue_eq_interfaceValueGeneral`), which is the form used here because V3's
`interfaceValue_strictAnti` is stated for it.

The identification is of *a formed present's shared assignment* with a Cascade quantity; it is a
correspondence statement for this interpretation, not a claim that Cascade's `SeriesDivider` is the
thermal law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalR

open ASIMath Cascade.SeriesDivider

noncomputable section

/-- A formed present with member 2 absent has `σ = interfaceValue`. -/
theorem sigma_eq_interfaceValue (dat : Fin 3 → ℝ × ℝ) (x σ : ℝ) (f : Fin 3 → ℝ)
    (hv : (spec.pres false dat x σ f).Valid) :
    σ = interfaceValue (dat 0).1 (dat 1).2 x (dat 1).1 := by
  rw [Opt3Spec.valid_false_iff] at hv
  obtain ⟨⟨g0, _, _, h0⟩, ⟨g1, _, h1⟩, hb⟩ := hv
  simp at h0 h1
  rw [h0, h1] at hb
  rw [interfaceValue_eq]
  have hne : (dat 0).1 + (dat 1).1 ≠ 0 := by linarith
  field_simp
  linarith

/-- A formed present with member 2 present and far ends `0` has the pooled interface value. -/
theorem sigma_eq_pooled (dat : Fin 3 → ℝ × ℝ) (x σ : ℝ) (f : Fin 3 → ℝ)
    (e1 : (dat 1).2 = 0) (e2 : (dat 2).2 = 0)
    (hv : (spec.pres true dat x σ f).Valid) :
    σ = interfaceValue (dat 0).1 0 x ((dat 1).1 + (dat 2).1) := by
  rw [Opt3Spec.valid_true_iff] at hv
  obtain ⟨⟨g0, _, _, h0⟩, ⟨g1, _, h1⟩, ⟨g2, _, h2⟩, hb⟩ := hv
  simp at h0 h1 h2
  rw [h0, h1, h2] at hb
  rw [e1] at hb
  rw [e2] at hb
  rw [interfaceValue_eq]
  have hne : (dat 0).1 + ((dat 1).1 + (dat 2).1) ≠ 0 := by linarith
  field_simp
  linarith

/-- **Admission strictly lowers the interface value** (Cascade vocabulary), for a positive hot end:
the pooled lower conductance `c₁ + c₂` exceeds `c₁`. -/
theorem admission_strictly_lowers {c0 c1 c2 x : ℝ} (hx : 0 < x) (h0 : 0 < c0) (h1 : 0 < c1)
    (h2 : 0 < c2) :
    interfaceValue c0 0 x (c1 + c2) < interfaceValue c0 0 x c1 :=
  interfaceValue_strictAnti hx h0 h1 (show (0:ℝ) < c1 + c2 by linarith) (by linarith)

/-- The families: `seg1 t` has `σ = interfaceValue 1 0 (4 + t²) 1`; `seg2 t` the pooled value. -/
theorem seg1_sigma_cascade (t : ℝ) : (seg1 t).σ = interfaceValue 1 0 (4 + t ^ 2) 1 := by
  have := sigma_eq_interfaceValue dat1 (4 + t ^ 2) ((4 + t ^ 2) / 2) (f1 t) (seg1_valid t)
  simpa [seg1, seg2, Opt3Spec.pres, dat1] using this

theorem seg2_sigma_cascade (t : ℝ) : (seg2 t).σ = interfaceValue 1 0 (4 + t ^ 2) (1 + 1) := by
  have := sigma_eq_pooled dat1 (4 + t ^ 2) ((4 + t ^ 2) / 3) (f2 t) rfl rfl (seg2_valid t)
  simpa [seg1, seg2, Opt3Spec.pres, dat1] using this

end

end ASIInterp.ThermalR
