import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import ASIInterp.ThermalR
import ASIMath.PresentConfig

/-!
# ASIInterp.ThermalFormation — the thermal series interface through formation-derived configurations

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-12 construction.  Real numbers (Mathlib, pinned `v4.35.0`) via `ASIInterp.ThermalR`.

## What this file does

`ASIInterp.ThermalR` interprets a series heat interface (two paths meeting at an interface whose
temperature is the shared assignment; the balance is that the flows into the interface sum to zero) as
an instance of `ASIMath.OWhole`.  `ASIMath.PresentConfig` supplies *formation-derived configurations*
`FConfig x G` — the borne conditions for which some shared assignment and responses form a present — so
that compatibility is **derived from the members' laws and the balance** rather than supplied separately (the laws, balance and reference are themselves supplied; formation adds the existence of a balanced response at the reference).  This
file computes that derived compatibility for the actual thermal interpretation, with organization
`false` (path 2 absent):

* `thermal_formed_iff` — a borne condition `(d₀, d₁)` is formed at hot-end reference `x` **iff** each
  member's own premises hold (`0 < gᵢ`, `0 ≤` far end, and `0 ≤ x` for the hot path).  The derived
  compatibility is therefore a *box* over the members (given `x`): no cross-member constraint beyond
  the balance's solvability, which holds because the conductances are positive.
* `thermal_completion_unique` — the shared assignment (interface temperature) is **uniquely determined**
  by the borne condition and `x`: there is no coordination problem and no multiple realization of the
  interface temperature.  (Here it follows from the supplied member laws and balance via formation.)
* `thermal_sigma_not_member_function` — contrast with a *coupled* whole
  (`ASIMath.CoupledFormation.valid_sigma_eq`), where the shared assignment is the pair of member
  readouts and so is fixed by the members' own states.  In the thermal interface the shared assignment
  is **not** a function of one member's datum and the reference: it is fixed only by the *joint* borne
  condition through the balance.  Only this contrast is proved: each slot of the coupled shared assignment is fixed by one member's own readout, whereas this scalar depends on the other member's datum too (the theorem excludes dependence on member 0's datum and the reference alone; it does not by itself classify all shared assignments into two kinds): readout-forced
  and balance-determined.

## Qualifications

Everything physical is the supplied toy premise of `ASIInterp.ThermalR` (quasi-static balance, no heat
capacity, no actual-house warrant).  Nothing here is temporal: a formed present is an instant-level
condition.  The result about the box is about *this* whole's laws; it is not a claim that thermal
compatibility is generally a box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.ThermalR

open ASIMath ASIMath.Move ASIMath.Opt3Spec

/-- The two-path organization (member 2 absent) of the thermal specification. -/
abbrev thG : Bool := false

private theorem laws_false_iff (x : ℝ) (σ : ℝ) (a : Asg spec.whole.St (spec.whole.mem false))
    (r : ∀ b, spec.whole.mem false b → spec.whole.V b) :
    OPres.Valid (W := spec.whole) ⟨false, x, a, σ, r⟩ ↔
      (0 < (a 0 (Or.inl fin3_ne_02)).1 ∧ 0 ≤ (a 0 (Or.inl fin3_ne_02)).2 ∧
        0 ≤ x ∧ r 0 (Or.inl fin3_ne_02) = (a 0 (Or.inl fin3_ne_02)).1 * (x - σ)) ∧
      (0 < (a 1 (Or.inl fin3_ne_12)).1 ∧ 0 ≤ (a 1 (Or.inl fin3_ne_12)).2 ∧
        r 1 (Or.inl fin3_ne_12) = (a 1 (Or.inl fin3_ne_12)).1 * ((a 1 (Or.inl fin3_ne_12)).2 - σ)) ∧
      r 0 (Or.inl fin3_ne_02) + r 1 (Or.inl fin3_ne_12) = 0 := by
  rw [Opt3Spec.valid_false_iff' spec x σ a r]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  simp only [spec, if_true, h1, if_false]

/-- **Formation at the thermal interface** (organization with path 2 absent): a borne
condition is formed at reference `x` iff each member's own premises hold (existence of a balanced response under the
supplied laws).  A box over the members; not an independent derivation of physical compatibility. -/
theorem thermal_formed_iff (x : ℝ) (a : Asg spec.whole.St (spec.whole.mem false)) :
    PresentConfig.Formed (W := spec.whole) x false a ↔
      (0 < (a 0 (Or.inl fin3_ne_02)).1 ∧ 0 ≤ (a 0 (Or.inl fin3_ne_02)).2 ∧ 0 ≤ x) ∧
      (0 < (a 1 (Or.inl fin3_ne_12)).1 ∧ 0 ≤ (a 1 (Or.inl fin3_ne_12)).2) := by
  constructor
  · rintro ⟨σ, r, h⟩
    obtain ⟨⟨h1, h2, h3, -⟩, ⟨h4, h5, -⟩, -⟩ := (laws_false_iff x σ a r).1 h
    exact ⟨⟨h1, h2, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    set g0 := (a 0 (Or.inl fin3_ne_02)).1 with hg0
    set g1 := (a 1 (Or.inl fin3_ne_12)).1 with hg1
    set e := (a 1 (Or.inl fin3_ne_12)).2 with he
    have hs : 0 < g0 + g1 := by linarith
    refine ⟨(g0 * x + g1 * e) / (g0 + g1),
      fun b hb => if hb0 : b = 0 then g0 * (x - (g0 * x + g1 * e) / (g0 + g1))
        else g1 * (e - (g0 * x + g1 * e) / (g0 + g1)), ?_⟩
    rw [laws_false_iff]
    have h0 : ((fun (b : Fin 3) (_ : spec.whole.mem false b) =>
        if b = 0 then g0 * (x - (g0 * x + g1 * e) / (g0 + g1))
        else g1 * (e - (g0 * x + g1 * e) / (g0 + g1))) 0 (Or.inl fin3_ne_02)) =
        g0 * (x - (g0 * x + g1 * e) / (g0 + g1)) := by simp
    have h1' : ((fun (b : Fin 3) (_ : spec.whole.mem false b) =>
        if b = 0 then g0 * (x - (g0 * x + g1 * e) / (g0 + g1))
        else g1 * (e - (g0 * x + g1 * e) / (g0 + g1))) 1 (Or.inl fin3_ne_12)) =
        g1 * (e - (g0 * x + g1 * e) / (g0 + g1)) := by simp
    refine ⟨⟨h1, h2, h3, h0⟩, ⟨h4, h5, h1'⟩, ?_⟩
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [dif_pos rfl, dif_neg h10]
    have hne : g0 + g1 ≠ 0 := hs.ne'
    have key : ∀ (p q u v : ℝ), p + q ≠ 0 →
        p * (u - (p * u + q * v) / (p + q)) + q * (v - (p * u + q * v) / (p + q)) = 0 := by
      intro p q u v hpq
      field_simp
      ring
    exact key g0 g1 x e hne

/-- **The interface temperature is uniquely determined** by the borne condition and the reference:
two valid presents of the two-path organization with the same installed data and reference have the
same shared assignment. -/
theorem thermal_completion_unique (x : ℝ) (a : Asg spec.whole.St (spec.whole.mem false))
    (σ σ' : ℝ) (r r' : ∀ b, spec.whole.mem false b → spec.whole.V b)
    (h : OPres.Valid (W := spec.whole) ⟨false, x, a, σ, r⟩)
    (h' : OPres.Valid (W := spec.whole) ⟨false, x, a, σ', r'⟩) : σ = σ' := by
  obtain ⟨⟨h1, h2, h3, e0⟩, ⟨h4, h5, e1⟩, hb⟩ := (laws_false_iff x σ a r).1 h
  obtain ⟨⟨-, -, -, e0'⟩, ⟨-, -, e1'⟩, hb'⟩ := (laws_false_iff x σ' a r').1 h'
  set g0 := (a 0 (Or.inl fin3_ne_02)).1
  set g1 := (a 1 (Or.inl fin3_ne_12)).1
  set e := (a 1 (Or.inl fin3_ne_12)).2
  rw [e0, e1] at hb
  rw [e0', e1'] at hb'
  have hs : 0 < g0 + g1 := by linarith
  have : (g0 + g1) * (σ - σ') = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hs.ne'
  · linarith

/-- **The shared assignment is not a function of one member's datum and the reference.**  Two formed
presents with the same hot-path datum `(1, 0)` and reference `2` but different lower-path conductance
have different interface temperatures (`1` and `1/2`).  Contrast `CoupledFormation.valid_sigma_eq`,
where the shared assignment is fixed by the members' own readouts. -/
theorem thermal_sigma_not_member_function :
    ¬ ∃ f : ℝ × ℝ → ℝ → ℝ, ∀ (σ : ℝ) (a : Asg spec.whole.St (spec.whole.mem false))
      (r : ∀ b, spec.whole.mem false b → spec.whole.V b),
      OPres.Valid (W := spec.whole) ⟨false, (2 : ℝ), a, σ, r⟩ →
        σ = f (a 0 (Or.inl fin3_ne_02)) 2 := by
  rintro ⟨f, hf⟩
  let a1 : Asg spec.whole.St (spec.whole.mem false) := fun _ _ => ((1 : ℝ), (0 : ℝ))
  let a2 : Asg spec.whole.St (spec.whole.mem false) := fun b _ =>
    if b = 0 then ((1 : ℝ), (0 : ℝ)) else ((3 : ℝ), (0 : ℝ))
  have v1 : OPres.Valid (W := spec.whole) ⟨false, (2 : ℝ), a1, (1 : ℝ),
      fun b _ => if b = 0 then (1 : ℝ) * (2 - 1) else (1 : ℝ) * (0 - 1)⟩ := by
    rw [laws_false_iff]
    simp [a1]
    norm_num
  have v2 : OPres.Valid (W := spec.whole) ⟨false, (2 : ℝ), a2, (1 / 2 : ℝ),
      fun b _ => if b = 0 then (1 : ℝ) * (2 - 1 / 2) else (3 : ℝ) * (0 - 1 / 2)⟩ := by
    rw [laws_false_iff]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp [a2, h10]
    norm_num
  have e1 := hf _ _ _ v1
  have e2 := hf _ _ _ v2
  have same : a1 0 (Or.inl fin3_ne_02) = a2 0 (Or.inl fin3_ne_02) := by simp [a1, a2]
  rw [same] at e1
  have : (1 : ℝ) = 1 / 2 := e1.trans e2.symm
  norm_num at this

end ASIInterp.ThermalR
