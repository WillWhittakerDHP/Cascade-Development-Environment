import CascadeMemory.Answer.Coarse.CoarseRecordFields

/-!
# Hold and slip sets of port laws

The hold set of a law is its set of drops at zero flow, and the slip set its set of flows at zero drop.
`affine_sections` gives both for the laws `a v + b i = c`: a conductor, an open or shorted branch, an ideal source of
drop or of flow, and a source with a resistance.  `oneWay_sections` and `friction_sections` are the one-way element and
dry friction.  The two sets and sign-passivity do not determine which directions of flow a law admits
(`flow_direction_iff`): `i = v`, and `i = v` with `0 ≤ v` at the times in `T`, have the same two sets.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Answer.Coarse

section Sections
variable {K : Type*} [Field K]

theorem affine_sections [DecidableEq K] (a b c : K) :
    let L : K → K → Prop := fun v i => a * v + b * i = c
    let sol : K → Set K := fun a => if a ≠ 0 then {c / a} else if c = 0 then Set.univ else ∅
    {v | L v 0} = sol a ∧ {i | L 0 i} = sol b := by
  have h (a : K) : {x | a * x = c} = if a ≠ 0 then {c / a} else if c = 0 then Set.univ else ∅ := by
    ext x
    split_ifs with ha hc
    · simp [eq_div_iff ha, mul_comm]
    · simp_all
    · simp_all [eq_comm]
  simp only [mul_zero, add_zero, zero_add]
  exact ⟨h a, h b⟩

variable [LinearOrder K]

theorem oneWay_sections :
    let L : K → K → Prop := fun v i => v ≤ 0 ∧ i = 0 ∨ v = 0 ∧ 0 ≤ i
    {v | L v 0} = Set.Iic 0 ∧ {i | L 0 i} = Set.Ici 0 := by
  constructor <;> ext x <;> simp +contextual

theorem friction_sections [IsStrictOrderedRing K] {μ : K} (hμ : 0 < μ) :
    let L : K → K → Prop := fun v i => i = 0 ∧ |v| ≤ μ ∨ 0 < i ∧ v = μ ∨ i < 0 ∧ v = -μ
    {v | L v 0} = Set.Icc (-μ) μ ∧ {i | L 0 i} = {0} := by
  constructor <;> ext x <;> simp [abs_le, hμ.le, hμ.ne, hμ.ne']

end Sections

theorem flow_direction_iff {K τ : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (T : Set τ) (t : τ) :
    let L : K → K → Prop := fun v i => i = v ∧ (t ∈ T → 0 ≤ v)
    SignPassive L ∧ {v | L v 0} = {0} ∧ {i | L 0 i} = {0} ∧ L 1 1 ∧
      ((∀ v i, L v i → 0 ≤ i) ↔ t ∈ T) ∧ (L (-1) (-1) ↔ t ∉ T) := by
  have h1 : ¬ (1 : K) ≤ 0 := one_pos.not_ge
  refine ⟨⟨by simp, ?_⟩, ?_, ?_, by simp, ⟨fun h => ?_, ?_⟩, by simp [h1]⟩
  · rintro v _ ⟨rfl, -⟩
    exact mul_self_nonneg _
  · ext v; simp +contextual [eq_comm]
  · ext i; simp
  · by_contra ht
    simpa [h1] using h (-1) (-1) ⟨rfl, fun h => absurd h ht⟩
  · rintro ht v _ ⟨rfl, h⟩
    exact h ht

end Cascade.Assembly.Ports
