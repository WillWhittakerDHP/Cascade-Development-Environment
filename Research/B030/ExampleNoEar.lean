import Research.B030.JoinInterface
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# 4(a): gluing without an elimination order

`S = {000, 002, 011, 021, 110, 202} ⊆ (Fin 3)^3`, indexed by `Fin 6`, readings the three
pair projections `xy, yz, xz` (indices `0, 1, 2`).
-/

namespace Research.B030.NoEar

open Research.B030.JoinInterface Setoid

/-- The six points. -/
def pt : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0), (0,0,2), (0,1,1), (0,2,1), (1,1,0), (2,0,2)]

theorem pt_injective : Function.Injective pt := by
  intro a b h; revert a b h; decide

/-- Pair projections: `0 ↦ xy`, `1 ↦ yz`, `2 ↦ xz`. -/
def proj : Fin 3 → Fin 3 × Fin 3 × Fin 3 → Fin 3 × Fin 3 :=
  ![fun x => (x.1, x.2.1), fun x => (x.2.1, x.2.2), fun x => (x.1, x.2.2)]

/-- The readings. -/
def va (k : Fin 3) (s : Fin 6) : Fin 3 × Fin 3 := proj k (pt s)

/-- Join-class labels (smallest representative) for each pair of readings. -/
def clsA : Fin 3 → Fin 3 → Fin 6 → Fin 6 :=
  ![![![0,1,2,3,4,5], ![0,0,2,3,4,0], ![0,0,2,2,4,5]],
    ![![0,0,2,3,4,0], ![0,1,2,3,4,5], ![0,1,2,2,4,1]],
    ![![0,0,2,2,4,5], ![0,1,2,2,4,1], ![0,1,2,3,4,5]]]

theorem clsA_spec (k l : Fin 3) (hkl : k ≠ l) (s t : Fin 6) :
    joinSetoid va k l s t ↔ clsA k l s = clsA k l t := by
  apply joinSetoid_iff_of_class
  · revert k l hkl; decide
  · revert k l hkl; decide
  · revert k l hkl; decide

/-- Join-consistency, pointwise, with the decided join classes. -/
theorem jc_step {e : ∀ _ : Fin 3, Set (Fin 3 × Fin 3)} (hJ : JoinConsistent va Set.univ e)
    (k l : Fin 3) (hkl : k ≠ l) (s : Fin 6) (h : va k s ∈ e k) :
    ∃ t : Fin 6, va l t ∈ e l ∧ clsA k l s = clsA k l t := by
  obtain ⟨t, ht, hst⟩ := (jimg_eq_iff.mp (hJ k trivial l trivial hkl)).1 s h
  exact ⟨t, ht, (clsA_spec k l hkl s t).mp hst⟩

/-- The propositional core: the 30 pairwise implications force a realizer for each value.
Atoms: `X·` for `xy` values `00,01,02,11,20`; `Y·` for `yz` values `00,02,11,21,10`;
`Z·` for `xz` values `00,02,01,10,22`. -/
theorem core (X0 X1 X2 X3 X4 Y0 Y1 Y2 Y3 Y4 Z0 Z1 Z2 Z3 Z4 : Prop)
    (a1 : X0 → Y0 ∨ Y1) (b1 : X0 → Z0 ∨ Z1) (b5 : X4 → Z4)
    (c3 : Y2 → X1) (c4 : Y3 → X2) (c5 : Y4 → X3)
    (d1 : Y0 → Z0) (d2 : Y1 → Z1 ∨ Z4) (d3 : Y2 → Z2) (d4 : Y3 → Z2) (d5 : Y4 → Z3)
    (a2 : X1 → Y2) (a3 : X2 → Y3) (a4 : X3 → Y4)
    (f1 : Z0 → X0) (f2 : Z1 → X0) (f3 : Z2 → X1 ∨ X2) (f4 : Z3 → X3) (f5 : Z4 → X4)
    (g1 : Z0 → Y0) (g2 : Z1 → Y1) (g4 : Z3 → Y4) (g5 : Z4 → Y1) :
    (X0 → (X0 ∧ Y0 ∧ Z0) ∨ (X0 ∧ Y1 ∧ Z1)) ∧ (X1 → X1 ∧ Y2 ∧ Z2) ∧
    (X2 → X2 ∧ Y3 ∧ Z2) ∧ (X3 → X3 ∧ Y4 ∧ Z3) ∧ (X4 → X4 ∧ Y1 ∧ Z4) ∧
    (Y0 → X0 ∧ Y0 ∧ Z0) ∧ (Y1 → (X0 ∧ Y1 ∧ Z1) ∨ (X4 ∧ Y1 ∧ Z4)) ∧
    (Y2 → X1 ∧ Y2 ∧ Z2) ∧ (Y3 → X2 ∧ Y3 ∧ Z2) ∧ (Y4 → X3 ∧ Y4 ∧ Z3) ∧
    (Z0 → X0 ∧ Y0 ∧ Z0) ∧ (Z1 → X0 ∧ Y1 ∧ Z1) ∧
    (Z2 → (X1 ∧ Y2 ∧ Z2) ∨ (X2 ∧ Y3 ∧ Z2)) ∧ (Z3 → X3 ∧ Y4 ∧ Z3) ∧
    (Z4 → X4 ∧ Y1 ∧ Z4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x0
    rcases a1 x0 with y0 | y1
    · exact Or.inl ⟨x0, y0, d1 y0⟩
    · rcases b1 x0 with z0 | z1
      · exact Or.inl ⟨x0, g1 z0, z0⟩
      · exact Or.inr ⟨x0, y1, z1⟩
  · intro x1; exact ⟨x1, a2 x1, d3 (a2 x1)⟩
  · intro x2; exact ⟨x2, a3 x2, d4 (a3 x2)⟩
  · intro x3; exact ⟨x3, a4 x3, d5 (a4 x3)⟩
  · intro x4; exact ⟨x4, g5 (b5 x4), b5 x4⟩
  · intro y0; exact ⟨f1 (d1 y0), y0, d1 y0⟩
  · intro y1
    rcases d2 y1 with z1 | z4
    · exact Or.inl ⟨f2 z1, y1, z1⟩
    · exact Or.inr ⟨f5 z4, y1, z4⟩
  · intro y2; exact ⟨c3 y2, y2, d3 y2⟩
  · intro y3; exact ⟨c4 y3, y3, d4 y3⟩
  · intro y4; exact ⟨c5 y4, y4, d5 y4⟩
  · intro z0; exact ⟨f1 z0, g1 z0, z0⟩
  · intro z1; exact ⟨f2 z1, g2 z1, z1⟩
  · intro z2
    rcases f3 z2 with x1 | x2
    · exact Or.inl ⟨x1, a2 x1, z2⟩
    · exact Or.inr ⟨x2, a3 x2, z2⟩
  · intro z3; exact ⟨f4 z3, g4 z3, z3⟩
  · intro z4; exact ⟨f5 z4, g5 z4, z4⟩

/-- One pairwise implication, read off from join-consistency. -/
syntax "jc" term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| jc $hJ $k $l $s) => `(tactic| (intro h; obtain ⟨t, ht, hc⟩ := jc_step $hJ $k $l (by decide) $s h; fin_cases t <;> first | exact absurd hc (by decide) | exact ht | exact Or.inl ht | exact Or.inr ht))

/-- **4(a), gluing:** every attainable join-consistent family on the three readings is
realized. -/
theorem realized (e : ∀ _ : Fin 3, Set (Fin 3 × Fin 3)) (hA : Attainable va Set.univ e)
    (hJ : JoinConsistent va Set.univ e) : RealizedOn va Set.univ e := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩ :=
    core ((0,0) ∈ e 0) ((0,1) ∈ e 0) ((0,2) ∈ e 0) ((1,1) ∈ e 0) ((2,0) ∈ e 0)
      ((0,0) ∈ e 1) ((0,2) ∈ e 1) ((1,1) ∈ e 1) ((2,1) ∈ e 1) ((1,0) ∈ e 1)
      ((0,0) ∈ e 2) ((0,2) ∈ e 2) ((0,1) ∈ e 2) ((1,0) ∈ e 2) ((2,2) ∈ e 2)
      (by jc hJ 0 1 0) (by jc hJ 0 2 0) (by jc hJ 0 2 5)
      (by jc hJ 1 0 2) (by jc hJ 1 0 3) (by jc hJ 1 0 4)
      (by jc hJ 1 2 0) (by jc hJ 1 2 1) (by jc hJ 1 2 2) (by jc hJ 1 2 3) (by jc hJ 1 2 4)
      (by jc hJ 0 1 2) (by jc hJ 0 1 3) (by jc hJ 0 1 4)
      (by jc hJ 2 0 0) (by jc hJ 2 0 1) (by jc hJ 2 0 2) (by jc hJ 2 0 4) (by jc hJ 2 0 5)
      (by jc hJ 2 1 0) (by jc hJ 2 1 1) (by jc hJ 2 1 4) (by jc hJ 2 1 5)
  have Rm : ∀ u : Fin 6, va 0 u ∈ e 0 ∧ va 1 u ∈ e 1 ∧ va 2 u ∈ e 2 →
      u ∈ CR va Set.univ e := by
    rintro u ⟨a, b, c⟩ l -
    fin_cases l
    exacts [a, b, c]
  rw [realizedOn_iff hA]
  intro k _ s hs
  fin_cases k <;> fin_cases s
  · rcases q1 hs with h | h
    exacts [⟨0, Rm 0 h, rfl⟩, ⟨1, Rm 1 h, rfl⟩]
  · rcases q1 hs with h | h
    exacts [⟨0, Rm 0 h, rfl⟩, ⟨1, Rm 1 h, rfl⟩]
  · exact ⟨2, Rm 2 (q2 hs), rfl⟩
  · exact ⟨3, Rm 3 (q3 hs), rfl⟩
  · exact ⟨4, Rm 4 (q4 hs), rfl⟩
  · exact ⟨5, Rm 5 (q5 hs), rfl⟩
  · exact ⟨0, Rm 0 (q6 hs), rfl⟩
  · rcases q7 hs with h | h
    exacts [⟨1, Rm 1 h, rfl⟩, ⟨5, Rm 5 h, rfl⟩]
  · exact ⟨2, Rm 2 (q8 hs), rfl⟩
  · exact ⟨3, Rm 3 (q9 hs), rfl⟩
  · exact ⟨4, Rm 4 (q10 hs), rfl⟩
  · rcases q7 hs with h | h
    exacts [⟨1, Rm 1 h, rfl⟩, ⟨5, Rm 5 h, rfl⟩]
  · exact ⟨0, Rm 0 (q11 hs), rfl⟩
  · exact ⟨1, Rm 1 (q12 hs), rfl⟩
  · rcases q13 hs with h | h
    exacts [⟨2, Rm 2 h, rfl⟩, ⟨3, Rm 3 h, rfl⟩]
  · rcases q13 hs with h | h
    exacts [⟨2, Rm 2 h, rfl⟩, ⟨3, Rm 3 h, rfl⟩]
  · exact ⟨4, Rm 4 (q14 hs), rfl⟩
  · exact ⟨5, Rm 5 (q15 hs), rfl⟩

/-- Any two of the three pair projections determine the point. -/
theorem two_determine : ∀ i : Fin 3, ∀ s t : Fin 6, (∀ k, k ≠ i → va k s = va k t) → s = t := by
  decide

/-- No kernel is below another. -/
theorem not_ker_le : ∀ i j : Fin 3, i ≠ j → ∃ s t : Fin 6, va j s = va j t ∧ va i s ≠ va i t := by
  decide

/-- **4(a), no ear:** for every reading `i` (with `R` the other readings) and every `j ∈ R`,
condition (a) of the ear step fails. -/
theorem ear_condition_fails (R : Set (Fin 3)) (i j : Fin 3) (hi : i ∉ R) (hj : j ∈ R)
    (hU : insert i R = Set.univ) :
    ker (va i) ⊔ kerOn va R ≠ ker (va i) ⊔ ker (va j) := by
  intro ha
  have hRle : kerOn va R ≤ ker (va i) := by
    refine Setoid.le_def.mpr fun {s t} h => ?_
    rw [kerOn_rel] at h
    have hst : s = t := two_determine i s t fun k hk => by
      have hk' : k ∈ insert i R := hU ▸ Set.mem_univ k
      rcases hk' with h' | h'
      · exact absurd h' hk
      · exact h k h'
    subst hst
    exact (ker (va i)).refl' s
  rw [sup_eq_left.mpr hRle] at ha
  have hji : ker (va j) ≤ ker (va i) := by rw [ha]; exact le_sup_right
  obtain ⟨s, t, h1, h2⟩ := not_ker_le i j (fun h => hi (h ▸ hj))
  exact h2 (ker_def.mp (Setoid.le_def.mp hji (ker_def.mpr h1)))

/-- **4(a), no elimination order:** the full index set is not eliminable. -/
theorem not_eliminable : ¬ Eliminable va (Set.univ : Set (Fin 3)) := by
  intro hE
  generalize hU : (Set.univ : Set (Fin 3)) = U at hE
  cases hE with
  | single j =>
    have h0 : (0 : Fin 3) ∈ ({j} : Set (Fin 3)) := hU ▸ Set.mem_univ _
    have h1 : (1 : Fin 3) ∈ ({j} : Set (Fin 3)) := hU ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  | step hi hj ha hb hR => exact ear_condition_fails _ _ _ hi hj hU.symm ha

end Research.B030.NoEar
