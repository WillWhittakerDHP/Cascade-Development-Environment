import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlanLimits
import Mathlib

/-!
# Saturation and the size of the menu

Laws that saturate at a level displayed before the command have obstructions cut out by one inequality.
The number of inequalities does not bound the menu needed.  For the reply `u` against `min u z`, with `z` the displayed
level, no nonempty menu bounded above suffices (`saturation_needs_unbounded_menu`).  For `z` in `[0, 1]` and the reply
`u` against `min u z` and against `max u (z + ε)`, each obstruction is avoided by one constant command and some finite
menu serves both, but every such menu has more than `1 / ε` settings (`saturation_menu_card`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

theorem saturation_needs_unbounded_menu :
    let P : Hist ℝ 1 → Prop := fun r : ℝ × ℝ × ℝ => r.2.2 = r.2.1 ∧ r.2.2 = min r.2.1 r.1
    Avoids Set.univ P ∧ ∀ S : Set ℝ, S.Nonempty → BddAbove S → ¬ Avoids S P := by
  refine ⟨⟨((), fun z : ℝ => ⟨z + 1, trivial⟩), ?_⟩, fun S hne ⟨z, hz⟩ => ?_⟩
  · rintro ⟨z, u, y⟩ ⟨-, hu⟩ ⟨h, h'⟩
    change ℝ at z
    change u = z + 1 at hu
    change y = u at h
    change y = min u z at h'
    have := min_le_right u z
    linarith
  · exact fun h => (avoids_one_iff hne _).1 h ⟨z, fun u hu => ⟨u, rfl, (min_eq_left (hz hu)).symm⟩⟩

theorem saturation_menu_card {ε : ℝ} (hε : 0 < ε) :
    let P : Bool → Hist ℝ 1 → Prop := fun i (r : ℝ × ℝ × ℝ) => r.1 ∈ Set.Icc 0 1 ∧ r.2.2 = r.2.1 ∧
      r.2.2 = if i then min r.2.1 r.1 else max r.2.1 (r.1 + ε)
    Avoids {2} (P true) ∧ Avoids {-1} (P false) ∧
      (∃ S : Finset ℝ, Avoids (S : Set ℝ) (fun r => ∃ i, P i r)) ∧
      ∀ S : Finset ℝ, Avoids (S : Set ℝ) (fun r => ∃ i, P i r) → 1 < S.card * ε := by
  refine ⟨?_, ?_, ?_, fun S ⟨p, hp⟩ => ?_⟩
  · refine (avoids_one_iff (Set.singleton_nonempty _) _).2 ?_
    rintro ⟨z, h⟩
    change ℝ at z
    obtain ⟨y, hz, h, h'⟩ := h 2 rfl
    change z ∈ Set.Icc 0 1 at hz
    change y = 2 at h
    change y = min 2 z at h'
    linarith [min_le_right 2 z, hz.2]
  · refine (avoids_one_iff (Set.singleton_nonempty _) _).2 ?_
    rintro ⟨z, h⟩
    change ℝ at z
    obtain ⟨y, hz, h, h'⟩ := h (-1) rfl
    change z ∈ Set.Icc 0 1 at hz
    change y = -1 at h
    change y = max (-1) (z + ε) at h'
    linarith [le_max_right (-1) (z + ε), hz.1]
  · -- the positive multiples of `ε / 2` up to the first one beyond `1`
    let g (k : ℕ) : ℝ := (k + 1) * (ε / 2)
    refine ⟨(Finset.range (⌊1 / (ε / 2)⌋₊ + 1)).image g, (avoids_one_iff ⟨g 0, ?_⟩ _).2 ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem g (by simp))
    rintro ⟨z, H⟩
    change ℝ at z
    have hz : z ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨y, i, hz, -⟩ := H (g 0) (Finset.mem_coe.2 (Finset.mem_image_of_mem g (by simp)))
      exact hz
    have h2 : 0 < ε / 2 := half_pos hε
    have hk : ⌊z / (ε / 2)⌋₊ < ⌊1 / (ε / 2)⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right hz.2 h2.le))
    obtain ⟨y, i, -, h, h'⟩ := H (g ⌊z / (ε / 2)⌋₊)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_range.2 hk)))
    have lo : z < g ⌊z / (ε / 2)⌋₊ := (div_lt_iff₀ h2).1 (Nat.lt_floor_add_one _)
    have hi : g ⌊z / (ε / 2)⌋₊ ≤ z + ε / 2 := by
      have := (le_div_iff₀ h2).1 (Nat.floor_le (div_nonneg hz.1 h2.le))
      simp only [g]
      linarith
    generalize g ⌊z / (ε / 2)⌋₊ = u at *
    change y = u at h
    cases i
    · change y = max u (z + ε) at h'
      linarith [le_max_right u (z + ε)]
    · change y = min u z at h'
      linarith [min_le_right u z]
  · have meet (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : ∃ u ∈ S, u - ε < z ∧ z < u := by
      have no (i) := fun h => hp (z, (p.2 z).1, (p.2 z).1) ⟨trivial, rfl⟩ ⟨i, hz, rfl, h⟩
      refine ⟨_, (p.2 z).2, ?_, ?_⟩ <;> by_contra h
      · exact no false (max_eq_left (by linarith)).symm
      · exact no true (min_eq_left (by linarith)).symm
    -- the interval that covers `0` starts below `0`
    obtain ⟨v, hv, hv0, hv1⟩ := meet 0 (by simp)
    have cover : Set.Ioc (v - ε) 1 ⊆ ⋃ u ∈ S, Set.Ioo (u - ε) u := fun z hz => by
      obtain h | h := le_total 0 z
      · obtain ⟨u, hu, h'⟩ := meet z ⟨h, hz.2⟩
        exact Set.mem_biUnion hu h'
      · exact Set.mem_biUnion hv ⟨hz.1, h.trans_lt hv1⟩
    have := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) cover).trans
      (MeasureTheory.measure_biUnion_finset_le S _)
    simp only [Real.volume_Ioc, Real.volume_Ioo, sub_sub_cancel, Finset.sum_const, nsmul_eq_mul] at this
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith

end Cascade.Inquiry.CommonExperiment.Affine
