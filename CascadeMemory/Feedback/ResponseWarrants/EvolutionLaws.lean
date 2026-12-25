import CascadeMemory.Feedback.ResponseWarrants.Basic

/-!
# Stability of the admitted family under an evolution law

Some evolution law converges to the admitted family exactly when that family is nonempty (`exists_stableUnder_iff`).
Converging answers do not give a balance (`converging_answers_without_balance`), nor do converging orbits when the law
is discontinuous (`converging_orbits_without_balance`).
-/

set_option autoImplicit false

namespace Cascade.Feedback.ResponseWarrants

open Function Filter Topology

variable {U A : Type*}

/-- The family at `u` is stable under the evolution law `T`: `T` rests exactly on the admitted responses, and
every orbit converges to one of them. -/
def StableUnder [TopologicalSpace A] (T : A → A) (R : U → A → Prop) (u : U) : Prop :=
  fixedPoints T = B R u ∧ ∀ x, ∃ y ∈ B R u, Tendsto (fun n => T^[n] x) atTop (𝓝 y)

theorem exists_stableUnder_iff [TopologicalSpace A] [Nonempty A] {R : U → A → Prop} {u : U} :
    (∃ T, StableUnder T R u) ↔ Existence R u := by
  classical
  refine ⟨fun ⟨_, _, h⟩ => let ⟨y, hy, _⟩ := h (Classical.arbitrary A); ⟨y, hy⟩, fun ⟨z, hz⟩ => ?_⟩
  let T x := if x ∈ B R u then x else z
  have hT x : T x ∈ B R u := by dsimp only [T]; split_ifs with h; exacts [h, hz]
  have hfix : fixedPoints T = B R u := Set.ext fun x => ⟨fun h => h ▸ hT x, fun h => if_pos h⟩
  refine ⟨T, hfix, fun x => ⟨T x, hT x, (tendsto_add_atTop_iff_nat 1).1 ?_⟩⟩
  have h n : T^[n + 1] x = T x := iterate_fixed (hfix.ge (hT x)) n
  simp only [h, tendsto_const_nhds]

theorem converging_answers_without_balance :
    fixedPoints (fun x : ℝ => x + 1) = ∅ ∧
      ∀ x : ℝ, Tendsto (fun n => Real.arctan ((fun x => x + 1)^[n] x)) atTop (𝓝 (Real.pi / 2)) := by
  refine ⟨by ext; simp [IsFixedPt], fun x => ?_⟩
  refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
  simpa [add_right_iterate] using tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop

theorem converging_orbits_without_balance :
    let T : ℝ → ℝ := fun x => if x = 0 then 1 else x / 2
    fixedPoints T = ∅ ∧ ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 0) := by
  intro T
  have hT {x : ℝ} (hx : x ≠ 0) n : T^[n] x = x * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih]; simp [T, hx, pow_succ]; ring
  have lim {x : ℝ} (hx : x ≠ 0) : Tendsto (fun n => T^[n] x) atTop (𝓝 0) := by
    simpa [hT hx] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul x
  refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, fun x => ?_⟩
  · by_cases h : x = 0 <;> simp only [T, mem_fixedPoints, IsFixedPt, h, if_true, if_false] at hx
    · exact one_ne_zero hx
    · exact h (by linarith)
  · by_cases h : x = 0
    · refine (tendsto_add_atTop_iff_nat 1).1 ?_
      simpa [h, T] using lim one_ne_zero
    · exact lim h

end Cascade.Feedback.ResponseWarrants
