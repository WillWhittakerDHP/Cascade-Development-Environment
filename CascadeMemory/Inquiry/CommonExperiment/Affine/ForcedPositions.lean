import CascadeMemory.Inquiry.CommonExperiment.Affine.LinearLaws

/-!
# Commands that set the position they read

The reading before any command is the prior position. Each command then sets the position, and is answered by the
position it set, times a gain. The laws with two gains have a flat obstruction, and one
preset course tells different gains apart, while no reading after a command says anything about the prior position
(`forcing_discloses_only_gain`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine.LinearLaw

variable {n : ℕ}

/-- The first reading is the prior position, and the reading after command `u i` is `a * u i`. -/
def forcing (n : ℕ) (a : ℝ) : LinearLaw ℝ n where
  base := 0
  forced := LinearMap.pi (Fin.cons 0 fun i => a • LinearMap.proj i)
  hidden := Submodule.pi (Set.range Fin.succ) fun _ => ⊥
  causal u j h := by
    cases j using Fin.cases with
    | zero => simp
    | succ i => simp [h i Fin.castSucc_lt_succ]

theorem forcing_allows_iff (a : ℝ) (u : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    (forcing n a).Allows u y ↔ ∀ i, y (Fin.succ i) = a * u i := by
  simp [Allows, forcing, Submodule.mem_pi, sub_eq_zero, Fin.forall_fin_succ]

theorem forcing_discloses_only_gain (a b : ℝ) :
    Flat ((forcing n a).Both (forcing n b)) ∧
    (a ≠ b → 0 < n → AvoidsPreset Set.univ ((forcing n a).Both (forcing n b))) ∧
    ∀ u y x, (forcing n a).Allows u y → (forcing n a).Allows u (Function.update y 0 x) := by
  refine ⟨both_flat _ _, fun hab hn => ⟨fun _ => 1, fun _ => trivial, ?_⟩, fun u y x h => ?_⟩
  · rintro r ⟨h, h'⟩ hc
    rw [forcing_allows_iff] at h h'
    exact hab (by simpa [hc] using (h ⟨0, hn⟩).symm.trans (h' ⟨0, hn⟩))
  · simpa [forcing_allows_iff] using h

end Cascade.Inquiry.CommonExperiment.Affine.LinearLaw
