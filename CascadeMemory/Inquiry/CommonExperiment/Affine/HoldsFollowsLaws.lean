import CascadeMemory.Inquiry.CommonExperiment.Affine.FreshRuns
import CascadeMemory.Inquiry.CommonExperiment.Affine.LinearLaws

/-!
# Holds and Follows as linear laws

Both laws are linear with a hidden setting, and their hidden subspaces together fill the space of readings
(`hidden_sup`).  Late delivery of the setting defeats every single plan (`L_not_avoids`), but not two runs with
the same setting (`late_two_runs`), nor a command drawn from an atomless distribution when the setting is fixed
beforehand (`late_random_command`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine.HoldsFollows

/-- The hidden setting is read twice. -/
def holds : LinearLaw ℝ 1 where
  base := 0
  forced := 0
  hidden := ℝ ∙ ![1, 1]
  causal _ _ _ := rfl

/-- The hidden setting is read first, and the reply is the command. -/
def follows : LinearLaw ℝ 1 where
  base := 0
  forced := LinearMap.pi ![0, LinearMap.proj 0]
  hidden := ℝ ∙ ![1, 0]
  causal u j h := by
    fin_cases j
    · rfl
    · exact h 0 (by decide)

theorem both_iff_E (r : Hist ℝ 1) : holds.Both follows r ↔ E r := by
  obtain ⟨b, u, y⟩ := r
  change ℝ at b
  have h0 : readings (n := 1) (b, u, y) 0 = b := rfl
  have h1 : readings (n := 1) (b, u, y) 1 = y := rfl
  have hc : commands (n := 1) (b, u, y) 0 = u := rfl
  simp only [LinearLaw.Both, LinearLaw.Allows, holds, follows, Submodule.mem_span_singleton, funext_iff,
    E_iff]
  simp [h0, h1, hc, sub_eq_zero, eq_comm]

theorem hidden_sup : holds.hidden ⊔ follows.hidden = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2
    ⟨_, Submodule.smul_mem _ (x 1) (Submodule.mem_span_singleton_self _),
      _, Submodule.smul_mem _ (x 0 - x 1) (Submodule.mem_span_singleton_self _), ?_⟩
  ext j
  fin_cases j <;> simp

theorem late_two_runs : AvoidsInRuns (Fin 2) {0, 1} fun (b : ℝ) r => L r ∧ r.2.2.1 = b := by
  refine ⟨![((), fun _ => ⟨0, by simp⟩), ((), fun _ => ⟨1, by simp⟩)], fun b => ?_⟩
  by_cases hb : b = 0
  · refine ⟨1, ?_⟩
    rintro ⟨z, u, c, y⟩ ⟨-, hu⟩ ⟨⟨-, h, h'⟩, e⟩
    change u = 1 at hu
    simp_all
  · refine ⟨0, ?_⟩
    rintro ⟨z, u, c, y⟩ ⟨-, hu⟩ ⟨⟨-, h, h'⟩, e⟩
    change u = 0 at hu
    simp_all

theorem late_random_command (μ : MeasureTheory.Measure ℝ) :
    (∀ b, μ {u | ∃ y, L ((0, 0), u, (b, y))} = μ {b}) ∧ ∀ u, ∃ b y, L ((0, 0), u, (b, y)) := by
  refine ⟨fun b => congrArg μ (Set.ext fun u => ⟨?_, ?_⟩), fun u => ⟨u, u, rfl, rfl, rfl⟩⟩
  · rintro ⟨y, -, h, h'⟩
    exact h'.symm.trans h
  · rintro rfl
    exact ⟨u, rfl, rfl, rfl⟩

end Cascade.Inquiry.CommonExperiment.Affine.HoldsFollows
