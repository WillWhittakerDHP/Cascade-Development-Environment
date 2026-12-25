import CascadeMemory.Inquiry.CommonExperiment.Affine.LinearLaws

/-!
# A command to avoid that depends on the readings

By `bad_command_depends_on_readings`, if only feedback separates a flat pair then at some round the command to
avoid depends on the earlier readings.  For linear laws this dependence is not sufficient
(`dependent_command_not_sufficient`): for the laws `y = (s, s + u₀, u₁)` and `y = (s, s, s)`, with `s` hidden, the
second command to avoid after `u₀ = 0` is `y₀`, and every course with `u₀ ≠ 0` separates.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

theorem dependent_command_not_sufficient : ∃ L L' : LinearLaw ℝ 2,
    (∀ r, L.Both L' r ↔ commands r 0 = 0 ∧ ∀ j, readings r j = commands r 1) ∧
    (∀ w : Fin 2 → ℝ, (∀ r, L.Both L' r → commands r ≠ w) ↔ w 0 ≠ 0) ∧
    (∀ r, answered (L.Both L') 1 r ⊆ {readings r 0}) ∧
      ∃ r s, L.Both L' r ∧ L.Both L' s ∧ commands r 0 = commands s 0 ∧ commands r 1 ≠ commands s 1 := by
  let L : LinearLaw ℝ 2 :=
    { base := 0
      forced := LinearMap.pi ![0, LinearMap.proj 0, LinearMap.proj 1]
      hidden := ℝ ∙ ![1, 1, 0]
      causal := fun u j h => by
        fin_cases j
        · rfl
        · exact h 0 (by decide)
        · exact h 1 (by decide) }
  let L' : LinearLaw ℝ 2 := { base := 0, forced := 0, hidden := ℝ ∙ ![1, 1, 1], causal := fun _ _ _ => rfl }
  have both (r : Hist ℝ 2) : L.Both L' r ↔ commands r 0 = 0 ∧ ∀ j, readings r j = commands r 1 := by
    simp only [LinearLaw.Both, LinearLaw.Allows, L, L', Submodule.mem_span_singleton, funext_iff,
      Fin.forall_fin_succ]
    simp
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have run (c : ℝ) : ∃ r, L.Both L' r ∧ commands r = ![0, c] := by
    obtain ⟨r, hc, hr⟩ := exists_hist ![0, c] fun _ => c
    exact ⟨r, (both r).2 (by simp [hc, hr]), hc⟩
  refine ⟨L, L', both, fun w => ⟨fun h h0 => ?_, fun h r hr e => h (e ▸ ((both r).1 hr).1)⟩, ?_, ?_⟩
  · obtain ⟨r, hr, hc⟩ := run (w 1)
    exact h r hr (hc.trans (by ext j; fin_cases j <;> simp [h0]))
  · rintro r _ ⟨s, hs, ⟨-, h⟩, rfl⟩
    exact ((h 0 (by decide)).trans (((both s).1 hs).2 0)).symm
  · obtain ⟨r, hr, hc⟩ := run 0
    obtain ⟨s, hs, hd⟩ := run 1
    exact ⟨r, s, hr, hs, by simp [hc, hd], by simp [hc, hd]⟩

end Cascade.Inquiry.CommonExperiment.Affine
