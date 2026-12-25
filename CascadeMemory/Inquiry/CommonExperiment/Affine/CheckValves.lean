import CascadeMemory.Inquiry.CommonExperiment.Affine.FreshRuns
import CascadeMemory.Inquiry.CommonExperiment.Affine.PresetCourses

/-!
# Check valves over two commands

No single command separates the three check-valve laws (`CheckValve.not_avoids_union`).  The commands `1` and `-1`
together do, whether given in two rounds of one run (`two_rounds`) or in two fresh runs (`two_runs`).  Only the pair of
the two one-way laws has a flat obstruction (`flat_obs_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine.CheckValve

theorem flat_obs_iff (p : Pair) : Flat (obs p) ↔ p = .fwdRev := by
  cases p with
  | bothFwd =>
    refine iff_of_false (fun h => ?_) nofun
    have := h ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ), (1 : ℝ))
      ((obs_bothFwd ..).2 (by norm_num)) ((obs_bothFwd ..).2 (by norm_num)) (-1)
    have := ((obs_bothFwd _ _ _).1 this).2.2
    norm_num at this
  | bothRev =>
    refine iff_of_false (fun h => ?_) nofun
    have := h ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ((0 : ℝ), (-1 : ℝ), (-1 : ℝ))
      ((obs_bothRev ..).2 (by norm_num)) ((obs_bothRev ..).2 (by norm_num)) (-1)
    have := ((obs_bothRev _ _ _).1 this).2.2
    norm_num at this
  | fwdRev =>
    refine iff_of_true ?_ rfl
    rintro ⟨z, u, y⟩ ⟨z', u', y'⟩ h h' t
    obtain ⟨rfl, rfl, rfl⟩ := (obs_fwdRev ..).1 h
    obtain ⟨rfl, rfl, rfl⟩ := (obs_fwdRev ..).1 h'
    exact (obs_fwdRev _ _ _).2 ⟨blend_self (n := 0) (0 : ℝ) t, by simp, by simp⟩

theorem replies_differ (p : Pair) :
    ∃ k : Fin 2, p.laws.1.reply (![1, -1] k) ≠ p.laws.2.reply (![1, -1] k) := by
  cases p
  · exact ⟨1, by norm_num [Pair.laws, Law.reply]⟩
  · exact ⟨0, by norm_num [Pair.laws, Law.reply]⟩
  · exact ⟨0, by norm_num [Pair.laws, Law.reply]⟩

theorem two_rounds : AvoidsPreset {1, -1} fun r : Hist ℝ 2 => ∃ p : Pair, ∀ k : Fin 2,
    readings r k.succ = p.laws.1.reply (commands r k) ∧
      readings r k.succ = p.laws.2.reply (commands r k) := by
  refine ⟨![1, -1], fun k => by fin_cases k <;> simp, ?_⟩
  rintro r ⟨p, hp⟩ e
  obtain ⟨k, hk⟩ := replies_differ p
  rw [← e] at hk
  exact hk ((hp k).1.symm.trans (hp k).2)

theorem two_runs : AvoidsInRuns (Fin 2) {1, -1} obs := by
  refine ⟨fun k => ((), fun _ => ⟨![1, -1] k, by fin_cases k <;> simp⟩), fun p => ?_⟩
  obtain ⟨k, hk⟩ := replies_differ p
  refine ⟨k, ?_⟩
  rintro ⟨z, u, y⟩ ⟨-, hu⟩ ⟨-, h, h'⟩
  change u = ![1, -1] k at hu
  subst hu
  exact hk (h.symm.trans h')

end Cascade.Inquiry.CommonExperiment.Affine.CheckValve
