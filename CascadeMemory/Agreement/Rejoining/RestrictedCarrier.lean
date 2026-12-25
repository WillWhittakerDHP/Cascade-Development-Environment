import CascadeMemory.Agreement.Rejoining.RealizationCriteria

/-!
# How many windows expose a reading in a restricted carrier

The more windows a condition must satisfy, the fewer local readings survive (`Reconstruction.R_mono`), so a reading that
survives all windows survives every countable family of them, and one that survives every countable family survives
every finite one.  In a restricted carrier a single window can expose a reading that its own local set admits
(`Factorization.realized_singletons_iff` at a condition outside the carrier).  In the carrier of the sequences with
finitely many `true`, all finite windows expose the constant reading `true` and no finite number of them does; the
carrier fails the join dependency (`countably_many_expose`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Examples.RestrictedCarrier
open Form.Glue.Windows.JoinDependency Factorization

theorem countably_many_expose :
    let S : Set (ℕ → Bool) := {g | {n | g n = true}.Finite}
    (∀ J : Finset (Finset ℕ), ∃ g ∈ S, ∀ F ∈ J, res (V := fun _ => Bool) (W F) g = fun _ => true) ∧
      (¬ ∃ g ∈ S, ∀ F : Finset ℕ, res (V := fun _ => Bool) (W F) g = fun _ => true) ∧
      ¬ JD (V := fun _ => Bool) S W := by
  intro S
  have hS : (fun _ => true) ∉ S := by simpa [S] using Set.infinite_univ
  have fin : ∀ F : Finset ℕ, (fun n => decide (n ∈ F)) ∈ S := fun F => by simp [S]
  refine ⟨fun J => ⟨_, fin (J.sup id), fun F hF => funext fun p => ?_⟩, ?_, fun h => ?_⟩
  · exact decide_eq_true (Finset.le_sup (f := id) hF p.2)
  · rintro ⟨g, hg, h⟩
    exact hS ((funext fun n => congrFun (h {n}) ⟨n, by simp [W]⟩ : g = fun _ => true) ▸ hg)
  · exact hS (jd_finite_windows_iff.1 h _ fun F => ⟨_, fin F, fun p hp => decide_eq_true hp⟩)

end Cascade.Agreement.Rejoining.Examples.RestrictedCarrier
