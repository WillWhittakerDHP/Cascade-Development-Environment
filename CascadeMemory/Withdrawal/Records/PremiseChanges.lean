import Cascade.Support

/-!
# Replacing a premise, and weaker statements after a withdrawal

A premise here is the set of situations it admits.  Withdrawing premises never adds an exclusion
(`Cascade.Support.fam_anti`); replacing one can (`correction_excludes`).  After a withdrawal a statement that is no
longer settled may leave a weaker one settled or not, and its own status before and after does not determine which
(`status_misses_weaker`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Records

open Support (fam Excludes)

theorem correction_excludes :
    let excludes := Excludes Set.univ (fun (p : Set Bool) m => m ∈ p) id {false}
    ¬ excludes {Set.univ} ∧ excludes ({Set.univ} \ {Set.univ} ∪ {{true}}) := by
  simp [Excludes, fam]

theorem status_misses_weaker :
    let F := fam Set.univ (fun (p : Set (Fin 3)) m => m ∈ p)
    let p : Set (Fin 3) := {0}
    let p' : Set (Fin 3) := {0, 1}
    F {p, p'} = p ∧ F {p} = p ∧
      (¬ F ({p, p'} \ {p}) ⊆ p ∧ ¬ Disjoint (F ({p, p'} \ {p})) p) ∧
      (¬ F ({p} \ {p}) ⊆ p ∧ ¬ Disjoint (F ({p} \ {p})) p) ∧
      F ({p, p'} \ {p}) ⊆ p' ∧ ¬ F ({p} \ {p}) ⊆ p' := by
  intro F p p'
  have hne : p' ≠ p := fun h => absurd (h ▸ (by simp [p'] : (1 : Fin 3) ∈ p')) (by simp [p])
  have e : ({p, p'} : Set (Set (Fin 3))) \ {p} = {p'} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, h ▸ hne⟩⟩
  have h₁ : F {p'} = p' := by ext; simp [F, fam]
  have h₀ : F ({p} \ {p}) = Set.univ := by ext; simp [F, fam]
  rw [e, h₁, h₀]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, subset_rfl, ?_⟩
  · ext; simp +contextual [F, fam, p, p']
  · ext; simp [F, fam]
  · exact fun h => absurd (h (.inr rfl : (1 : Fin 3) ∈ p')) (by simp [p])
  · exact Set.not_disjoint_iff.2 ⟨0, by simp [p'], rfl⟩
  · exact fun h => absurd (h (Set.mem_univ 1)) (by simp [p])
  · simp [p]
  · exact fun h => absurd (h (Set.mem_univ 2)) (by simp [p'])

end Cascade.Withdrawal.Records
