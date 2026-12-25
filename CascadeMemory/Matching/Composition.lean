import CascadeMemory.Matching.Assignment

/-!
# Matching · composition through a middle region

Assignments compose through a middle region (`assignment_compVia`).  A composite can be a matching when the first factor
is not an assignment and leaves a middle point unreached, and the second leaves a middle point without a target
(`composite_matching_neither_coverage`).
-/

namespace Cascade.Matching
open _root_.Organization.Lift

variable {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {U : Set A} {V : Set B} {W : Set C}

theorem assignment_compVia (h₁ : Assignment R U V) (h₂ : Assignment S V W) :
    Assignment (compVia R S V) U W := by
  obtain ⟨f, hf, hR⟩ := h₁
  obtain ⟨g, hg, hS⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun a => ⟨(f a).1, (f a).2, hR a, hS (f a)⟩⟩

theorem composite_matching_neither_coverage :
    let R : Fin 2 → Fin 2 → Prop := fun _ b => b = 0
    let S : Fin 2 → Fin 2 → Prop := fun b _ => b = 0
    Matching (compVia R S Set.univ) Set.univ Set.univ ∧ ¬ Assignment R Set.univ Set.univ ∧
      ¬ CovR R Set.univ Set.univ ∧ ¬ Cov S Set.univ Set.univ := by
  refine ⟨⟨id, Function.bijective_id, fun _ => ⟨0, trivial, rfl, rfl⟩⟩, ?_, fun h => ?_, fun h => ?_⟩
  · rintro ⟨f, hf, hR⟩
    have h := hf (Subtype.ext ((hR ⟨0, trivial⟩).trans (hR ⟨1, trivial⟩).symm))
    exact absurd (congrArg Subtype.val h) (by decide)
  · obtain ⟨_, -, h⟩ := h 1 trivial; exact absurd h (by decide)
  · obtain ⟨_, -, h⟩ := h 1 trivial; exact absurd h (by decide)

end Cascade.Matching
