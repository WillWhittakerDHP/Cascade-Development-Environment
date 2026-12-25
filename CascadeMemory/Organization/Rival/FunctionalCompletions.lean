import CascadeMemory.Organization.Rival.PossibleAnswers.ShapeCriterion

/-!
# Functionality of the connection does not make the translation complete

A completion of the translated presentation may have a leaf in the open interior that no connection reaches; in a
translated situation the only leaf there is the landing.  So for every premise set some completion with exactly one
connection, hence at most one from each leaf, satisfies a positive existential sentence that no translated situation
satisfies (`exists_functional_completion`).  Homomorphisms preserve such sentences, so it is not even homomorphically
equivalent to one.
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.PossibleAnswers
open Cascade.Language Cascade.Language.Completions _root_.Organization.Language _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

theorem exists_functional_completion (T : Prem) : ∃ (G : Comp) (φ : Formula compSig),
    (τ T).Completes G ∧ (∃! e, e ∈ G.E) ∧
    sat (compInterp (τ T) G) Assign.empty atMostOneOut ∧ φ.PosEx ∧ sat (compInterp (τ T) G) Assign.empty φ ∧
    ∀ s ∈ ΓT T, ¬ sat (compInterp (τ T) (J s)) Assign.empty φ := by
  let G : Comp := ⟨[1, 10, 11, 200], fun x => if x = 1 then some 1 else if x = 10 then some 3 else if x = 11 then some 4
    else if x = 200 then some 5 else none, [(1, 11)]⟩
  let φ : Formula compSig := .ex 0 .leaf (.ex 1 .leaf (.ex 2 .leaf
    (.and (.rel .edge [.var 0, .var 1]) (.and (.rel (.den 4) [.var 1]) (.rel (.den 5) [.var 2])))))
  have hφ : φ.PosEx := by simp [φ, Formula.PosEx]
  refine ⟨G, φ, ((τ T).completesB_iff G).1 ?_, by simp [G],
    (sat_atMostOneOut_iff _ _).2 (by dsimp only [G]; decide), hφ, ?_, ?_⟩
  · obtain ⟨a, b, c, d⟩ := T
    revert a b c d; decide
  · rw [← table_exact, ← Formula.eval_iff]
    obtain ⟨a, b, c, d⟩ := T
    revert a b c d; decide
  · have := mt (possible_iff_shapes T hφ).1 (by
      simp only [← table_exact, ← Formula.eval_iff]
      obtain ⟨a, b, c, d⟩ := T
      revert a b c d; decide)
    exact fun s hs h => this ⟨s, hs, h⟩

end Cascade.Organization.Rival.PossibleAnswers
