import Research.CrossedCuts

/-!
# How many cases distinguish two fixed cuts? — the critic's re-check

This file was a verbatim copy (for independent re-check by B061 critic-1) of
companion-crossed-cuts Research/CrossedCuts.lean, with one addition.  The copied
declarations are those of `Research/CrossedCuts.lean`, which this file now imports;
what remains here is the critic's addition (`three_cases_anti`) and the axiom audit.
-/
namespace CrossedCuts

variable {A B C D : Type}

/-- Critic addition: the anti-diagonal case {b,c} by relabelling (swap the two
column blocks: a ↔ b, c ↔ d). Flips at a coordinate of cell b and of cell c. -/
theorem three_cases_anti (f : A → B → Bool) (g : C → D → Bool) (p : A → C → Bool)
    (q : B → D → Bool) (b₀ b₁ b₂ : B) (a₀ a₁ : A) (d₀ d₁ : D) (c₀ c₁ c₂ : C)
    (h₀ : colOr p q a₀ b₀ c₂ d₁ = false) (h₁ : colOr p q a₀ b₁ c₂ d₁ = true)
    (h₂ : colOr p q a₁ b₂ c₀ d₀ = false) (h₃ : colOr p q a₁ b₂ c₁ d₀ = true) :
    (colOr p q a₁ b₀ c₀ d₁, colOr p q a₁ b₀ c₁ d₁, colOr p q a₁ b₁ c₀ d₁)
        = (false, true, true) ∧
    (rowAnd f g a₁ b₀ c₀ d₁, rowAnd f g a₁ b₀ c₁ d₁, rowAnd f g a₁ b₁ c₀ d₁)
        ≠ (false, true, true) := by
  have := three_cases (A := B) (B := A) (C := D) (D := C)
    (fun b a => f a b) (fun d c => g c d) (fun b d => q b d) (fun a c => p a c)
    b₀ b₁ b₂ a₀ a₁ d₀ d₁ c₀ c₁ c₂
    (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [colOr, Bool.or_comm] at h₀ h₁ h₂ h₃ ⊢ <;> assumption)
  simpa [Triple, colOr, rowAnd, Bool.or_comm, Bool.and_comm] using this

end CrossedCuts

#print axioms CrossedCuts.three_cases
#print axioms CrossedCuts.three_cases_anti
#print axioms CrossedCuts.Sharp.decisive
#print axioms CrossedCuts.Sharp.two_insufficient
#print axioms CrossedCuts.Sharp.adaptive_two
