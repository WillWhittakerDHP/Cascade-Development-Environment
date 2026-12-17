import Research.B034.DirectedReach

/-!
# The consequence law recovered by observation is reflexive (B034, critic-1)

`redundant_iff_reach` recovers `ReflTransGen` as the consequence law of the addition
repertoire.  In particular every loop is a consequence of the empty network: adding a loop
is invisible in every overlay context, and no keep-then-overlay test detects a loop.
So the observationally grounded reachability law puts loops in `cl ∅`, like identification
on ordered pairs, and unlike `ConsequenceExchange.Reach.cl` (TransGen).
-/

namespace RouteDiscussion

variable {V : Type*}

theorem loop_redundant (G : Graph V) (x : V) (K : Graph V) :
    allConnected (overlay (add G x x) K) ↔ allConnected (overlay G K) :=
  (redundant_iff_reach G x x).2 .refl K

/-- No keep-mask-then-overlay observation distinguishes a network from its loop-free part. -/
theorem loops_invisible (G D K : Graph V) :
    allConnected (overlay (keep G D) K) ↔
      allConnected (overlay (keep (fun i j => G i j ∧ i ≠ j) D) K) := by
  have key : ∀ i j, reach (overlay (keep G D) K) i j →
      reach (overlay (keep (fun i j => G i j ∧ i ≠ j) D) K) i j := by
    intro i j h
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      rename_i b c _
      by_cases hbc : b = c
      · subst hbc; exact ih
      · rcases e with ⟨g, d⟩ | k
        · exact ih.tail (Or.inl ⟨⟨g, hbc⟩, d⟩)
        · exact ih.tail (Or.inr k)
  have back : ∀ i j, reach (overlay (keep (fun i j => G i j ∧ i ≠ j) D) K) i j →
      reach (overlay (keep G D) K) i j := by
    intro i j h
    refine Relation.ReflTransGen.mono ?_ i j h
    rintro a b (⟨⟨g, -⟩, d⟩ | k)
    · exact Or.inl ⟨g, d⟩
    · exact Or.inr k
  exact ⟨fun h u v => key u v (h u v), fun h u v => back u v (h u v)⟩

end RouteDiscussion
