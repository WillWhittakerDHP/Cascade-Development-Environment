import Research.B006.ExperimentOrder

/-!
# B006 critic-1 probe of `B006.ExperimentOrder` (e5f31e4)

`∅ ∈ I` is redundant as soon as the situation type `M` is inhabited (then `O₂` is inhabited,
`v` being a function out of `M`). So `empty_mem_needed` lives only at `M = Empty`.
-/

namespace B006.Critic

open Cascade.Observation Inquiry.Resolution B006.ExperimentOrder

/-- The instance of `B006.ExperimentOrder.down_order_iff_resolves` at an inhabited `M`. -/
example {M O₁ O₂ : Type} [Nonempty M] (Γ : Set M) (u : M → O₁)
    (v : M → O₂) :
    (∀ I : Issue M, (∀ s t, t ⊆ s → s ∈ I → t ∈ I) →
        ResolvesIssue Γ v I → ResolvesIssue Γ u I) ↔ Resolves Γ u v := by
  haveI : Nonempty O₂ := ⟨v (Classical.arbitrary M)⟩
  exact down_order_iff_resolves Γ u v

end B006.Critic
