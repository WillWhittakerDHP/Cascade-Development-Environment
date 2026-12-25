import CascadeMemory.Organization.CellScope.CompletionVerdicts

/-!
# Stability under listing more bearers and filling entries together

On the class-blob fragment a verdict survives every completion of a classification exactly when it survives finitely
many: those that change undecided entries of listed candidates at the classes read, and give the unlisted candidates
an assignment over these classes (`completion_stable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

theorem completion_stable_iff (D : ℕ → ℕ → Prop) (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    (∀ S', Completion D S S' →
      semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q) ↔
    ∀ T ⊆ readClasses S I q ×ˢ I.toA.candBearers.toFinset, (∀ e ∈ T, ¬ D e.1 e.2) →
      ∀ α : (unlistedCands S I).toFinset → Option (readClasses S I q → Bool),
        semanticAnswer { I with org := (extend (changeEntries S T) (unlistedCands S I) (assignOn α)).org } q =
          semanticAnswer { I with org := S.org } q := by
  constructor
  · intro h T hT hD α
    obtain ⟨S', hS', e⟩ := (mem_completionVerdicts_iff D S I q hk _).2 ⟨T, hT, hD, α, rfl⟩
    exact e.symm.trans (h S' hS')
  · intro h S' hS'
    obtain ⟨T, hT, hD, α, e⟩ := (mem_completionVerdicts_iff D S I q hk _).1 ⟨S', hS', rfl⟩
    exact e.symm.trans (h T hT hD α)

end Cascade.Organization.CellScope.Listing
