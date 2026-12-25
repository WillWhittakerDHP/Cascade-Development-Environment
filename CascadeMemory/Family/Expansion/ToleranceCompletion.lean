import CascadeMemory.Family.Expansion.ConsequentialRefinement

/-!
# Completion when readings are told apart only up to a tolerance

A tolerance `τ` on readings says which of them cannot be told apart; it need not be transitive.  `(s, o)` resolves `q`
up to tolerances iff `o` separates every pair confused up to `τ` (`resolvesUpTo_pair_iff`).  A completion need not
tell apart the situations that only a chain of indistinguishable readings joins: on three situations with readings
`0`, `1`, `2`, told apart when they differ by more than one, an exact two-valued `o` completes the reading, while
under a transitive relation that contains the tolerance only an injective `o` does (`tolerance_not_partition`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Refinement

variable {M B C A : Type}

/-- `x, y` are **confused up to `τ`** by `s` for `q` on `Γ`: both in the family, with `s`-readings that `τ`
does not tell apart and different answers.  With equality for `τ` this is `Confused`. -/
def ConfusedUpTo (Γ : Set M) (τ : B → B → Prop) (s : M → B) (q : M → A) (x y : M) : Prop :=
  x ∈ Γ ∧ y ∈ Γ ∧ τ (s x) (s y) ∧ q x ≠ q y

/-- `s` **resolves `q` on `Γ` up to `τ`**: situations whose readings `τ` does not tell apart have the same
answer.  With equality for `τ` this is `Cascade.Observation.Resolves`. -/
def ResolvesUpTo (Γ : Set M) (τ : B → B → Prop) (s : M → B) (q : M → A) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, τ (s x) (s y) → q x = q y

theorem resolvesUpTo_pair_iff {Γ : Set M} {τ : B → B → Prop} {σ : C → C → Prop} {s : M → B} {o : M → C}
    {q : M → A} :
    ResolvesUpTo Γ (fun a b => τ a.1 b.1 ∧ σ a.2 b.2) (fun m => (s m, o m)) q ↔
      ∀ x y, ConfusedUpTo Γ τ s q x y → ¬ σ (o x) (o y) :=
  ⟨fun h x y ⟨hx, hy, hs, hq⟩ ho => hq (h x hx y hy ⟨hs, ho⟩),
    fun h x hx y hy ⟨hs, ho⟩ => by_contra fun hq => h x y ⟨hx, hy, hs, hq⟩ ho⟩

theorem tolerance_not_partition :
    let near : Fin 3 → Fin 3 → Prop := fun a b => a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1
    ResolvesUpTo Set.univ (fun a b => near a.1 b.1 ∧ a.2 = b.2) (fun m => (m, decide (m = 1))) id ∧
    ∀ τ : Fin 3 → Fin 3 → Prop, (∀ a b, near a b → τ a b) → (∀ a b c, τ a b → τ b c → τ a c) →
      ∀ (C : Type) (o : Fin 3 → C),
        ResolvesUpTo Set.univ (fun a b => τ a.1 b.1 ∧ a.2 = b.2) (fun m => (m, o m)) id →
          Function.Injective o := by
  refine ⟨fun x _ y _ h => by revert x y; decide, fun τ hτ ht C o h x y hxy => h x trivial y trivial ⟨?_, hxy⟩⟩
  exact ht x 1 y (hτ _ _ (by clear hxy; revert x; decide)) (hτ _ _ (by clear hxy; revert y; decide))

end Cascade.Family.Expansion.Refinement
