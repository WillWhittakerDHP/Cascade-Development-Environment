import Mathlib.Data.Set.Basic

/-!
# Four strengths of a behavioural claim

A behaviour `B m o` is read over a family `Γ` of accounts and a set `O` of operating conditions.  Permission: some
account shows it under some condition.  Existence: every account shows it under some condition.  Guaranteed
performance: one condition brings it about on every account.  Necessity: every account shows it under every
condition.  For nonempty `Γ` and `O` each follows from the next (`strengths_chain`), and no step reverses
(`strengths_strict`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.OperatingConditions

theorem strengths_chain {M C : Type} {Γ : Set M} {O : Set C} (hΓ : Γ.Nonempty) (hO : O.Nonempty)
    (B : M → C → Prop) :
    ((∀ m ∈ Γ, ∀ o ∈ O, B m o) → ∃ o ∈ O, ∀ m ∈ Γ, B m o) ∧
    ((∃ o ∈ O, ∀ m ∈ Γ, B m o) → ∀ m ∈ Γ, ∃ o ∈ O, B m o) ∧
    ((∀ m ∈ Γ, ∃ o ∈ O, B m o) → ∃ m ∈ Γ, ∃ o ∈ O, B m o) :=
  ⟨fun h => hO.imp fun o ho => ⟨ho, fun m hm => h m hm o ho⟩,
    fun ⟨o, ho, h⟩ m hm => ⟨o, ho, h m hm⟩, fun h => hΓ.imp fun m hm => ⟨hm, h m hm⟩⟩

theorem strengths_strict :
    (∃ B : Bool → Bool → Bool, (∃ o, ∀ m, B m o) ∧ ¬ ∀ m o, B m o) ∧
    (∃ B : Bool → Bool → Bool, (∀ m, ∃ o, B m o) ∧ ¬ ∃ o, ∀ m, B m o) ∧
    ∃ B : Bool → Bool → Bool, (∃ m o, B m o) ∧ ¬ ∀ m, ∃ o, B m o :=
  ⟨⟨fun _ o => o, by decide⟩, ⟨fun m o => m == o, by decide⟩, fun m _ => m, by decide⟩

end Cascade.Answer.Field.OperatingConditions
