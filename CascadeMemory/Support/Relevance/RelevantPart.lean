import CascadeMemory.Withdrawal.Exclusion

/-!
# An exclusion depends only on the relevant premises

In a minimal-ground complete catalogue (every finite one, and every one when finitely many situations are to be
excluded) a part of the catalogue excludes exactly when its relevant premises do.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Withdrawal

theorem excludes_iff_inter_relevant {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}
    {S C : Set P} (hc : MinComplete (Excluding base prem q X) C) (hS : S ⊆ C) :
    Excludes base prem q X S ↔ Excludes base prem q X (S ∩ {p | Relevant base prem q X C p}) := by
  refine ⟨fun h => ?_, fun h => h.mono Set.inter_subset_left⟩
  obtain ⟨T, hT, hTS⟩ := (excludes_sub_iff hc hS).1 h
  exact hT.2.1.mono fun p hp => ⟨hTS hp, T, hT, hp⟩

end Cascade.Support.Relevance
