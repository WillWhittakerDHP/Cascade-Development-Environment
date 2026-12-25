import CascadeMemory.Withdrawal.PremiseTopology
import Mathlib.Logic.Function.DependsOn

/-!
# Exclusions of a compact set of situations

If the situations answering in `X` form a compact set and every premise holds on a closed set, each exclusion of `X`
already follows from finitely many of its premises (`compact_excluding_of_isCompact`).  So it does when a situation is
an assignment of values from finite types, those answering in `X` form a closed set of the product of discrete spaces,
and each premise depends on finitely many coordinates (`compact_excluding_of_dependsOn`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

theorem compact_excluding_of_isCompact {M A P : Type} [TopologicalSpace M] {base : Set M} {prem : P → M → Prop}
    {q : M → A} {X : Set A} (hB : IsCompact {m | m ∈ base ∧ q m ∈ X}) (hp : ∀ p, IsClosed {m | prem p m}) :
    Compact (Excluding base prem q X) := fun _ hS =>
  have := isCompact_iff_compactSpace.1 hB
  let ⟨T, hT, h⟩ := exists_finite_support_of_compactSpace (fun p _ => (hp p).preimage continuous_subtype_val) hS
  ⟨T, h.1, hT, h.2.1⟩

theorem compact_excluding_of_dependsOn {I A P : Type} {V : I → Type} [∀ i, Finite (V i)]
    [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)] {base : Set (∀ i, V i)} {prem : P → (∀ i, V i) → Prop}
    {q : (∀ i, V i) → A} {X : Set A} (hB : IsClosed {m | m ∈ base ∧ q m ∈ X})
    (hp : ∀ p, ∃ s : Finset I, DependsOn (prem p) s) : Compact (Excluding base prem q X) := by
  refine compact_excluding_of_isCompact hB.isCompact fun p => ?_
  obtain ⟨s, hs⟩ := hp p
  have : {m | prem p m} = s.restrict ⁻¹' (s.restrict '' {m | prem p m}) := by
    refine (Set.subset_preimage_image ..).antisymm ?_
    rintro m ⟨m', hm', h⟩
    exact (hs fun i hi => congrFun h ⟨i, hi⟩).mp hm'
  rw [this]
  exact (isClosed_discrete _).preimage (Finset.continuous_restrict s)

end Cascade.Withdrawal
