import Cascade.Family

/-!
# Correction and the Levi identity

A family of situations is read as the belief set of what holds throughout it.  Admission is then expansion, and a
contraction by `a` is a larger family subject to the basic AGM postulates (`IsContraction`).  Correcting an entry
from `p` to `c`, over the family `Γ₀` of the other conditions, gives `Γ₀` restricted to `c`.  It is a contraction by
`¬ c` followed by expansion by `c` exactly when (i) `Γ₀` has a case of `c` if there is any, and (ii) if `p` and `c` are
compatible over `Γ₀`, then `c` implies `p` there (`correction_isLevi_iff`).  Hence correcting an entry to a content
that is compatible with the old one over `Γ₀`, and does not imply it there, is never a Levi revision of the family.

Withdrawing an entry `p` that nothing was derived from takes `Γ₀` restricted to `p` back to `Γ₀`.  As a contraction by
`p` it always satisfies inclusion, vacuity and recovery.  It satisfies success, and so all the basic postulates, exactly
when `Γ₀` has a case of not-`p` if there is any, that is, when the other conditions do not already entail `p`
(`withdrawal_isContraction_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits.ExactConditions

open Cascade.Family

variable {M : Type}

/-- `Δ` is an admissible result of contracting `Γ` by `a`.  Closure under consequence and indifference to the wording
of `a` need no clause, since beliefs are given by sets of situations. -/
structure IsContraction (Γ : Set M) (a : M → Prop) (Δ : Set M) : Prop where
  inclusion : Γ ⊆ Δ
  vacuity : (∃ m ∈ Γ, ¬ a m) → Δ = Γ
  success : (∃ m, ¬ a m) → ∃ m ∈ Δ, ¬ a m
  recovery : restrict Δ a ⊆ Γ

theorem correction_isLevi_iff (Γ₀ : Set M) (p c : M → Prop) :
    (∃ Δ, IsContraction (restrict Γ₀ p) (fun m => ¬ c m) Δ ∧ restrict Δ c = restrict Γ₀ c) ↔
      ((∃ m, c m) → ∃ m ∈ Γ₀, c m) ∧ ((∃ m ∈ Γ₀, p m ∧ c m) → ∀ m ∈ Γ₀, c m → p m) := by
  constructor
  · rintro ⟨Δ, h, e⟩
    refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm, hp, hc⟩ m' hm' hc' => ?_⟩
    · obtain ⟨m', h1, h2⟩ := h.success ⟨m, not_not.2 hm⟩
      have : m' ∈ restrict Γ₀ c := e ▸ ⟨h1, not_not.1 h2⟩
      exact ⟨m', this⟩
    · rw [h.vacuity ⟨m, ⟨hm, hp⟩, not_not.2 hc⟩] at e
      have : m' ∈ restrict (restrict Γ₀ p) c := e ▸ ⟨hm', hc'⟩
      exact this.1.2
  · rintro ⟨h1, h2⟩
    refine ⟨restrict Γ₀ p ∪ restrict Γ₀ c, ⟨Set.subset_union_left, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨m, hm, hc⟩
      exact Set.union_eq_left.2 fun m' hm' => ⟨hm'.1, h2 ⟨m, hm.1, hm.2, not_not.1 hc⟩ m' hm'.1 hm'.2⟩
    · rintro ⟨m, hm⟩
      obtain ⟨m', h, hc⟩ := h1 ⟨m, not_not.1 hm⟩
      exact ⟨m', .inr ⟨h, hc⟩, not_not.2 hc⟩
    · rintro m ⟨h | h, hc⟩
      · exact h
      · exact absurd h.2 hc
    · ext m
      exact ⟨fun ⟨h, hc⟩ => ⟨h.elim And.left And.left, hc⟩, fun h => ⟨.inr h, h.2⟩⟩

theorem withdrawal_isContraction_iff (Γ₀ : Set M) (p : M → Prop) :
    IsContraction (restrict Γ₀ p) p Γ₀ ↔ ((∃ m, ¬ p m) → ∃ m ∈ Γ₀, ¬ p m) :=
  ⟨fun h => h.success, fun h => ⟨fun _ h => h.1, fun ⟨_, h, h'⟩ => absurd h.2 h', h, fun _ h => h⟩⟩

end Cascade.Histories.Edits.ExactConditions
