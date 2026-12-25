import CascadeMemory.Withdrawal.Partners.Limits

/-!
# Total left sides: refinement is union-closure plus `univ`

For total left sides (`∀ u, ∃ t, L u t`) on a nonempty reading type, agreement of hitting profiles on `𝒮` forces
agreement on `𝒮'` iff every `S' ∈ 𝒮'` is a union of members of `𝒮` or is `univ` (`profileEq_imp_iff_total`), that is,
a union of members of `𝒮` and `univ` (`mem_unionClosure_insert_univ_iff`).  For
arbitrary relations `univ` is not forced, and for total ones a proper subset need not be (`total_needs_less`).
-/

namespace Cascade.Withdrawal.Partners.Total

open Set Partners
open FutureTests.Calculus (Hit hit_iff_covered)

variable {U T : Type*}

/-! A left side `L` is total when every reading relates to some interface value:
`Relator.LeftTotal L`, that is `∀ u, ∃ t, L u t`. -/

theorem mem_unionClosure_insert_univ_iff {𝒮 : Set (Set T)} {S : Set T} :
    S ∈ UnionClosure (insert univ 𝒮) ↔ S ∈ UnionClosure 𝒮 ∨ S = univ := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    by_cases hu : univ ∈ F
    · right
      exact eq_univ_of_univ_subset (subset_sUnion_of_mem hu)
    · left
      refine ⟨F, fun A hA => ?_, rfl⟩
      rcases hF hA with h | h
      · exact absurd (h ▸ hA) hu
      · exact h
  · rintro (⟨F, hF, rfl⟩ | rfl)
    · exact ⟨F, hF.trans (subset_insert _ _), rfl⟩
    · exact ⟨{univ}, singleton_subset_iff.2 (mem_insert _ _), (sUnion_singleton _).symm⟩

theorem mem_unionClosure_or_univ_of_forall_total [Nonempty U] {𝒮 : Set (Set T)} {S : Set T}
    (h : ∀ L L' : U → T → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq 𝒮 L L' →
      ∀ u, (Hits L u S ↔ Hits L' u S)) :
    S ∈ UnionClosure 𝒮 ∨ S = univ := by
  rw [← mem_unionClosure_insert_univ_iff, mem_unionClosure_iff_covered, ← hit_iff_covered]
  intro D E e
  have ne : D.Nonempty ↔ E.Nonempty := by simpa [Hit, Set.Nonempty] using e univ (mem_insert _ _)
  by_cases hD : D.Nonempty
  · exact h (fun _ => (· ∈ D)) (fun _ => (· ∈ E)) (fun _ => hD) (fun _ => ne.1 hD)
      (fun _ A hA => e A (mem_insert_of_mem _ hA)) (Classical.arbitrary U)
  · exact iff_of_false (fun ⟨x, hx, _⟩ => hD ⟨x, hx⟩) fun ⟨x, hx, _⟩ => hD (ne.2 ⟨x, hx⟩)

theorem profileEq_imp_iff_total [Nonempty U] (𝒮 𝒮' : Set (Set T)) :
    (∀ L L' : U → T → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq 𝒮 L L' →
        ProfileEq 𝒮' L L') ↔
      ∀ S' ∈ 𝒮', S' ∈ UnionClosure 𝒮 ∨ S' = univ := by
  constructor
  · intro h S' hS'
    exact mem_unionClosure_or_univ_of_forall_total
      (fun L L' hL hL' hp u => h L L' hL hL' hp u S' hS')
  · intro h L L' hL hL' hp
    refine profileEq_of_subset_unionClosure (𝒮 := insert univ 𝒮) ?_
      (Limits.total_univ_free 𝒮 L L' hL hL' hp)
    intro S' hS'
    exact mem_unionClosure_insert_univ_iff.2 (h S' hS')

theorem total_needs_less :
    (∀ L L' : Unit → Bool → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq ∅ L L' →
        ProfileEq {univ} L L') ∧
      (univ : Set Bool) ∉ UnionClosure (∅ : Set (Set Bool)) ∧
      ¬ (∀ L L' : Unit → Bool → Prop, ProfileEq ∅ L L' → ProfileEq {univ} L L') ∧
      ¬ (∀ L L' : Unit → Bool → Prop, Relator.LeftTotal L → Relator.LeftTotal L' → ProfileEq ∅ L L' →
        ProfileEq {{true}} L L') := by
  have hnot : (univ : Set Bool) ∉ UnionClosure (∅ : Set (Set Bool)) := by
    rintro ⟨F, hF, hU⟩
    rw [subset_empty_iff] at hF
    subst hF
    have : true ∈ ⋃₀ (∅ : Set (Set Bool)) := hU ▸ trivial
    simp at this
  refine ⟨?_, hnot, ?_, ?_⟩
  · exact (profileEq_imp_iff_total _ _).2 (by rintro S' rfl; exact Or.inr rfl)
  · intro h
    have := h (fun _ _ => True) (fun _ _ => False) (by intro u S hS; exact absurd hS id)
      () univ rfl
    simp [Hit] at this
  · intro h
    have := (profileEq_imp_iff_total _ _).1 h {true} rfl
    rcases this with hm | he
    · obtain ⟨F, hF, hU⟩ := hm
      rw [subset_empty_iff] at hF
      subst hF
      have : true ∈ ⋃₀ (∅ : Set (Set Bool)) := hU ▸ rfl
      simp at this
    · have : false ∈ ({true} : Set Bool) := he ▸ trivial
      simp at this

end Cascade.Withdrawal.Partners.Total
