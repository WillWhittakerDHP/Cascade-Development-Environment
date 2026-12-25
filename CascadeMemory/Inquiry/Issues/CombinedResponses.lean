import CascadeMemory.Inquiry.Issues.ObstructionBreaking

/-!
# Combining responses

If a combination of responses is acceptable exactly where one of its components is, some combination of a given size is
acceptable throughout a state iff that many resolving parts make up the state (`mem_mentionSome_combined_iff`).
In the triangle any two of the three responses together serve every situation (`Tri_two_responses`).
The triangle is the all-but-one relation on three situations, relabelled (`Tri_iff_allBut`).

If there is a response, every situation accepts one, and the acceptable pairs are the union of `n` rectangles, `n`
resolving states cover the situations (`exists_resolving_cover_of_rectangles`).  Fewer can suffice
(`Organization.Guarantees.pumpTable4_chooseNum`, `pumpTable4_coverNum`). Every situation has to accept something: one
that accepts nothing lies in no resolving state (`MentionSome.singleton_mem_mentionSome_iff`, `mentionSome_down`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.CombinedResponses

open _root_.Inquiry.Resolution MentionSome ObstructionBreaking

theorem mem_mentionSome_combined_iff {X Y κ : Type} (R : X → Y → Prop) (Γ : Set X) :
    Γ ∈ mentionSome (fun x (B : κ → Y) => ∃ j, R x (B j)) ↔
      ∃ C : κ → Set X, (∀ j, C j ∈ mentionSome R) ∧ Γ = ⋃ j, C j := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨fun j => {x ∈ Γ | R x (B j)}, fun j => ⟨B j, fun _ hx => hx.2⟩, ?_⟩
    ext x
    simpa using hB x
  · rintro ⟨C, hC, rfl⟩
    choose B hB using hC
    exact ⟨B, fun x hx => (Set.mem_iUnion.1 hx).imp fun j hj => hB j x hj⟩

theorem exists_resolving_cover_of_rectangles {X Y κ : Type} [Nonempty Y] {R : X → Y → Prop} (hR : ∀ x, ∃ y, R x y)
    {S : κ → Set X} {T : κ → Set Y} (h : ∀ x y, R x y ↔ ∃ j, x ∈ S j ∧ y ∈ T j) :
    ∃ C : κ → Set X, (∀ j, C j ∈ mentionSome R) ∧ Set.univ = ⋃ j, C j := by
  refine (mem_mentionSome_combined_iff R Set.univ).1 ⟨fun j => Classical.epsilon (· ∈ T j), fun x _ => ?_⟩
  obtain ⟨y, hy⟩ := hR x
  obtain ⟨j, hx, hy⟩ := (h x y).1 hy
  exact ⟨j, (h _ _).2 ⟨j, hx, Classical.epsilon_spec (p := (· ∈ T j)) ⟨y, hy⟩⟩⟩

theorem Tri_two_responses {a b : Fin 3} (h : a ≠ b) (m : Fin 3) : Tri m a ∨ Tri m b := by
  revert a b m; decide

theorem Tri_iff_allBut (m a : Fin 3) : Tri m a ↔ AllBut (m + 2) a := by
  unfold AllBut; revert m a; decide

theorem mem_mentionSome_Tri_iff (Γ : Set (Fin 3)) : Γ ∈ mentionSome Tri ↔ Γ ≠ Set.univ := by
  refine ⟨fun h e => Tri_univ_not_mem (e ▸ h), fun h => ?_⟩
  exact Tri_univ_obstruction.1.2 Γ (Set.ssubset_univ_iff.2 h)

end Cascade.Inquiry.Issues.CombinedResponses
