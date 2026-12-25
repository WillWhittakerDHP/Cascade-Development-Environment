import CascadeMemory.ChoiceSystem.Viability.Countdown
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Limits.Types.Images
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Limits of chains of stages

On a countable chain whose images stabilize (`IsMittagLeffler`), nonempty stages have a compatible family
(`nonempty_sections`), and an element of a stage extends to one exactly when it lies in every image
(`exists_section_iff`).  The tails of `ℕ` under inclusion are nonempty stages without a compatible family
(`tails_sections_eq_empty`).

For values in a well-order of regular order type `κ` and horizons that ask for a value at least `γ`, a set
of horizons excludes all values exactly when it has `κ` members (`iInter_Ici_eq_empty_iff`).

In the branching countdown `InfiniteBranching` no state has an admitted successor in the limit
(`succSet_inter_L_eq_empty`), though the root lies in it (`InfiniteBranching.root_in_all`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability.CountableChains

open CategoryTheory Set

universe u

theorem nonempty_sections (F : ℕᵒᵖ ⥤ Type u) [∀ j, Nonempty (F.obj j)] (h : F.IsMittagLeffler) :
    F.sections.Nonempty :=
  have := F.toEventualRanges_nonempty h
  let ⟨s, _⟩ := Limits.Types.surjective_π_app_zero_of_surjective_map
    (Limits.Types.limitConeIsLimit F.toEventualRanges)
    (fun _ => F.surjective_toEventualRanges h _) (Classical.arbitrary _)
  ⟨_, (F.toEventualRangesSectionsEquiv s).2⟩

theorem exists_section_iff (F : ℕᵒᵖ ⥤ Type u) (h : F.IsMittagLeffler) {j : ℕᵒᵖ} (x : F.obj j) :
    (∃ s ∈ F.sections, s j = x) ↔ x ∈ F.eventualRange j := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact F.mem_eventualRange_iff.2 fun i f => ⟨s i, hs f⟩
  · have hs := F.surjective_toEventualRanges h
    have hne (i : ℕᵒᵖ) : Nonempty (F.toEventualRanges.obj i) := by
      obtain hi | hi := le_total i.unop j.unop
      · exact ⟨F.toEventualRanges.map (homOfLE hi).op ⟨x, hx⟩⟩
      · exact ⟨(hs (homOfLE hi).op ⟨x, hx⟩).choose⟩
    have := F.toEventualRanges.toPreimages_nonempty_of_surjective {⟨x, hx⟩} hs (singleton_nonempty _)
    obtain ⟨s, hs⟩ := nonempty_sections _
      ((F.toEventualRanges.isMittagLeffler_of_surjective hs).toPreimages _ {⟨x, hx⟩})
    refine ⟨fun i => (s i).1.1, fun f => congrArg (·.1.1) (hs f), ?_⟩
    exact (by simp : F.map (𝟙 j) (s j).1.1 = (s j).1.1).symm.trans
      (congrArg Subtype.val (mem_iInter.1 (s j).2 (𝟙 j)))

/-- The tails `{m | n ≤ m}` of `ℕ`, with inclusions. -/
def tails : ℕᵒᵖ ⥤ Type where
  obj n := Ici n.unop
  map f := ↾fun m => ⟨m.1, (leOfHom f.unop).trans m.2⟩

theorem tails_sections_eq_empty : (∀ n, Nonempty (tails.obj n)) ∧ tails.sections = ∅ := by
  refine ⟨fun n => ⟨⟨n.unop, mem_Ici.2 le_rfl⟩⟩, eq_empty_of_forall_notMem fun s hs => ?_⟩
  have h (n : ℕ) : (s ⟨n⟩).1 = (s ⟨0⟩).1 := congrArg Subtype.val (hs (homOfLE n.zero_le).op)
  have := (s ⟨(s ⟨0⟩).1 + 1⟩).2
  exact absurd ((mem_Ici.1 this).trans (h _).le) (Nat.not_succ_le_self _)

open Cardinal in
theorem iInter_Ici_eq_empty_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular) (G : Set κ.ord.ToType) :
    ⋂ γ ∈ G, Ici γ = ∅ ↔ #G = κ := by
  constructor
  · intro h
    have hG : IsCofinal G := fun x => by
      by_contra! hx
      exact h.subset (mem_iInter₂.2 fun γ hγ => (hx γ hγ).le)
    refine ((mk_set_le G).trans_eq (mk_ord_toType κ)).antisymm ?_
    simpa [Ordinal.cof_toType, hκ.cof_ord] using Order.cof_le hG
  · refine fun h => eq_empty_of_forall_notMem fun x hx => ?_
    have hlt := mk_Iic_lt x (by simp) (by simpa using hκ.aleph0_le)
    exact (((mk_le_mk_of_subset fun γ hγ => mem_iInter₂.1 hx γ hγ).trans_lt hlt).trans_eq
      (mk_ord_toType κ)).ne h

end Cascade.ChoiceSystem.Viability.CountableChains

namespace Cascade.ChoiceSystem.Viability.Examples.InfiniteBranching

open Predecessor FormedPresents

theorem succSet_inter_L_eq_empty (s : Option (ℕ × ℕ)) : succSet T s ∩ L (viabChoice T) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro (_ | ⟨c, k⟩) ⟨⟨-, _, hst⟩, hL⟩
  · cases s <;> exact hst
  · have := (iter_some (k + 1) c k).1 (Set.mem_iInter.1 hL _)
    omega

end Cascade.ChoiceSystem.Viability.Examples.InfiniteBranching
