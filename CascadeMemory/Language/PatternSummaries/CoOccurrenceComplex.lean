import CascadeMemory.Language.PatternSummaries.Separations

/-!
# The complex of co-occurring properties

The sets of properties found together in one constituent, `down (supp t)`, form a down-closed family, determined by its
maximal members; two descriptions map into each other, with patterns only growing, iff these agree.  For visible
supported tables in general, maps both ways are agreement on positive existential sentences
(`Cascade.Language.Table.homEquiv_iff_posEx`).  A down-closed family is a flag family iff it is the greatest down-closed
family with its members of size at most two (`flag_iff_greatest`).  With at most three properties, the only down-closed
family that is not flag is the hollow triangle, on exactly three (`not_flag_iff`), as for `Separations.pairs`
(`down_supp_pairs`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries

open Finset

variable {F : Type} [Fintype F] [DecidableEq F]

theorem hom_iff_maxPat {X Y : Type} [Fintype X] [Fintype Y] (t : X → Finset F) (u : Y → Finset F) :
    ((∃ f : X → Y, ∀ x, t x ⊆ u (f x)) ∧ ∃ g : Y → X, ∀ y, u y ⊆ t (g y)) ↔ maxPat (supp t) = maxPat (supp u) := by
  rw [← conj_iff_maxPat]
  constructor
  · rintro ⟨⟨f, hf⟩, g, hg⟩ S
    exact ⟨fun ⟨x, h⟩ => ⟨f x, h.trans (hf x)⟩, fun ⟨y, h⟩ => ⟨g y, h.trans (hg y)⟩⟩
  · intro h
    exact ⟨Classical.axiomOfChoice fun x => (h (t x)).1 ⟨x, subset_rfl⟩,
      Classical.axiomOfChoice fun y => (h (u y)).2 ⟨y, subset_rfl⟩⟩

/-- A family of patterns is a flag family if it contains every set whose subsets of size at most two it contains. -/
def IsFlag (K : Finset (Finset F)) : Prop := ∀ S, (∀ U ⊆ S, U.card ≤ 2 → U ∈ K) → S ∈ K

theorem flag_iff_greatest {K : Finset (Finset F)} (hK : IsLowerSet (K : Set (Finset F))) :
    IsFlag K ↔ ∀ L : Finset (Finset F), IsLowerSet (L : Set (Finset F)) →
      (∀ U, U.card ≤ 2 → (U ∈ L ↔ U ∈ K)) → L ⊆ K := by
  constructor
  · exact fun h L hL hLK S hS => h S fun U hU h2 => (hLK U h2).1 (hL hU hS)
  · intro h S hS
    refine h (univ.filter fun S => ∀ U ⊆ S, U.card ≤ 2 → U ∈ K) (fun S T hTS hS => ?_) (fun U h2 => ?_)
      (mem_filter.2 ⟨mem_univ S, hS⟩)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hS ⊢
      exact fun U hU => hS U (hU.trans hTS)
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h U subset_rfl h2, fun h V hV _ => hK hV h⟩

theorem not_flag_iff (hF : Fintype.card F ≤ 3) {K : Finset (Finset F)} (hK : IsLowerSet (K : Set (Finset F))) :
    ¬IsFlag K ↔ Fintype.card F = 3 ∧ K = univ.erase univ := by
  constructor
  · intro h
    simp only [IsFlag, not_forall] at h
    obtain ⟨S, hS, hSK⟩ := h
    have h3 : 2 < S.card := by
      by_contra h2
      exact hSK (hS S subset_rfl (not_lt.1 h2))
    obtain rfl : S = univ := (card_eq_iff_eq_univ S).1 (by have := S.card_le_univ; omega)
    refine ⟨by rw [card_univ] at h3; omega, ext fun U => ?_⟩
    simp only [mem_erase, mem_univ, and_true]
    refine ⟨fun hU e => hSK (e ▸ hU), fun hU => hS U (subset_univ U) ?_⟩
    have := (card_lt_iff_ne_univ U).2 hU
    omega
  · rintro ⟨h3, rfl⟩ h
    refine absurd (h univ fun U _ h2 => mem_erase.2 ⟨?_, mem_univ U⟩) (by simp)
    rintro rfl
    rw [card_univ] at h2
    omega

theorem down_supp_pairs : down (supp Separations.pairs) = univ.erase univ := by decide

end Cascade.Language.PatternSummaries
