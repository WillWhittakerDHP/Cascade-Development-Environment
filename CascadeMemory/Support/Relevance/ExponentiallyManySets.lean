import CascadeMemory.Support.Relevance.QuestionRelevance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Few members, exponentially many minimal determining sets

Whether one of finitely many coordinates is relevant over a listed family is found by at most one determination test
for each pair of members (`pRelevant_iff_pairFlip`). The minimal determining sets, which are the minimal transversals
of the violation sets of the pair catalogue (`pSupport_iff`, `Transversals.isSupport_iff_minimal_transversal`), can be
exponentially many: `n + 1` members can have `2 ^ n` (`ncard`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance.Limits.CoordinatePairs

/-- Two coordinates for each `j`; the member `some j` has both of its own on, and `none` has none on. -/
def member {J : Type} (o : Option J) (p : J × Bool) : Prop := o = some p.1

variable {J : Type}

theorem determines_iff {S : Set (J × Bool)} :
    Determines (Set.range (member (J := J))) (fun x => ∃ p, x p) S ↔ ∀ j, ∃ b, (j, b) ∈ S := by
  have hs (j : J) : ∃ p, member (some j) p := ⟨(j, true), rfl⟩
  have hn : ¬ ∃ p, member (none : Option J) p := by simp [member]
  constructor
  · intro h j
    by_contra! hj
    refine hn ((h _ ⟨some j, rfl⟩ _ ⟨none, rfl⟩ ?_).mp (hs j))
    rintro ⟨k, b⟩ hk
    have : j ≠ k := fun e => hj b (e ▸ hk)
    simp [member, this]
  · rintro h _ ⟨_ | j, rfl⟩ _ ⟨_ | k, rfl⟩ ha
    · rfl
    · obtain ⟨b, hb⟩ := h k
      simpa [member] using ha _ hb
    · obtain ⟨b, hb⟩ := h j
      simpa [member] using ha _ hb
    · exact propext ⟨fun _ => hs k, fun _ => hs j⟩

theorem minDet_iff {S : Set (J × Bool)} :
    MinDet (Set.range (member (J := J))) (fun x => ∃ p, x p) S ↔ ∃ c : J → Bool, S = {p | p.2 = c p.1} := by
  simp only [MinDet, determines_iff]
  constructor
  · rintro ⟨h, hm⟩
    choose c hc using h
    have hs : {p : J × Bool | p.2 = c p.1} ⊆ S := by rintro ⟨j, _⟩ (rfl : _ = c j); exact hc j
    exact ⟨c, by_contra fun hne => hm _ (hs.ssubset_of_ne (Ne.symm hne)) fun j => ⟨c j, rfl⟩⟩
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => ⟨c j, rfl⟩, fun T hT h => hT.2 ?_⟩
    rintro ⟨j, _⟩ (rfl : _ = c j)
    obtain ⟨b, hb⟩ := h j
    exact (hT.1 hb : b = c j) ▸ hb

theorem ncard [Fintype J] :
    (Set.range (member (J := J))).ncard = Fintype.card J + 1 ∧
      {S | MinDet (Set.range (member (J := J))) (fun x => ∃ p, x p) S}.ncard = 2 ^ Fintype.card J := by
  classical
  constructor
  · rw [Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_option]
    intro o o' h
    have h (j : J) : o = some j ↔ o' = some j := iff_of_eq (congrFun h (j, true))
    exact Option.ext h
  · have : {S | MinDet (Set.range (member (J := J))) (fun x => ∃ p, x p) S} =
        Set.range fun (c : J → Bool) => {p : J × Bool | p.2 = c p.1} := by
      ext S; exact minDet_iff.trans (by simp only [Set.mem_range, eq_comm])
    rw [this, Set.ncard_range_of_injective]
    · simp
    · exact fun c d h => funext fun j => (Set.ext_iff.1 h (j, c j)).1 rfl

end Cascade.Support.Relevance.Limits.CoordinatePairs
