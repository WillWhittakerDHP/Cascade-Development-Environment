import CascadeMemory.Inquiry.Issues.ObstructionBreaking

/-!
# Answers that hedge

Each situation has one true answer, and a response is a set of at most `k` answers, acceptable where it contains the
true one.  A state then resolves iff it leaves at most `k` answers, and the obstructions are the sets of `k + 1`
situations with pairwise different answers: pairs for single answers, triples once `A or B` is admitted.  If a response
acceptable everywhere (`undetermined`) is admitted as well, every state resolves.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.DisjunctiveAnswers

open _root_.Inquiry.Resolution MentionSome

variable {W A : Type}

/-- The states throughout which one set of at most `k` answers contains the true answer.  (The empty set is allowed; it
is acceptable nowhere, and matters only to the empty state, when `k = 0` or there are no answers.) -/
def hedgedIssue (k : ℕ) (q : W → A) : Issue W := mentionSome fun w (H : {H : Set A // H.encard ≤ k}) => q w ∈ H.1

theorem mem_hedgedIssue_iff (k : ℕ) (q : W → A) (Γ : Set W) : Γ ∈ hedgedIssue k q ↔ (q '' Γ).encard ≤ k :=
  ⟨fun ⟨H, h⟩ => (Set.encard_le_encard (Set.image_subset_iff.2 h)).trans H.2,
    fun h => ⟨⟨_, h⟩, fun _ hw => Set.mem_image_of_mem q hw⟩⟩

theorem hedgedIssue_obstruction_iff (k : ℕ) (q : W → A) (S : Set W) :
    IsObstruction (hedgedIssue k q) S ↔ Set.InjOn q S ∧ S.encard = k + 1 := by
  simp only [IsObstruction, mem_hedgedIssue_iff, not_le]
  constructor
  · rintro ⟨hS, h⟩
    have hd {x : W} (hx : x ∈ S) := h (S \ {x}) (Set.sdiff_singleton_ssubset.2 hx)
    have hq : Set.InjOn q S := fun x hx y hy hxy => by
      by_contra hne
      refine (hd hx).not_gt (hS.trans_le (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzx : z = x
      exacts [⟨y, ⟨hy, fun e => hne e.symm⟩, by rw [hzx, hxy]⟩, ⟨z, ⟨hz, hzx⟩, rfl⟩]
    rw [hq.encard_image] at hS
    obtain ⟨x, hx⟩ : S.Nonempty := Set.encard_pos.1 (pos_of_gt hS)
    have h1 := hd hx
    rw [(hq.mono Set.sdiff_subset).encard_image] at h1
    refine ⟨hq, le_antisymm ?_ (Order.add_one_le_of_lt hS)⟩
    rw [← Set.encard_sdiff_singleton_add_one hx]
    gcongr
  · rintro ⟨hq, hS⟩
    have hf : S.Finite := Set.encard_ne_top_iff.1 (by rw [hS]; exact_mod_cast ENat.coe_ne_top (k + 1))
    refine ⟨by rw [hq.encard_image, hS]; exact_mod_cast k.lt_succ_self, fun T hT => ?_⟩
    have := (hf.subset hT.subset).encard_lt_encard hT
    rw [hS] at this
    exact (Set.encard_image_le q T).trans (Order.le_of_lt_add_one this)

end Cascade.Inquiry.Issues.DisjunctiveAnswers
