import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures

/-!
# Finite obstructions without a common bound

If every unsettled family has an unsettled part with at most `k` members, unsettledness is finitely witnessed
(`KWitnessed.finitary`).  The converse fails for every `k` at once (`exists_finitary_not_kWitnessed`): on `ℕ × ℕ`, let
a family be settled when for no `n` it contains the `n + 2` pairs `(n, 0), …, (n, n + 1)`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures

open _root_.Inquiry.Resolution Issues.ObstructionBreaking

theorem exists_finitary_not_kWitnessed :
    ∃ I : Issue (ℕ × ℕ), IsIssue I ∧ Finitary I ∧ ∀ k, ¬ KWitnessed k I := by
  let block (n : ℕ) : Set (ℕ × ℕ) := (fun i => (n, i)) '' Set.Iic (n + 1)
  have card (n : ℕ) : (block n).encard = n + 1 + 1 := by
    rw [Function.Injective.encard_image (fun a b h => (Prod.mk.inj h).2), Set.encard_eq_coe_toFinset_card]
    simp
  refine ⟨{Γ | ∀ n, ¬ block n ⊆ Γ}, ⟨?_, ?_, ?_⟩, ?_, fun k h => ?_⟩
  · intro n h
    exact (h ⟨0, Nat.zero_le _, rfl⟩ : _)
  · intro s t h hs n hn
    exact hs n (hn.trans h)
  · intro w n h
    have h0 := h ⟨0, Nat.zero_le _, rfl⟩
    have h1 := h ⟨1, Nat.le_add_left 1 n, rfl⟩
    exact absurd (Prod.mk.inj (h0.trans h1.symm)).2 (by decide)
  · intro Γ h
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨block n, hn, (Set.finite_Iic (n + 1)).image _, fun h => h n subset_rfl⟩
  · refine h (block k) (fun T hT hc n hn => ?_) k subset_rfl
    have hk : n = k := by
      obtain ⟨i, -, hi⟩ := hT (hn ⟨0, Nat.zero_le _, rfl⟩)
      exact (Prod.mk.inj hi).1.symm
    subst hk
    have := (Set.encard_le_encard hn).trans hc
    rw [card] at this
    exact absurd (by exact_mod_cast this : n + 1 + 1 ≤ n) (by omega)

end Cascade.Inquiry.RestrictionFutures
