import CascadeMemory.Language.Identifications.DistributiveEncoding

/-!
# Withdrawal from a merge and restriction of a common refinement

* For distinct `a` and `b`, no operation on identifications recovers `g` from the merge of `g` with the pair
  identification of `a` and `b` (`no_withdrawal_on_merge`).
* On a carrier with three distinct elements, no operation takes the common refinement `sInf G` of every family `G` to
  the common refinement of the members of `G` that identify `a` and `b` (`no_restriction_on_refinement`).
-/

set_option autoImplicit false

namespace Cascade.Language.Identifications.DistributiveEncoding

variable {α : Type*}

theorem no_withdrawal_on_merge {a b : α} (hab : a ≠ b) :
    ¬ ∃ W : Setoid α → Setoid α, ∀ g, W (pairSetoid a b ⊔ g) = g := by
  rintro ⟨W, hW⟩
  have h : (⊥ : Setoid α) = pairSetoid a b := (hW ⊥).symm.trans (by simpa using hW (pairSetoid a b))
  exact hab (h ▸ pair_rel a b : (⊥ : Setoid α) a b)

theorem no_restriction_on_refinement {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ ∃ W : Setoid α → Setoid α, ∀ G : Set (Setoid α), W (sInf G) = sInf {r ∈ G | r a b} := by
  rintro ⟨W, hW⟩
  have hn : ¬ (⊥ : Setoid α) a b := hab
  have h1 : {r ∈ ({⊥, pairSetoid a b} : Set (Setoid α)) | r a b} = {pairSetoid a b} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [(hn h).elim, rfl], by rintro rfl; exact ⟨.inr rfl, pair_rel a b⟩⟩
  have h2 : {r ∈ ({⊥, ⊤} : Set (Setoid α)) | r a b} = {⊤} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [(hn h).elim, rfl], by rintro rfl; exact ⟨.inr rfl, trivial⟩⟩
  have h := hW {⊥, ⊤}
  rw [h2, sInf_pair, bot_inf_eq, ← bot_inf_eq (pairSetoid a b), ← sInf_pair, hW, h1, sInf_singleton,
    sInf_singleton] at h
  have : pairSetoid a b b c := h ▸ trivial
  rcases this with h | ⟨h, -⟩ | ⟨-, h⟩
  exacts [hbc h, hab h.symm, hac h.symm]

end Cascade.Language.Identifications.DistributiveEncoding
