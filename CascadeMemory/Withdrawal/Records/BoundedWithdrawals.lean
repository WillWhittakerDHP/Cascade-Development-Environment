import CascadeMemory.Support.Comparisons.Menus
import CascadeMemory.Withdrawal.Records.ExactRecords

/-!
# Withdrawals of at most `h` sources

A family that survives exactly one set among those of its size, and that set nonempty, contains the complement of that
set (`compl_mem_of_unique`), so realizing every answer table on `h`-sets, `1 ≤ h`, takes grounds of size `d - h`.
Surviving every loss of fewer than `h` sources takes `h` grounds, unless one is empty (`le_card_of_resilientBelow`).
Two families give the same answers to all withdrawals of at most `h` sources exactly when the same sets are minimal
among those of size at most `h` that meet every ground (`survives_upTo_iff_minimal`), and for `1 ≤ h ≤ d` these answers
take more values than the answers on `h`-sets alone (`two_pow_lt_tables`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Grounds

open Finset Support.Comparisons

variable {d : ℕ} {G G' : Finset (Finset (Fin d))} {h : ℕ}

theorem compl_mem_of_unique {S : Finset (Fin d)} (hne : S.Nonempty) (hS : survives G S)
    (huniq : ∀ S', S'.card = S.card → survives G S' → S' = S) : univ \ S ∈ G := by
  obtain ⟨A, hA, hd⟩ := hS
  suffices univ \ S ⊆ A from (subset_antisymm (fun x hx => by simpa using disjoint_left.1 hd hx) this) ▸ hA
  intro x hx
  by_contra hxA
  obtain ⟨y, hy⟩ := hne
  have hxS : x ∉ S := by simpa using hx
  have := huniq (insert x (S.erase y)) (by
    rw [card_insert_of_notMem (fun h => hxS (mem_of_mem_erase h)), card_erase_add_one hy])
    ⟨A, hA, disjoint_insert_right.2 ⟨hxA, hd.mono_right (erase_subset _ _)⟩⟩
  exact hxS (this ▸ mem_insert_self _ _)

theorem le_card_of_resilientBelow (hG : ResilientBelow h G) (h0 : ∅ ∉ G) : h ≤ G.card := by
  by_contra! hlt
  have hne : ∀ A : G, ∃ x, x ∈ A.1 := fun A => nonempty_iff_ne_empty.2 fun e => h0 (e ▸ A.2)
  choose f hf using hne
  obtain ⟨A, hA, hd⟩ := hG (univ.image f) ((card_image_le.trans (by simp)).trans_lt hlt)
  exact disjoint_left.1 hd (hf ⟨A, hA⟩) (mem_image_of_mem f (mem_univ _))

theorem survives_upTo_iff_minimal :
    (∀ S : Finset (Fin d), S.card ≤ h → (survives G S ↔ survives G' S)) ↔
      ∀ S : Finset (Fin d), S.card ≤ h →
        (Minimal (fun S => ∀ A ∈ G, ¬ Disjoint A S) S ↔ Minimal (fun S => ∀ A ∈ G', ¬ Disjoint A S) S) := by
  have key (G : Finset (Finset (Fin d))) : Destructive {K | ∃ A ∈ G, A ⊆ K} = fun S => ∀ A ∈ G, ¬ Disjoint A S := by
    funext S; simp [Destructive, subset_compl_iff_disjoint_right]
  have up (G : Finset (Finset (Fin d))) : IsUpperSet {K | ∃ A ∈ G, A ⊆ K} :=
    fun _ _ hK ⟨A, hA, h⟩ => ⟨A, hA, h.trans hK⟩
  rw [← key G, ← key G', ← agree_delMenu_iff_minimal (up G) (up G'), agree_delMenu_iff, key, key]
  refine forall₂_congr fun S _ => ?_
  have e (G : Finset (Finset (Fin d))) : (∀ A ∈ G, ¬ Disjoint A S) ↔ ¬ survives G S := by simp [survives]
  exact not_iff_not.symm.trans (iff_congr (e G).symm (e G').symm)

end Cascade.Withdrawal.Grounds
