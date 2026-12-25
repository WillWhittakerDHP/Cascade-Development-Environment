import CascadeMemory.Inquiry.Menus.Preservation

/-!
# When preserving small menus preserves all

Fix the replacement `SD`.  Preserving the menus of a class `𝓝` preserves those of `𝓜`, whatever component is replaced,
exactly when `SD` offers each menu of `𝓜` all of whose sub-menus in `𝓝` it offers.  With `𝓝` the menus of at most `k`
questions and `𝓜` all menus, the condition is `Inquiry.Issues.ObstructionBreaking.KWitnessed k {M | Offers SD M}`: the
menus offered have Helly number at most `k`.  For finite menus it says that each minimal finite menu that `SD` does not
offer has at most `k` questions (`forall_preserves_finite_iff`).

The size bound is a fact about any family `I` of sets (`forall_small_mem_iff`): among the members of a lower set `𝓜`,
each of which contains a minimal non-member of `I` if it lies outside `I`, those whose subsets of size at most `k` all
lie in `I` lie in `I` iff every minimal non-member of `I` in `𝓜` has size at most `k`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

variable {R Q : Type*} (SD : R → Set Q)

theorem forall_preserves_imp_iff (𝓝 𝓜 : Set (Set Q)) :
    (∀ (P : Type) (SC : P → Set Q), Preserves 𝓝 SC SD → Preserves 𝓜 SC SD) ↔
      ∀ M ∈ 𝓜, (∀ T ⊆ M, T ∈ 𝓝 → Offers SD T) → Offers SD M :=
  ⟨fun h M hM hT => h Unit (fun _ => M) (fun T hT' ⟨_, hTM⟩ => hT T hTM hT') M hM ⟨(), subset_rfl⟩,
    fun h _ _ hP M hM ⟨p, hp⟩ => h M hM fun T hTM hT => hP T hT ⟨p, hTM.trans hp⟩⟩

theorem forall_small_mem_iff {α : Type*} {I 𝓜 : Set (Set α)} (h𝓜 : IsLowerSet 𝓜)
    (hc : ∀ Γ ∈ 𝓜, Γ ∉ I → ∃ S ⊆ Γ, Minimal (· ∉ I) S) (k : ℕ∞) :
    (∀ Γ ∈ 𝓜, (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I) ↔ ∀ S ∈ 𝓜, Minimal (· ∉ I) S → S.encard ≤ k := by
  constructor
  · intro h S hS hm
    by_contra hk
    refine hm.prop (h S hS fun T hT hTk => ?_)
    by_contra hn
    exact hk ((Set.encard_le_encard (hm.2 hn hT)).trans hTk)
  · intro h Γ hΓ hT
    by_contra hn
    obtain ⟨S, hS, hm⟩ := hc Γ hΓ hn
    exact hm.prop (hT S hS (h S (h𝓜 hS hΓ) hm))

theorem forall_preserves_finite_iff (k : ℕ∞) :
    (∀ (P : Type) (SC : P → Set Q), Preserves {M | M.encard ≤ k} SC SD → Preserves {M | M.Finite} SC SD) ↔
      ∀ M, M.Finite → Minimal (¬ Offers SD ·) M → M.encard ≤ k := by
  refine (forall_preserves_imp_iff SD _ _).trans (forall_small_mem_iff (𝓜 := {M | M.Finite}) (I := {M | Offers SD M})
    (fun _ _ h (hf : Set.Finite _) => hf.subset h) (fun M hM hn => ?_) k)
  obtain ⟨N, hNM, hN⟩ :=
    (hM.finite_subsets.subset (t := {N | N ⊆ M ∧ ¬ Offers SD N}) fun _ h => h.1).exists_le_minimal ⟨subset_rfl, hn⟩
  exact ⟨N, hNM, hN.prop.2, fun K hK hKN => hN.2 ⟨hKN.trans hNM, hK⟩ hKN⟩

end Cascade.Inquiry.Menus.Preservation
