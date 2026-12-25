import CascadeMemory.Inquiry.Issues.ResidualPairs

/-!
# Limits of the statements on mention-some issues

`Finite W` cannot be dropped from `Issues.ObstructionBreaking.pairwiseWitnessed_iff`: on `ℕ` the only obstruction of
`{s | s ≠ univ}` is infinite and has `ncard` zero, and the issue is not pairwise witnessed (`ncard_artefact`).  The
issue of the finite subsets of `ℕ` has no obstruction and is not pairwise witnessed either
(`finIssue_not_pairwiseWitnessed`).

Over any type an issue is `k`-witnessed iff every unresolved state contains an obstruction and every obstruction has
`encard` at most `k` (`RestrictionFutures.ObstructionFree.kWitnessed_iff_obsComplete`).  An issue is pairwise
witnessed iff it is `2`-witnessed and contains `∅`
(`Issues.ObstructionBreaking.pairwiseWitnessed_iff_kWitnessed_two`).

`graph_up_nonempty_iff_subsingleton` holds at every state, the empty one included, exactly when there is an answer
(`graph_up_nonempty_iff_subsingleton_forall`).
-/

namespace Cascade.Inquiry.Issues.Limits.MentionSome

open _root_.Inquiry.Resolution _root_.Organization.Incidence Issues.MentionSome

theorem ncard_artefact :
    let I : Issue ℕ := {s | s ≠ Set.univ}
    (∀ s t, t ⊆ s → s ∈ I → t ∈ I) ∧ (∅ : Set ℕ) ∈ I ∧
      (∀ S, IsObstruction I S → S.ncard ≤ 2) ∧ ¬ PairwiseWitnessed I := by
  intro I
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hts hs ht
    apply hs
    exact Set.eq_univ_of_univ_subset (ht ▸ hts)
  · show (∅ : Set ℕ) ≠ Set.univ
    exact Set.empty_ne_univ
  · rintro S ⟨hS, -⟩
    have : S = Set.univ := by
      by_contra h; exact hS h
    subst this
    simp [Set.Infinite.ncard Set.infinite_univ]
  · intro h
    have := h Set.univ (fun x _ y _ => ?_)
    · exact this rfl
    · show ({x, y} : Set ℕ) ≠ Set.univ
      intro e
      have hfin : ({x, y} : Set ℕ).Finite := Set.toFinite _
      rw [e] at hfin
      exact Set.infinite_univ hfin

theorem graph_up_nonempty_iff_subsingleton_forall {M A : Type} (q : M → A) :
    (∀ Γ : Set M, (up (fun m a => q m = a) Γ).Nonempty ↔ (exImg (fun m a => q m = a) Γ).Subsingleton) ↔
      Nonempty A := by
  refine ⟨fun h => ((h ∅).2 fun _ ⟨_, hm, _⟩ => hm.elim).to_type, fun ⟨a⟩ Γ => ?_⟩
  obtain rfl | hΓ := Γ.eq_empty_or_nonempty
  · exact ⟨fun _ _ ⟨_, hm, _⟩ => hm.elim, fun _ => ⟨a, fun _ hm => hm.elim⟩⟩
  · exact graph_up_nonempty_iff_subsingleton q hΓ

end Cascade.Inquiry.Issues.Limits.MentionSome
