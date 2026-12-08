import Research.B004.ResidualCorrespondence

/-!
# B004 critic-1 probes on the formal-b004-overlap candidate (commit 6058772)

Research Lean (not adopted), commission B004, participant critic-1.
-/

namespace B004.CriticProbes

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution

/-- P1. The finiteness in C1 can be put on the state, not the situation type:
a finite non-resolving state of a downward-closed issue contains an obstruction. -/
theorem not_mem_iff_exists_obstruction_of_finite {W : Type} {I : Issue W}
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ : Set W} (hΓ : Γ.Finite) :
    Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S := by
  constructor
  · intro hI
    -- minimal non-member among subsets of Γ, by strong induction on ncard
    have key : ∀ n, ∀ T ⊆ Γ, T.ncard = n → T ∉ I → ∃ S ⊆ T, IsObstruction I S := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro T hTΓ hn hTI
        by_cases h : ∀ U, U ⊂ T → U ∈ I
        · exact ⟨T, subset_rfl, hTI, h⟩
        · push_neg at h
          obtain ⟨U, hUT, hUI⟩ := h
          have hTf : T.Finite := hΓ.subset hTΓ
          have hlt : U.ncard < n := hn ▸ Set.ncard_lt_ncard hUT hTf
          obtain ⟨S, hSU, hS⟩ := ih _ hlt U (hUT.subset.trans hTΓ) rfl hUI
          exact ⟨S, hSU.trans hUT.subset, hS⟩
    exact key _ Γ subset_rfl rfl hI
  · rintro ⟨S, hSΓ, hSI, -⟩ hΓI
    exact hSI (hdown Γ S hSΓ hΓI)

/-- P2. `ncard` artefact: over an infinite type, the right side of `pairwiseWitnessed_iff`
can hold while `PairwiseWitnessed` fails, because an infinite obstruction has `ncard = 0`.
`I = {s | s ≠ univ}` on `ℕ` is downward closed, contains `∅`, has `univ` as its only
obstruction (with `ncard = 0`), and is not pairwise witnessed. So `[Finite W]` is load-bearing,
and an `encard` formulation would be the honest one beyond finite types. -/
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

/-- P3. `up_subset_exImg` fails at the empty state only when `A` is nonempty; the
nonemptiness hypothesis in `graph_up_nonempty_iff_subsingleton` is needed: with `A` empty
and `M` empty, at `Γ = ∅` the up-set is empty but the image is a subsingleton. -/
theorem graph_needs_nonempty :
    ¬ ((up (fun (m : Empty) (a : Empty) => (fun e : Empty => e) m = a) (∅ : Set Empty)).Nonempty ↔
      (exImg (fun (m : Empty) (a : Empty) => (fun e : Empty => e) m = a) (∅ : Set Empty)).Subsingleton) := by
  intro h
  obtain ⟨a, -⟩ := h.2 (fun x hx => by obtain ⟨m, hm, -⟩ := hx; exact hm.elim)
  exact a.elim

end B004.CriticProbes
