import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import CascadeMemory.Withdrawal.Exclusion

/-!
# The hypotheses of the obstruction criterion, and the relation to withdrawal

In `rfut_iff_Obs_eq` downward closure cannot be dropped (`hdown_needed`).  Obstruction completeness is sufficient and
not necessary for a given pair (`ObstructionFree.paired_univ`).  A family with an unresolved pair is the projection of
its pair catalogue (`eq_fst_image_Delta`), and the non-excluding catalogues of `Cascade.Support.Infinite` are the
finite sets of naturals (`excluding_infinite_compl_eq_finIssue`).
-/

namespace Cascade.Inquiry.RestrictionFutures.Limits

open _root_.Inquiry.Resolution Issues.MentionSome RestrictionFutures
open Cascade.Withdrawal (SameFuture)

/-! ## A family with a residual pair is the projection of its pair catalogue -/

theorem eq_fst_image_Delta {W B : Type} (q : W → B) {Γ : Set W} (h : (Delta q Γ).Nonempty) :
    Γ = Prod.fst '' Delta q Γ := by
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := h
  ext x
  constructor
  · intro hx
    by_cases hxa : q x = q a
    · exact ⟨(x, b), ⟨hx, hb, by rw [hxa]; exact hab⟩, rfl⟩
    · exact ⟨(x, a), ⟨hx, ha, hxa⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact hp.1

/-! ## Downward closure cannot be dropped in `rfut_iff_Obs_eq` -/

/-- A non-downward-closed issue on `Fin 2`: `{∅, {1}, {0,1}}`. -/
def Ibad : Issue (Fin 2) := {s | 0 ∈ s → 1 ∈ s}

theorem Ibad_obstruction_of_not_mem (T : Set (Fin 2)) (hT : T ∉ Ibad) : IsObstruction Ibad T := by
  simp only [Ibad, Set.mem_ofPred_eq, not_imp] at hT
  refine ⟨fun h => hT.2 (h hT.1), fun U hU h0 => ?_⟩
  exfalso
  apply hU.2
  intro x hx
  fin_cases x
  · exact h0
  · exact absurd hx hT.2

theorem hdown_needed :
    ¬ (∀ s t, t ⊆ s → s ∈ Ibad → t ∈ Ibad) ∧
    ObsComplete Ibad {0} ∧ ObsComplete Ibad Set.univ ∧
    Obs Ibad {0} = Obs Ibad Set.univ ∧ ¬ SameFuture Ibad {0} Set.univ := by
  have hc : ∀ Γ, ObsComplete Ibad Γ := fun _ T _ hT =>
    ⟨T, subset_rfl, Ibad_obstruction_of_not_mem T hT⟩
  have h0 : ({0} : Set (Fin 2)) ∉ Ibad := by
    simp [Ibad]
  have hu : (Set.univ : Set (Fin 2)) ∈ Ibad := by simp [Ibad]
  refine ⟨fun h => h0 (h _ _ (Set.subset_univ _) hu), hc _, hc _, ?_, fun h => h0 (h.mem_iff.2 hu)⟩
  ext S
  constructor
  · rintro ⟨-, hS⟩; exact ⟨Set.subset_univ _, hS⟩
  · rintro ⟨-, hS⟩
    refine ⟨fun x hx => ?_, hS⟩
    have h1 := hS.1
    simp only [Ibad, Set.mem_ofPred_eq, not_imp] at h1
    fin_cases x
    · rfl
    · exact absurd hx h1.2

/-! ## Withdrawal futures are restriction futures

Both are `Cascade.Withdrawal.SameFuture`: the catalogues that do not establish an exclusion are the complement of
`Cascade.Withdrawal.Excluding` (`sameFuture_compl`), withdrawing `Y` is restricting to `Yᶜ`
(`sameFuture_iff_sdiff`), and supports are the obstructions of that complement (`grounds_excluding_iff`,
`Obs_eq_grounds`).  The non-excluding catalogues of `Cascade.Support.Infinite` are the finite sets of naturals. -/

theorem excluding_infinite_compl_eq_finIssue :
    (Cascade.Withdrawal.Excluding Set.univ Cascade.Support.Infinite.prem Cascade.Support.Infinite.q Set.univ)ᶜ =
      finIssue := by
  ext S
  change (¬ Cascade.Support.Excludes _ _ _ _ S) ↔ S.Finite
  rw [Cascade.Support.Infinite.excludes_iff]
  constructor
  · intro h
    by_contra hinf
    exact h fun m => by
      obtain ⟨n, hn, hnm⟩ := Set.Infinite.exists_gt hinf m
      exact ⟨n, hn, not_le.2 hnm⟩
  · intro hf h
    exact Set.infinite_of_forall_exists_gt
      (fun m => let ⟨n, hn, hnm⟩ := h m; ⟨n, hn, not_le.1 hnm⟩) hf

end Cascade.Inquiry.RestrictionFutures.Limits
