import CascadeMemory.Reference.Identity.UndoingMerges

/-!
# Two limits of rewriting a record

If the cases are restricted beforehand to a base `Γ`, the family of the rewritten record is the preimage of the old
one for every record exactly when its own base is the preimage of `Γ` (`merged_base_iff`).

Two records that differ in whether the plan's claim is about α or about β can have one rewriting and different
families, while in both and in the rewriting the accepted sets that exclude α's presence are those containing source
`1` (`no_split_with_same_support`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

variable {S H K : Type} {sub : K → Bool}

theorem merged_base_iff (ρ : H → H) (Γ Γ' : Set (Case H K)) :
    (∀ (Q : List (Entry S H K)) (acc : Set S), Support.fam Γ' (premD sub (mergeQ ρ Q)) acc =
      precomp ρ ⁻¹' Support.fam Γ (premD sub Q) acc) ↔ Γ' = precomp ρ ⁻¹' Γ := by
  have hf : ∀ Δ (Q : List (Entry S H K)) acc, Support.fam Δ (premD sub Q) acc = Δ ∩ famD sub Q acc := fun Δ Q acc => by
    ext; simp [famD, Support.fam]
  simp only [hf, merged_family_preimage]
  refine ⟨fun h => ?_, fun h Q acc => by rw [h, Set.preimage_inter]⟩
  simpa [famD, Support.fam] using h [] ∅

theorem no_split_with_same_support :
    ∃ Q Q' : List E, mergeQ βtoα Q = mergeQ βtoα Q' ∧ famD deRe Q noId ≠ famD deRe Q' noId ∧
      ∀ R ∈ [Q, Q', mergeQ βtoα Q], ∀ T, Support.Excludes Set.univ (premD deRe R) presentα {true} T ↔ 1 ∈ T := by
  let Q (h : ℕ) : List E := [⟨0, .attr h .called true⟩, ⟨1, .attr 0 .present false⟩, ⟨2, .same 0 1⟩]
  refine ⟨Q 0, Q 1, by simp [Q, mergeQ, Claim.rename, βtoα], fun h => ?_, fun R hR T => ⟨fun h => ?_, fun h c hc => ?_⟩⟩
  · have : mk 0 1 (fun _ => false) (· == 0) ∈ famD deRe (Q 1) noId := h ▸ by simp [mem_famD, Q, satD, mk, noId]
    simp [mem_famD, Q, satD, mk, noId] at this
  · by_contra hT
    refine h (mk 0 0 (fun _ => true) fun _ => true) (mem_famD.2 fun e he hs => ?_) (by simp [presentα, mk])
    simp only [Q, mergeQ, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl <;> simp [Claim.rename, βtoα] at he <;> rcases he with rfl | rfl | rfl <;>
      simp_all [satD, mk]
  · have := (mem_famD.1 hc) ⟨1, .attr 0 .present false⟩ (by
      simp only [Q, mergeQ, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl <;> simp [Claim.rename, βtoα]) h
    simp only [satD, at_deRe] at this
    simp [presentα, this]

end Cascade.Reference.Identity
