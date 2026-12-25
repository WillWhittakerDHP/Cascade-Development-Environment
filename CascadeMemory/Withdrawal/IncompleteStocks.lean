import CascadeMemory.Withdrawal.Infinite

/-!
# What can hold without completeness

Minimal-ground completeness makes the grounds decide the future and makes the essential premises those in every ground.
Neither conclusion needs it in a particular case: two distinct incomplete stocks can have the same grounds and the same
future (`same_future_without_completeness`), and on an incomplete stock removing a single point can lose membership
exactly when the point lies in every ground (`single_dies_iff_without_completeness`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

theorem same_future_without_completeness :
    SameFuture infSets Set.univ (Set.univ \ {0}) ∧ Grounds infSets Set.univ = Grounds infSets (Set.univ \ {0}) ∧
      (Set.univ : Set ℕ) ≠ Set.univ \ {0} ∧ ¬ MinComplete infSets Set.univ ∧
      ¬ MinComplete infSets (Set.univ \ {0}) := by
  have h : SameFuture infSets Set.univ (Set.univ \ {0}) := fun E => by
    rw [Set.univ_inter, Set.sdiff_inter_right_comm, Set.univ_inter]
    exact ⟨fun hE => hE.sdiff (Set.finite_singleton 0), fun hE => hE.mono Set.sdiff_subset⟩
  refine ⟨h, h.grounds_eq, fun e => ?_, not_minComplete_infSets, fun hc => not_minComplete_infSets ?_⟩
  · exact (e ▸ Set.mem_univ 0 : (0 : ℕ) ∈ Set.univ \ {0}).2 rfl
  · exact SameFuture.minComplete (fun E => (h E).symm) hc

theorem single_dies_iff_without_completeness :
    let U : Set (Set ℕ) := {S | 0 ∈ S ∨ 1 ∈ S ∨ S.Infinite}
    IsUpperSet U ∧ ¬ MinComplete U Set.univ ∧ ∀ p, Set.univ \ {p} ∉ U ↔ ∀ S ∈ Grounds U Set.univ, p ∈ S := by
  intro U
  have h0 : ∅ ∉ U := by simp [U]
  have ground {x : ℕ} (hx : {x} ∈ U) : {x} ∈ Grounds U Set.univ :=
    ⟨Set.subset_univ _, hx, fun T hT => Set.ssubset_singleton_iff.1 hT ▸ h0⟩
  refine ⟨fun S T h => Or.imp (@h 0) (Or.imp (@h 1) (·.mono h)), fun hc => ?_, fun p => iff_of_false ?_ fun h => ?_⟩
  · obtain ⟨S, hS, hSU, hmin⟩ := hc (Set.Ici 2) (Set.subset_univ _)
      (.inr (.inr (infinite_of_mem_tails (isGround_tails 2).1)))
    have hinf : S.Infinite := (hSU.resolve_left fun h => by simpa using hS h).resolve_left fun h => by simpa using hS h
    obtain ⟨p, hp⟩ := hinf.nonempty
    exact hmin _ (Set.sdiff_singleton_ssubset.2 hp) (.inr (.inr (hinf.sdiff (Set.finite_singleton p))))
  · exact not_not.2 (.inr (.inr (Set.infinite_univ.sdiff (Set.finite_singleton p))))
  · have a : p = 0 := h {0} (ground (.inl rfl))
    have b : p = 1 := h {1} (ground (.inr (.inl rfl)))
    omega

end Cascade.Withdrawal
