import CascadeMemory.Inquiry.ChangeVersusRevision.PresentSufficiency

/-!
# Present effects of grounds about the past

* Two history attributions, under no law and with no assumption that their presents agree, are equal as soon as every
  ground about the past has the same present effect on both, because `present (H ∩ before {w})` is the set of
  `H`-successors of `w` (`ground_effects_determine`).
* A backward-deterministic law need not be a function (`backward_not_forward`): the condition is that no two states have
  a common successor, not that the law is reversible.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

theorem present_before_singleton (H : Set (W × W)) (w : W) :
    present (H ∩ before {w}) = {w' | (w, w') ∈ H} := by
  ext w'
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, rfl⟩
    simp only [before, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha
    subst ha; exact hab
  · intro h; exact ⟨(w, w'), ⟨h, rfl⟩, rfl⟩

theorem ground_effects_determine (H H' : Set (W × W)) :
    (∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔ H = H' := by
  constructor
  · intro h
    ext ⟨w, w'⟩
    have := congrArg (fun S => w' ∈ S) (h {w})
    simp only [present_before_singleton, Set.mem_ofPred_eq] at this
    exact this ▸ Iff.rfl
  · rintro rfl ψ; rfl

/-- A backward-deterministic law that is not forward-deterministic. -/
def fromFalse : Bool → Bool → Prop := fun w _ => w = false

theorem backward_not_forward :
    (∀ w v w', fromFalse w w' → fromFalse v w' → w = v) ∧
      ¬ (∀ w w₁ w₂, fromFalse w w₁ → fromFalse w w₂ → w₁ = w₂) ∧
      (∀ H H' : Set (Bool × Bool), H ⊆ lawful fromFalse → H' ⊆ lawful fromFalse →
        present H = present H' → ∀ ψ : Set Bool, present (H ∩ before ψ) = present (H' ∩ before ψ)) := by
  refine ⟨fun w v w' hw hv => hw.trans hv.symm, fun h => ?_, ?_⟩
  · have := h false true false rfl rfl; simp at this
  · exact (present_sufficient_iff _).mpr fun w v w' hw hv => hw.trans hv.symm

end Cascade.Inquiry.ChangeVersusRevision
