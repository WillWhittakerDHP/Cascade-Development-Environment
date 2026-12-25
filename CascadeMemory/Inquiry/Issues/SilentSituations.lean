import CascadeMemory.Inquiry.Issues.MentionSome

/-!
# Situations no outcome addresses, for any issue

`P c` is the set of situations that predict outcome `c`, and a situation in no `P c` is silent.  For a downward-closed
issue over finitely many situations, every `Γ ∩ P c` and the silent part of `Γ` resolve iff no obstruction inside `Γ`
lies in one `P c` or among the silent situations (`cells_and_silent_resolve_iff`).  The sets `P c` may overlap.  An
obstruction with silent and predicting members can be present while every `Γ ∩ P c` and the silent part resolve, and
every `Γ ∩ P c` can resolve while the silent part does not (`silent_limits`).  For the partition issue of an answer
see `Inquiry.Schema.Bridge.Rel.allResolve_withSilence_iff`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.SilentSituations

open _root_.Inquiry.Resolution MentionSome

theorem cells_and_silent_resolve_iff {W C : Type} [Finite W] {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (P : C → Set W) (Γ : Set W) :
    ((∀ c, Γ ∩ P c ∈ I) ∧ Γ ∩ (⋃ c, P c)ᶜ ∈ I) ↔
      ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ((∃ c, S ⊆ P c) ∨ S ⊆ (⋃ c, P c)ᶜ) := by
  have := cells_resolve_iff hdown (fun c : Option C => c.elim (⋃ c, P c)ᶜ P) Γ
  simpa only [Option.forall, Option.exists, Option.elim, and_comm, or_comm] using this

theorem silent_limits :
    let I := partIssue (id : Bool → Bool)
    IsObstruction I Set.univ ∧
      (let P : Unit → Set Bool := fun _ => ∅;
        (∀ c, Set.univ ∩ P c ∈ I) ∧ Set.univ ∩ (⋃ c, P c)ᶜ ∉ I) ∧
      (let P : Unit → Set Bool := fun _ => {true};
        (∀ c, Set.univ ∩ P c ∈ I) ∧ Set.univ ∩ (⋃ c, P c)ᶜ ∈ I) := by
  have h : IsObstruction (partIssue (id : Bool → Bool)) Set.univ := by
    simpa [Set.pair_comm] using partIssue_pair_obstruction (id : Bool → Bool) (x := true) (y := false) (by decide)
  refine ⟨h, ⟨fun _ => ⟨true, by simp⟩, by simpa using h.1⟩, fun _ => ⟨true, by simp⟩, false, by simp⟩

end Cascade.Inquiry.Issues.SilentSituations
