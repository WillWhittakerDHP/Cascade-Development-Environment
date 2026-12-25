import CascadeMemory.Form.Glue.Attachment
import CascadeMemory.Withdrawal.Core

/-!
# Restoring a common realization by deleting descriptions

Fix the local sets `e` and let the family of windows shrink.  In a finite family the deletions that restore a
realization are those that meet every minimal conflict, the inclusion-minimal subfamilies without one
(`realizable_sdiff_iff`).  A family without a realization that has one after dropping any single window is its own
only minimal conflict (`grounds_eq_singleton`), and if it is finite its minimal deletions are the single windows
(`minimal_deletion_iff`).  The three windows of the Boolean triangle are such a family
(`Examples.CyclicTriangle.not_realizable`, `Examples.CyclicTriangle.withdraw_restores`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Attachment

open Withdrawal

section
variable {P : Type} {V : P → Type} {e : ∀ U : Set P, Set (Local V U)}

theorem isUpperSet_unrealizable : IsUpperSet {C : Set (Set P) | ¬ ∃ G, Realized C e G} :=
  fun _ _ h hC ⟨G, hG⟩ => hC ⟨G, realized_iff.2 fun U hU => realized_iff.1 hG U (h hU)⟩

theorem realizable_sdiff_iff {C : Set (Set P)} (hC : C.Finite) (D : Set (Set P)) :
    (∃ G, Realized (C \ D) e G) ↔ ∀ S ∈ Grounds {C | ¬ ∃ G, Realized C e G} C, (S ∩ D).Nonempty := by
  rw [← dies_iff isUpperSet_unrealizable (minComplete_of_finite _ hC), Set.mem_setOf_eq, not_not]

theorem grounds_eq_singleton {C : Set (Set P)} (hC : ¬ ∃ G, Realized C e G)
    (h : ∀ U ∈ C, ∃ G, Realized (C \ {U}) e G) : Grounds {C | ¬ ∃ G, Realized C e G} C = {C} := by
  have key {S : Set (Set P)} (hS : S ⊆ C) (hn : ¬ ∃ G, Realized S e G) : S = C :=
    hS.antisymm fun U hc => by_contra fun hU =>
      isUpperSet_unrealizable (show S ⊆ C \ {U} from fun W hW => ⟨hS hW, fun h => hU (h ▸ hW)⟩) hn (h U hc)
  refine Set.ext fun S => ⟨fun ⟨hS, hU, _⟩ => key hS hU, ?_⟩
  rintro rfl
  exact ⟨subset_rfl, hC, fun T hT hU => hT.ne (key hT.subset hU)⟩

theorem minimal_deletion_iff {C : Set (Set P)} (hf : C.Finite) (hC : ¬ ∃ G, Realized C e G)
    (h : ∀ U ∈ C, ∃ G, Realized (C \ {U}) e G) (D : Set (Set P)) :
    Minimal (fun D => ∃ G, Realized (C \ D) e G) D ↔ ∃ U ∈ C, D = {U} := by
  simp only [realizable_sdiff_iff hf, grounds_eq_singleton hC h, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨⟨U, hc, hU⟩, h⟩
    exact ⟨U, hc, (h ⟨U, hc, rfl⟩ (Set.singleton_subset_iff.2 hU)).antisymm (Set.singleton_subset_iff.2 hU)⟩
  · rintro ⟨U, hc, rfl⟩
    refine ⟨⟨U, hc, rfl⟩, ?_⟩
    rintro T ⟨W, -, hW⟩ hle
    exact Set.singleton_subset_iff.2 (hle hW ▸ hW)

end

end Cascade.Form.Glue.Attachment
