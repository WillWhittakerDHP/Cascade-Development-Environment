import CascadeMemory.Organization.CellScope.MarkerValues
import CascadeMemory.Organization.CellScope.SignedCoverage
import CascadeMemory.Organization.CellScope.SplitCondition

/-!
# What encodings of partly open records miss

Moving the open classes of one bearer into a new perspective can leave an open entry of another bearer under a
`listed` no, which one perspective for each class marks (`moved_classes_miss_open`).  The signed encodings of records
with entries yes, no and open are exactly the classifications that put no bearer in both sign classes of a class
(`exists_signed_iff`), so they hold no conflict.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope
open Cascade Cascade.Answer _root_.Organization.CellGen Examples.MoveOpenClasses SplitCondition

theorem moved_classes_miss_open :
    (rec 1 20 = none ∧ rec 2 20 = none ∧ rec 1 21 = some true ∧ rec 2 21 = none) ∧
      (semanticAnswer (Listing.single SM 21) (inBlob 5) = no ∧
        SM.cellScope (Listing.single SM 21) (inBlob 5) = .listed) ∧
      semanticAnswer (Listing.single SR 21) (inBlob 6) = no ∧
        SR.cellScope (Listing.single SR 21) (inBlob 6) = .unclassifiedAlong [(2, [21])] := by
  refine ⟨by decide, ⟨?_, by decide⟩, ?_, by decide⟩
  · exact (Listing.semanticAnswer_single _).trans (congrArg _ (if_neg fun h =>
      absurd ((Listing.constituent_class_iff SM (k := 2) (by decide) 21).1 h).2 (by decide)))
  · exact (Listing.semanticAnswer_single _).trans (congrArg _ (if_neg fun h =>
      absurd ((Listing.constituent_class_iff SR (k := 2) (by decide) 21).1 h).2 (by decide)))

theorem SignedCoverage.exists_signed_iff (c : ℕ → ℕ → Bool) (n np : ℕ) (tag : ℕ → ℕ) (bs : List ℕ) :
    (∃ r, (signed n np tag bs r).cls = c) ↔ ∀ j b, ¬ (c (2 * j) b = true ∧ c (2 * j + 1) b = true) := by
  constructor
  · rintro ⟨r, rfl⟩ j b
    cases h : r j b <;> simp [signed, show (2 * j + 1) / 2 = j by omega, h]
  · intro h
    refine ⟨fun j b => if c (2 * j) b then some true else if c (2 * j + 1) b then some false else none, ?_⟩
    funext k b
    have := h (k / 2) b
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have e' : 2 * (k / 2) = k := by omega
      rw [e'] at this
      cases h₁ : c k b <;> cases h₂ : c (k + 1) b <;> simp_all [signed]
    · have e' : 2 * (k / 2) + 1 = k := by omega
      rw [e'] at this
      cases h₁ : c k b <;> cases h₂ : c (2 * (k / 2)) b <;> simp_all [signed]

end Cascade.Organization.CellScope
