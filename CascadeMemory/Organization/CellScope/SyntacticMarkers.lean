import CascadeMemory.Organization.CellScope.ListingStability

/-!
# No sound marker that reads only candidates and keys is exact

"In the class or in cell `3`" is listing-stable, since the cell cannot matter.  "In the class and in cell `3`" has the
same candidates and the same keys and is not (`and_unstable`).  So a sound marker computed from the classification, the
candidates and the keys read, with or without law calls followed, does not say `listed` for the first
(`syntactic_marker_not_exact`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing.Counterexamples
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

def qAnd : Question := ⟨.denotes (.d 0), .and (.constituent 2 (.d 0)) (.constituent 3 (.d 0))⟩

theorem and_unstable : ¬ ListingStable S Ic qAnd := fun h => by
  have hex (A : Atoms) : ∃ W, AdmissibleA A Ic.toA W := ⟨world [some 10], world_admissible rfl rfl _ rfl (by decide)⟩
  have h₁ : semanticAnswer { Ic with org := S.org } qAnd = .determined .yes := by
    rw [Organization.Atoms.semanticAnswer_eq]
    exact verdict_yes (hex _) fun W hW => by
      simp [qAnd, fsemA, Tm.eval, ref0 hW Nat.one_pos rfl, gas10 (.refl S), cell3_S]
  have h₂ : semanticAnswer { Ic with org := S2.org } qAnd = .determined .no := by
    rw [Organization.Atoms.semanticAnswer_eq]
    exact verdict_no (hex _) fun W hW => by simp [qAnd, fsemA, Tm.eval, ref0 hW Nat.one_pos rfl, cell3_S2]
  have := h S2 S2_ext
  rw [h₁, h₂] at this
  cases this

theorem syntactic_marker_not_exact {listed : Spec → List ℕ → List Key → List Key → Prop}
    (sound : ∀ S I q, listed S I.toA.candBearers (relevantKeys I.toA q) (relevantKeysC I.toA q) → ListingStable S I q) :
    ListingStable S Ic qOr ∧ ¬ listed S Ic.toA.candBearers (relevantKeys Ic.toA qOr) (relevantKeysC Ic.toA qOr) := by
  refine ⟨c_witness.1, fun h => and_unstable (sound S Ic qAnd ?_)⟩
  rwa [show relevantKeysC Ic.toA qAnd = relevantKeysC Ic.toA qOr by simp [relevantKeysC, ckeys, qAnd, qOr]]

end Cascade.Organization.CellScope.Listing.Counterexamples
