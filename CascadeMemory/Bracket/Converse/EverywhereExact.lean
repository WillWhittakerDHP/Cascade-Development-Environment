import CascadeMemory.Bracket.Converse.ClassRelative

/-!
# When deciding "everywhere" is being a bottom

A visible supported table that bottoms a family decides "in every member" for every positive existential sentence.  The
converse holds for all such tables when a positive existential sentence defines the up-set of the family
(`Cascade.Language.bottoms_iff_posEx_of_upset`).  Definability is not necessary: the converse also holds, vacuously,
when no such table decides "everywhere", as for the directed cycles of prime length
(`Cascade.Language.Ray.primeCycles_no_decider`).
There is no third case (`decides_iff_bottoms_iff`).
-/

set_option autoImplicit false

namespace Cascade.Bracket.Converse
open Cascade.Bracket Cascade.Language

variable {σ : Signature}

/-- `B` has exactly the positive existential sentences that hold in every member of `Γ`. -/
def DecidesEverywhere (Γ : Set (Interp σ ℕ)) (B : Table σ) : Prop :=
  ∀ φ : Formula σ, φ.PosEx → ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)

theorem decides_iff_bottoms_iff {Γ : Set (Interp σ ℕ)} :
    (∀ B : Table σ, B.Supported → B.toInterp.Visible → (DecidesEverywhere Γ B ↔ Bottoms HomLE Γ B.toInterp)) ↔
      upOf HomLE Γ ∈ posExClass σ ∨
        ¬ ∃ B : Table σ, B.Supported ∧ B.toInterp.Visible ∧ DecidesEverywhere Γ B := by
  constructor
  · refine fun h => or_iff_not_imp_right.2 fun hB => ?_
    obtain ⟨B, ⟨S⟩, hv, hd⟩ := not_not.1 hB
    obtain ⟨hlow, m, hm, hmB⟩ := (h B ⟨S⟩ hv).1 hd
    refine ⟨B.canon S, Table.canon_posEx S, funext fun J => propext ?_⟩
    rw [Table.sat_canon_iff S hv J]
    exact ⟨fun ⟨I, hI, hIJ⟩ => HomLE.trans (hlow I hI) hIJ, fun hJ => ⟨m, hm, HomLE.trans hmB hJ⟩⟩
  · rintro (⟨ψ, hψ, he⟩ | hn) B ⟨S⟩ hv
    · exact bottoms_iff_posEx_of_upset hψ (fun J => (Iff.of_eq (congrFun he J)).symm) S hv
    · exact ⟨fun hd => (hn ⟨B, ⟨S⟩, hv, hd⟩).elim, fun hb φ hφ => extremal_forall_iff hb hφ⟩

end Cascade.Bracket.Converse
