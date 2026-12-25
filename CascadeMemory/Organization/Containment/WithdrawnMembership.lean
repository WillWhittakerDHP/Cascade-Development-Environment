import CascadeMemory.Matching.Assignment
import CascadeMemory.Organization.Containment.NestedMembership

/-!
# Withdrawing a member

Three readings of withdrawing a member from an incidence: delete one membership fact, delete the member, or pass to a
sub-account, the restriction `Matching.restr I M' W'` to some members and some wholes. All three keep the pair law
(`pairLaw_withdrawn`). Deleting a member, or passing to a sub-account that keeps the covering wholes, keeps every
cover (`cover_withdrawn`); deleting one membership fact can destroy a cover (`Examples.FourNames.cover_lost`). A cover
that the pair law excludes for a faithful realization can hold after each of the three
(`Examples.FourNames.cover_reopened`, from `lawFib`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Containment

open _root_.Organization.Incidence (fib)
open Correspondence

variable {M W : Type}

/-- Withdraw the one fact that `m` belongs to `w`. -/
def deleteIncidence (I : M → W → Prop) (m : M) (w : W) (a : M) (v : W) : Prop := I a v ∧ ¬ (a = m ∧ v = w)

/-- Withdraw the member `m` from every whole. -/
def deleteMember (I : M → W → Prop) (m : M) (a : M) (v : W) : Prop := I a v ∧ a ≠ m

theorem pairLaw_withdrawn {I : M → W → Prop} (h : Wholes.PairLaw I) (m : M) (w : W) (M' : Set M) (W' : Set W) :
    Wholes.PairLaw (deleteIncidence I m w) ∧ Wholes.PairLaw (deleteMember I m) ∧
      Wholes.PairLaw (Matching.restr I M' W') :=
  ⟨fun a b u v hab h₁ h₂ h₃ h₄ => h a b u v hab h₁.1 h₂.1 h₃.1 h₄.1,
    fun a b u v hab h₁ h₂ h₃ h₄ => h a b u v hab h₁.1 h₂.1 h₃.1 h₄.1,
    fun a b u v hab h₁ h₂ h₃ h₄ => Subtype.ext (h a b u v (Subtype.coe_ne_coe.2 hab) h₁ h₂ h₃ h₄)⟩

theorem cover_withdrawn {I : M → W → Prop} {v : W} {R : Set W} (h : fib I v ⊆ ⋃ w ∈ R, fib I w) (m : M)
    (M' : Set M) {W' : Set W} (hv : v ∈ W') (hR : R ⊆ W') :
    fib (deleteMember I m) v ⊆ ⋃ w ∈ R, fib (deleteMember I m) w ∧
      fib (Matching.restr I M' W') ⟨v, hv⟩ ⊆ ⋃ w ∈ ((↑) ⁻¹' R : Set W'), fib (Matching.restr I M' W') w := by
  simp only [Set.subset_def, Set.mem_iUnion₂] at h ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨w, hw, haw⟩ := h a ha.1
    exact ⟨w, hw, haw, ha.2⟩
  · obtain ⟨w, hw, haw⟩ := h a ha
    exact ⟨⟨w, hR hw⟩, hw, haw⟩

namespace Examples.FourNames

theorem cover_lost : ∃ I : Fin 3 → FourNames → Prop, Wholes.PairLaw I ∧ fib I C ⊆ fib I A ∪ fib I B ∧
    ¬ fib (deleteIncidence I 0 A) C ⊆ fib (deleteIncidence I 0 A) A ∪ fib (deleteIncidence I 0 A) B := by
  obtain ⟨I, hL, -, hC, hA, hB, h⟩ := structural_cover
  refine ⟨I, hL, h, fun hs => ?_⟩
  have h0 : (0 : Fin 3) ∈ fib I C := by simp [hC]
  rcases hs (show (0 : Fin 3) ∈ fib (deleteIncidence I 0 A) C from ⟨h0, by simp⟩) with h1 | h1
  · exact h1.2 ⟨rfl, rfl⟩
  · have : (0 : Fin 3) ∈ fib I B := h1.1
    simp [hB] at this

theorem cover_reopened :
    let I : Fin 4 → FourNames → Prop := fun m g => m ∈ lawFib g
    fib (deleteIncidence I 2 C) C ⊆ fib (deleteIncidence I 2 C) A ∪ fib (deleteIncidence I 2 C) B ∧
      fib (deleteMember I 2) C ⊆ fib (deleteMember I 2) A ∪ fib (deleteMember I 2) B ∧
      fib (Matching.restr I {2}ᶜ Set.univ) ⟨C, trivial⟩ ⊆
        fib (Matching.restr I {2}ᶜ Set.univ) ⟨A, trivial⟩ ∪ fib (Matching.restr I {2}ᶜ Set.univ) ⟨B, trivial⟩ := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · exact absurd ⟨Finset.mem_singleton.1 ha.1, rfl⟩ ha.2
  · exact absurd (Finset.mem_singleton.1 ha.1) ha.2
  · exact absurd (Finset.mem_singleton.1 ha) a.2

end Examples.FourNames

end Cascade.Organization.Containment
