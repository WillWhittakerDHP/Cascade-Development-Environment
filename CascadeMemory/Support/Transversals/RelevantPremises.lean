import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Support.Transversals.ViolationFamily

/-!
# Relevant premises from the violation family

In a finite catalogue a premise lies in some support exactly when it lies in an inclusion-minimal violation set of an
unwanted situation; equivalently, when an unwanted situation with an inclusion-maximal set of satisfied premises
violates it (`relevant_iff_mem_minimal_viol`).
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

open Family.UpperSets.Boundary (exists_minimal_atom_le_iff)

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

theorem relevant_iff_mem_minimal_viol {C : Set P} (hC : C.Finite) {p : P} :
    Relevant base prem q X C p ↔
      ∃ V, Minimal (· ∈ {V | ∃ m ∈ base, q m ∈ X ∧ viol prem C m = V}) V ∧ p ∈ V := by
  set E := {V | ∃ m ∈ base, q m ∈ X ∧ viol prem C m = V}
  have hE : ∀ V ∈ E, V ⊆ C := by rintro _ ⟨m, -, -, rfl⟩ r hr; exact hr.1
  have cut {T : Set P} (hT : ∀ e ∈ E, ¬ Disjoint e T) : ∀ e ∈ E, ¬ Disjoint e (T ∩ C) := fun e he h =>
    hT e he (Set.disjoint_left.2 fun x hx hxT => Set.disjoint_left.1 h hx ⟨hxT, hE e he hx⟩)
  have h := exists_minimal_atom_le_iff (E := E) (Set.isAtom_singleton p)
    (fun e he => ((hC.finite_subsets.subset hE).exists_le_minimal he).imp fun _ h => h.symm)
    (fun T hT => by
      obtain ⟨m, hle, hm⟩ := (hC.finite_subsets.inter_of_left {T | ∀ e ∈ E, ¬ Disjoint e T}).exists_le_minimal
        (a := T ∩ C) ⟨Set.inter_subset_right, cut hT⟩
      exact ⟨m, ⟨hm.1.2, fun S hS hSm => hm.2 ⟨hSm.trans hm.1.1, hS⟩ hSm⟩, hle.trans Set.inter_subset_left⟩)
  simp only [Set.singleton_subset_iff] at h
  rw [h]
  have hS {S : Set P} (hS : S ⊆ C) : Excludes base prem q X S ↔ ∀ e ∈ E, ¬ Disjoint e S := by
    rw [excludes_iff_meets_viol base prem q X hS]
    simp only [Set.not_disjoint_iff_nonempty_inter, Set.inter_comm _ S]
    exact ⟨by rintro h _ ⟨m, hm, hX, rfl⟩; exact h m hm hX, fun h m hm hX => h _ ⟨m, hm, hX, rfl⟩⟩
  refine exists_congr fun S => and_congr_left fun _ => ⟨fun h => ⟨(hS h.1).1 h.2.1, fun T hT hle => ?_⟩, fun h => ?_⟩
  · by_contra hn
    exact h.2.2 T ⟨hle, hn⟩ ((hS (hle.trans h.1)).2 hT)
  · have hSC : S ⊆ C := (h.2 (cut h.1) Set.inter_subset_left).trans Set.inter_subset_right
    exact ⟨hSC, (hS hSC).2 h.1, fun T hT hx => hT.2 (h.2 ((hS (hT.1.trans hSC)).1 hx) hT.1)⟩

end Cascade.Support.Transversals
