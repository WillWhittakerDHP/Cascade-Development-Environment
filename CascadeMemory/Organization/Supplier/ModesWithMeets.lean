import CascadeMemory.Organization.Supplier.Modes

/-!
# Modes that are closed under meets

Nested modes are closed under meets if an edge in effect in two states is in effect in every state that lies above all
their common lower states. An organization that fits some readings (`Modes.fitting`) need not have such modes. But
some organization that fits the same readings, and answers any given finite list of questions alike, does
(`exists_fitting_meets`). So finitely many readings never exclude closure under meets.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.Modes

open Cascade Cascade.Reference Realization

variable {I : Type} [Preorder I]

omit [Preorder I] in
theorem answer_eq_true_iff {θ : OrgIn I} (w : θ.1.wellFormed = true) (d : I × Key × ℕ) :
    answer θ d = true ↔ (inMode θ.1 (θ.2 d.1)).atoms.holds d.2.1 d.2.2 :=
  Org.decider_decides _ (Org.acyclic_of_wellFormed _ (inMode_wellFormed w _)) _ _

theorem exists_fitting_meets [OrderTop I] {r : List (I × (Key × ℕ) × Bool)} {N : ℕ} {θ : OrgIn I}
    (hθ : θ ∈ fitting r N) (S : List (I × Key × ℕ)) :
    ∃ θ' ∈ fitting r N, (∀ i j m, (∀ k, k ≤ i → k ≤ j → k ≤ m) → ∀ e ∈ θ'.2 i, e ∈ θ'.2 j → e ∈ θ'.2 m) ∧
      ∀ d ∈ S, answer θ' d = answer θ d := by
  obtain ⟨w, -, -, hm, hf⟩ := hθ
  let Q := r.map (fun e => (e.1, e.2.1)) ++ S
  obtain ⟨O, E, w', hN, -, htop, hm', hmeet, ag⟩ := exists_org_modes (A := θ.1.atoms)
    (r := fun i => (inMode θ.1 (θ.2 i)).atoms.reaches)
    (fun i => inMode_atoms θ.1 (θ.2 i) ▸ organizational_atoms (inMode_wellFormed w _))
    (fun i j h _ _ _ => reaches_of_subset (hm i j h)) (Q.map (·.1)) (Q.map (·.2.1)) (Q.map (·.2.2)) N
  have ag' : ∀ d ∈ Q, ((inMode O (E d.1)).atoms.holds d.2.1 d.2.2 ↔
      (inMode θ.1 (θ.2 d.1)).atoms.holds d.2.1 d.2.2) := fun d hd => by
    rw [inMode_atoms θ.1]
    exact ag _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem hd)
  refine ⟨⟨O, E⟩, ⟨w', hN, htop, hm', fun e he => ?_⟩, fun i j m h => hmeet i j m fun k _ => h k, fun d hd => ?_⟩
  · exact (ag' (e.1, e.2.1) (List.mem_append_left _ (List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) he))).trans
      (hf e he)
  · exact Bool.eq_iff_iff.2 ((answer_eq_true_iff w' d).trans
      ((ag' d (List.mem_append_right _ hd)).trans (answer_eq_true_iff w d).symm))

end Cascade.Organization.Supplier.Modes
