-- CL-03 investigator: independent check of the graph specialization and the seam separation.
import Organization.Correspondence
open Cascade.Relational Organization.Correspondence

namespace CL03Inv

/-- Book I's push/comp equation re-derived from the Book II correspondence theorem via
`cback_graph_iff` (graph of `f` covers automatically), without using `push_comp_eq_of_back`. -/
theorem push_comp_from_cback {A B : Type} (f : A → B) {R R' : A → A → Prop} (hb : Back f R') (x z : B) :
    push f (fun a c => comp R R' a c) x z ↔ comp (push f R) (push f R') x z := by
  have hc : Organization.Grain.Covers (fun a b => f a = b) := fun a => ⟨f a, rfl⟩
  have key := transR_comp_eq_of_cback (R := R) hc ((cback_graph_iff f R').2 hb) x z
  rw [transR_graph] at key
  rw [key]
  exact exists_congr (fun y => and_congr (transR_graph f R x y) (transR_graph f R' y z))

/-- The re-derived statement is exactly Book I's: both proofs inhabit the same proposition. -/
theorem agrees_with_bookI {A B : Type} (f : A → B) (R R' : A → A → Prop) (hb : Back f R') (x z : B) :
    (push f (fun a c => comp R R' a c) x z ↔ comp (push f R) (push f R') x z) ∧
    (push_comp_from_cback (R := R) f hb x z = push_comp_eq_of_back (R := R) f hb x z) :=
  ⟨push_comp_eq_of_back (R := R) f hb x z, rfl⟩

/-- For every map, Book I's back condition holds for the identity relation. -/
theorem back_eq_always {A B : Type} (f : A → B) : Back f (@Eq A) := by
  intro b b' c hbb h; subst h; exact ⟨b, hbb, rfl⟩

/-- The seam correspondence covers (so it is within the covering premise). -/
theorem seam_covers : Organization.Grain.Covers Seam.C := by
  intro f; refine ⟨decide (f ≠ 0), ?_⟩; revert f; unfold Seam.C; decide

/-- Separation: CBack fails for identity on a covering seam, whereas graph-Back for identity always holds. -/
theorem seam_separates :
    Organization.Grain.Covers Seam.C ∧ ¬ CBack Seam.C (@Eq (Fin 3)) ∧ (∀ {B : Type} (f : Fin 3 → B), Back f (@Eq (Fin 3))) :=
  ⟨seam_covers, Seam.seam_not_cback, fun f => back_eq_always f⟩

/-- Investigator observation: at the seam the transported-composite equation for `Eq ; Eq` still holds,
so CBack is sufficient but not necessary (consistent with Book II's "suffices", not "iff"). -/
theorem seam_comp_still_holds (x z : Bool) :
    transR Seam.C (fun a c => comp (@Eq (Fin 3)) (@Eq (Fin 3)) a c) x z ↔
      comp (transR Seam.C (@Eq (Fin 3))) (transR Seam.C (@Eq (Fin 3))) x z := by
  refine ⟨transR_comp_le (seam_covers), fun _ => ?_⟩
  exact ⟨1, 1, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), 1, rfl, rfl⟩

end CL03Inv

#print axioms CL03Inv.push_comp_from_cback
#print axioms CL03Inv.agrees_with_bookI
#print axioms CL03Inv.seam_separates
#print axioms CL03Inv.seam_comp_still_holds
