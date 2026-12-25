import CascadeMemory.Assembly.FieldLocality.TreeCut

/-!
# Limits of the characterization of a fibre product

* If the side sets are the realized halves, two of the three conditions of `CutImage.image_eq_join_iff` always hold
  (`proj_conditions_trivial`), and the characterization says that `Amalg` is equivalent to the image being the join of
  its projections, which is `Cascade.Assembly.irect_iff`.
* The family of a tree with one edge is a join over the compatibility of that edge (`Tree.fits_edge_join`), but if the
  compatibility is `p ≤ a` on two values it is a join over no single-valued interface (`edge_not_eq_interface`): on the
  feasible halves the relation is not difunctional.
-/

namespace Cascade.Assembly.CutImage.Limits
open Cascade.Assembly Cascade.TreeFamily CutImage TreeCut

theorem proj_conditions_trivial {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) :
    S.ins '' Γ = {x | x ∈ S.ins '' Γ ∧ ∃ y ∈ S.out '' Γ, S.ι x = S.κ y} ∧
    S.out '' Γ = {y | y ∈ S.out '' Γ ∧ ∃ x ∈ S.ins '' Γ, S.ι x = S.κ y} := by
  constructor
  · ext x; constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · exact fun h => h.1
  · ext y; constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, S.ins m, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · exact fun h => h.1

/-! Edge cut: root values {false,true}, one leaf child {false,true}, compatibility `p ≤ a`
(i.e. `!p || a`). -/

def leaf : Tree Bool := ⟨[false, true], .nil⟩
def cle : Bool → Bool → Bool := fun p a => !p || a
def edgeT : Tree Bool := ⟨[false, true], .cons cle leaf.vals leaf.kids .nil⟩

theorem leaf_fits (a : Bool) : leaf.Fits (a, .nil) := by
  cases a <;> simp [leaf, Tree.Fits, Forest.Fits]

theorem rest_fits (p : Bool) : (⟨[false, true], .nil⟩ : Tree Bool).Fits (p, .nil) := by
  cases p <;> simp [Tree.Fits, Forest.Fits]

theorem edge_not_eq_interface :
    ¬ ∃ (I : Type) (ι : Bool × Labels Bool → I) (κ : Bool × Labels Bool → I),
      ∀ x y, (x, y) ∈ join {x | leaf.Fits x} {y | (⟨[false, true], .nil⟩ : Tree Bool).Fits y}
          (fun x y => cle y.1 x.1 = true) ↔
        (x, y) ∈ join {x | leaf.Fits x} {y | (⟨[false, true], .nil⟩ : Tree Bool).Fits y}
          (fun x y => ι x = κ y) := by
  rintro ⟨I, ι, κ, h⟩
  have k : ∀ a p : Bool, cle p a = true →
      ι (a, .nil) = κ (p, .nil) := fun a p hc =>
    ((h (a, .nil) (p, .nil)).1 ⟨leaf_fits a, rest_fits p, hc⟩).2.2
  have e1 := k false false rfl
  have e2 := k true false rfl
  have e3 := k true true rfl
  have : ι (false, .nil) = κ (true, .nil) := by rw [e1, ← e2, e3]
  have hm := (h (false, .nil) (true, .nil)).2 ⟨leaf_fits false, rest_fits true, this⟩
  exact absurd hm.2.2 (by decide)

/-- The family of `edgeT` is that join. -/
example (p a : Bool) (ka ra : Labels Bool) :
    edgeT.Fits (p, .cons a ka ra) ↔
      ((a, ka), (p, ra)) ∈ join {x | leaf.Fits x} {y | (⟨[false, true], .nil⟩ : Tree Bool).Fits y}
        (fun x y => cle y.1 x.1 = true) :=
  Tree.fits_edge_join _ _ _ _ p a ka ra

end Cascade.Assembly.CutImage.Limits

#print axioms Cascade.Assembly.CutImage.Limits.edge_not_eq_interface
#print axioms Cascade.Assembly.TreeCut.ins_image_cut
#print axioms Cascade.Assembly.CutImage.Limits.proj_conditions_trivial
