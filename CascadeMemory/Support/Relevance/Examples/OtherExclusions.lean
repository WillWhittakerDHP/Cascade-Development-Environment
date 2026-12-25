import CascadeMemory.Support.Relevance.Replaceability

/-!
# Essential premises of other exclusions

For the exclusion of the other answers of a determined question, a premise of the catalogue is essential exactly when
its deletion is indispensable under the trivial grammar (`essential_iff_indispensable_top`). Each direction fails for
some other exclusion. When two answers remain, an idle premise is not essential to excluding a third, and its deletion
is indispensable because no single answer is determined. When the family is empty, the premise that empties it is
essential to excluding every answer, and its deletion is not indispensable, which asks for a nonempty family.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance.Examples.OtherExclusions

open Support Substitution

variable {V : Type}

theorem underdetermined (v : Bool → V) :
    let q : Bool → Fin 3 := fun b => if b then 1 else 0
    ¬ Essential Set.univ (fun (_ : Unit) _ => True) q {2} Set.univ () ∧
      Indispensable {fun _ => True} (fam Set.univ (fun (_ : Unit) _ => True) Set.univ)
        (fam Set.univ (fun (_ : Unit) _ => True) (Set.univ \ {()})) v q := by
  intro q
  have hq : ∀ b, q b ≠ 2 := by decide
  refine ⟨fun h => h.2.2 fun m _ => hq m, ?_⟩
  have hs := fam_anti (base := Set.univ) (prem := fun (_ : Unit) (_ : Bool) => True)
    (Set.sdiff_subset (s := Set.univ) (t := {()}))
  have hne : (fam Set.univ (fun (_ : Unit) (_ : Bool) => True) Set.univ).Nonempty := ⟨true, by simp [fam]⟩
  rw [indispensable_iff hs hne, replaceable_top_iff hs hne]
  rintro ⟨a, -, h⟩
  exact absurd ((h true (by simp [fam])).trans (h false (by simp [fam])).symm) (by decide)

theorem empty (v : Unit → V) :
    Essential Set.univ (fun (_ : Unit) (_ : Unit) => False) id Set.univ Set.univ () ∧
      ¬ Indispensable {fun _ => True} (fam Set.univ (fun (_ : Unit) (_ : Unit) => False) Set.univ)
        (fam Set.univ (fun (_ : Unit) _ => False) (Set.univ \ {()})) v id := by
  refine ⟨⟨trivial, fun m hm _ => hm.2 () trivial, fun h => h () ⟨trivial, by simp⟩ trivial⟩, ?_⟩
  rintro ⟨-, ⟨m, hm⟩, -⟩
  exact hm.2 () trivial

end Cascade.Support.Relevance.Examples.OtherExclusions
