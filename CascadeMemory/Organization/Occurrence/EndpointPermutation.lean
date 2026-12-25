import Organization.Language.Occurrence

/-!
# Sentences do not name endpoints

The occurrence signature has no constant for an endpoint, so its sentences hold alike in two occurrence structures that
differ by permutations of the sources and of the targets (`sat_iff_of_permuted`).  One occurrence at `(a₁, b)` and
one at `(a₂, b)` satisfy the same sentences, but are not isomorphic over the endpoints if `a₁ ≠ a₂`
(`sat_iff_and_not_isoOver`).  So no set of these sentences expresses equality of multiplicities at each endpoint pair,
which characterizes that isomorphism for finite structures (`Organization.Occurrence.iso_iff_mult`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.EndpointPermutation

open Cascade.Language _root_.Organization.Language

variable {O O' A B : Type}

theorem sat_iff_of_permuted {ends : O → A × B} {ends' : O' → A × B} (e : O ≃ O') (α : Equiv.Perm A) (β : Equiv.Perm B)
    (h : ∀ o, ends' (e o) = (α (ends o).1, β (ends o).2)) (φ : Formula occSig) :
    sat (occInterp ends) Assign.empty φ ↔ sat (occInterp ends') Assign.empty φ := by
  let i : Iso (occInterp ends) (occInterp ends') :=
    { equiv := e.sumCongr (α.sumCongr β)
      dom_iff := by rintro (_ | _ | _) (_ | _ | _) <;> simp [occInterp]
      const_eq := fun _ => rfl
      holds_iff := by
        rintro - (_ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _ | ⟨_, _⟩⟩⟩⟩) <;>
          simp [occInterp, occHolds, h, Prod.ext_iff] }
  simpa only [mapAssign_empty] using (i.sat_iff φ Assign.empty).symm

theorem sat_iff_and_not_isoOver {a₁ a₂ : A} (h : a₁ ≠ a₂) (b : B) :
    (∀ φ : Formula occSig, sat (occInterp fun _ : Unit => (a₁, b)) Assign.empty φ ↔
        sat (occInterp fun _ : Unit => (a₂, b)) Assign.empty φ) ∧
      ¬ _root_.Organization.Occurrence.IsoOver (fun _ : Unit => (a₁, b)) fun _ : Unit => (a₂, b) := by
  classical
  exact ⟨sat_iff_of_permuted (.refl _) (.swap a₁ a₂) (.refl _) (by simp),
    fun ⟨_, he⟩ => h (congrArg Prod.fst (he ())).symm⟩

end Cascade.Organization.Occurrence.EndpointPermutation
