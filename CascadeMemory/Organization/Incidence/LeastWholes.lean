import CascadeMemory.Organization.Correspondence.Wholes

/-!
# Uniqueness of the least whole containing given participants

A whole is least among those containing `U` when its participants are the closure of `U`.  Requiring only least wholes
to be unique, for the sets in a class `𝒰`, is extensionality for the wholes that are least for some set in `𝒰`
(`least_unique_iff`); for all sets it is extensionality (`least_unique_iff_extensional`).  The pair law does not give
uniqueness for a single participant (`pairLaw_two_least`).

The operators `up`, `down` and `cl` are by definition Mathlib's `upperPolar`, `lowerPolar` and `extentClosure`
(`Mathlib.Order.Concept`), and `polarity_gc` is `gc_upperPolar_lowerPolar`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence
open _root_.Organization.Incidence Correspondence.Wholes

variable {M W : Type}

theorem isLeast_fib_iff (I : M → W → Prop) (U : Set M) (w : W) :
    IsLeast (fib I '' up I U) (fib I w) ↔ fib I w = cl I U := by
  rw [cl_eq_sInter]
  refine ⟨fun h => h.isGLB.sInf_eq.symm, fun h => ⟨⟨w, ?_, rfl⟩, fun S hS => h ▸ Set.sInter_subset_of_mem hS⟩⟩
  exact fun m hm => h ▸ (cl_eq_sInter I U ▸ cl_extensive I U hm)

theorem least_unique_iff (I : M → W → Prop) (𝒰 : Set (Set M)) :
    (∀ U ∈ 𝒰, {w | IsLeast (fib I '' up I U) (fib I w)}.Subsingleton) ↔
      Set.InjOn (fib I) {w | ∃ U ∈ 𝒰, IsLeast (fib I '' up I U) (fib I w)} :=
  ⟨fun h _ ⟨U, hU, hu⟩ _ _ e => h U hU hu (e ▸ hu : IsLeast _ _),
    fun h U hU _ hu _ hv => h ⟨U, hU, hu⟩ ⟨U, hU, hv⟩ (hu.unique hv)⟩

theorem least_unique_iff_extensional (I : M → W → Prop) :
    (∀ U, {w | IsLeast (fib I '' up I U) (fib I w)}.Subsingleton) ↔ Extensional I := by
  have e : {w | ∃ U ∈ Set.univ, IsLeast (fib I '' up I U) (fib I w)} = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨fib I w, trivial, (isLeast_fib_iff I _ w).2 (fib_closed I w).symm⟩
  have := least_unique_iff I Set.univ
  rw [e, Set.injOn_univ] at this
  exact ⟨fun h => this.1 fun U _ => h U, fun h U => this.2 h U trivial⟩

theorem pairLaw_two_least : ∃ I : Unit → Bool → Prop, PairLaw I ∧ ∀ w, IsLeast (fib I '' up I {()}) (fib I w) :=
  ⟨fun _ _ => True, fun _ _ _ _ h => (h rfl).elim, fun _ => (isLeast_fib_iff _ _ _).2
    (Set.ext fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩)⟩

end Cascade.Organization.Incidence
