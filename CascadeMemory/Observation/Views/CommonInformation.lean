import Mathlib
import CascadeMemory.Organization.Incidence.TwoSortedRoutes

/-!
# Realized incidence components classify the information readable from both sides of an interface

Cases `c` have an inside value `inside c : A` and an outside value `outside c : B`.  The bipartite incidence graph on
`A ⊕ B` has an edge `inl (inside c) — inr (outside c)` for every case, and `K c` is the connected component of the edge
of `c`.

* `common_factors`: a label jointly readable as `f (inside c) = g (outside c)` is constant along every
  zigzag, i.e. factors through the component quotient (`f = φ ∘ mk ∘ inl`, `g = φ ∘ mk ∘ inr`).
* `comp_readable`: conversely every function of `K` is readable from each side.
* `retains_all_iff`: an interface value `I` retains every common label iff `I` determines `K`;
  `retains_all_iff'`: if `I` is itself a common label, iff `I` and `K` determine one another on cases.

"`I` determines `l`" is `Function.FactorsThrough l I`: cases with one value of `I` have one value of `l`.  This is
factorization through `I` on realized values and needs no inhabited label type.
-/

set_option autoImplicit false

namespace Cascade.Observation.Views.CommonInformation

open Organization.Incidence.TwoSortedRoutes (Step)

variable {Case A B : Type} (inside : Case → A) (outside : Case → B)

/-- Components of the graph of the realized incidence (the quotient by the equivalence that its steps generate). -/
def Comp : Type := Quot (Step fun a b => ∃ c, inside c = a ∧ outside c = b)

/-- The component of a case's edge. -/
def K (c : Case) : Comp inside outside := Quot.mk _ (Sum.inl (inside c))

theorem K_eq_outside (c : Case) :
    K inside outside c = (Quot.mk _ (Sum.inr (outside c)) : Comp inside outside) :=
  Quot.sound (show ∃ d, inside d = inside c ∧ outside d = outside c from ⟨c, rfl, rfl⟩)

theorem common_factors {L : Type} (f : A → L) (g : B → L)
    (h : ∀ c, f (inside c) = g (outside c)) :
    ∃ φ : Comp inside outside → L,
      (∀ a, φ (Quot.mk _ (Sum.inl a)) = f a) ∧ (∀ b, φ (Quot.mk _ (Sum.inr b)) = g b) := by
  refine ⟨Quot.lift (Sum.elim f g) ?_, fun a => rfl, fun b => rfl⟩
  rintro (a | b) (a' | b') e
  · exact e.elim
  · obtain ⟨c, rfl, rfl⟩ := e; exact h c
  · obtain ⟨c, rfl, rfl⟩ := e; exact (h c).symm
  · exact e.elim

theorem comp_readable {L : Type} (φ : Comp inside outside → L) :
    ∃ f : A → L, ∃ g : B → L, ∀ c, φ (K inside outside c) = f (inside c) ∧
      φ (K inside outside c) = g (outside c) :=
  ⟨fun a => φ (Quot.mk _ (Sum.inl a)), fun b => φ (Quot.mk _ (Sum.inr b)),
    fun c => ⟨rfl, by rw [K_eq_outside]⟩⟩

/-- A label on cases readable from both sides. -/
def CommonLabel {L : Type} (l : Case → L) : Prop :=
  ∃ f : A → L, ∃ g : B → L, ∀ c, l c = f (inside c) ∧ l c = g (outside c)

theorem interface_determined_by_K {J : Type} (I : Case → J) (hI : CommonLabel inside outside I) :
    Function.FactorsThrough I (K inside outside) := by
  obtain ⟨f, g, h⟩ := hI
  obtain ⟨φ, hf, -⟩ := common_factors inside outside f g fun c => (h c).1.symm.trans (h c).2
  intro c c' e
  rw [(h c).1, (h c').1, ← hf, ← hf]
  exact congrArg φ e

theorem retains_all_iff {J : Type} (I : Case → J) :
    (∀ (L : Type) (l : Case → L), CommonLabel inside outside l → Function.FactorsThrough l I) ↔
      Function.FactorsThrough (K inside outside) I :=
  ⟨fun h => h _ _ (comp_readable inside outside id),
    fun hK _ l hl _ _ e => interface_determined_by_K inside outside l hl (hK e)⟩

theorem retains_all_iff' {J : Type} (I : Case → J) (hI : CommonLabel inside outside I) :
    (∀ (L : Type) (l : Case → L), CommonLabel inside outside l → Function.FactorsThrough l I) ↔
      ∀ c c', I c = I c' ↔ K inside outside c = K inside outside c' := by
  rw [retains_all_iff]
  exact ⟨fun h _ _ => ⟨fun e => h e, fun e => interface_determined_by_K inside outside I hI e⟩,
    fun h c c' => (h c c').1⟩

end Cascade.Observation.Views.CommonInformation
