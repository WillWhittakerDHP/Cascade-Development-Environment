import CascadeMemory.Matching.Composition
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# What a composite assignment needs from its middle region

Two choices of a middle point for each source can be continued along the same second steps exactly when equally many
sources pick each middle point (`continues_iff_fibers`).  For finitely many sources, a composite assignment exists
exactly when, for some number `n b` of copies of each middle point `b`, the sources match onto the copies along the
first step and the copies have an assignment along the second (`assignment_compVia_iff`).
-/

set_option autoImplicit false

namespace Cascade.Matching
open _root_.Organization.Lift

/-- Sources that have picked middle points `f` can be sent on along `S`, each to its own target. -/
def Continues {A B C : Type} (f : A → B) (S : B → C → Prop) : Prop :=
  ∃ g : A → C, Function.Injective g ∧ ∀ a, S (f a) (g a)

theorem continues_iff_fibers {A B : Type} (f f' : A → B) :
    (∀ (C : Type) (S : B → C → Prop), Continues f S ↔ Continues f' S) ↔
      ∀ b, Nonempty ({a // f a = b} ≃ {a // f' a = b}) := by
  constructor
  · intro h b
    have emb : ∀ p q : A → B, Continues q (fun b a => p a = b) → Nonempty ({a // q a = b} ↪ {a // p a = b}) :=
      fun p q ⟨g, hg, hS⟩ => ⟨⟨fun a => ⟨g a, (hS a).trans a.2⟩, fun a a' e =>
        Subtype.ext (hg (congrArg Subtype.val e))⟩⟩
    have self : ∀ p : A → B, Continues p (fun b a => p a = b) := fun p => ⟨id, Function.injective_id, fun _ => rfl⟩
    obtain ⟨i⟩ := emb f' f ((h _ _).2 (self f'))
    obtain ⟨j⟩ := emb f f' ((h _ _).1 (self f))
    exact i.antisymm j
  · intro h
    have e := fun b => (h b).some
    let σ : A ≃ A := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f'))
    have hσ : ∀ a, f' (σ a) = f a := fun a => (e (f a) ⟨a, rfl⟩).2
    refine fun C S => ⟨fun ⟨g, hg, hS⟩ => ⟨g ∘ σ.symm, hg.comp σ.symm.injective, fun a => ?_⟩,
      fun ⟨g, hg, hS⟩ => ⟨g ∘ σ, hg.comp σ.injective, fun a => hσ a ▸ hS (σ a)⟩⟩
    simpa [← hσ] using hS (σ.symm a)

variable {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {U : Set A} {V : Set B} {W : Set C}

theorem assignment_compVia_iff [Finite U] :
    Assignment (compVia R S V) U W ↔ ∃ n : V → ℕ,
      Matching (fun a (p : Σ b, Fin (n b)) => R a p.1) U Set.univ ∧
        Assignment (fun (p : Σ b, Fin (n b)) c => S p.1 c) Set.univ W := by
  constructor
  · rintro ⟨g, hg, h⟩
    choose f hV hR hS using h
    let m : U → V := fun a => ⟨f a, hV a⟩
    let e : U ≃ Σ b, Fin (Nat.card {a // m a = b}) :=
      (Equiv.sigmaFiberEquiv m).symm.trans (Equiv.sigmaCongrRight fun b => Finite.equivFin (α := {a // m a = b}))
    refine ⟨_, ⟨fun a => ⟨e a, trivial⟩, (Equiv.Set.univ _).symm.bijective.comp e.bijective, fun a => ?_⟩,
      fun p => g (e.symm p.1), fun p q h => Subtype.ext (e.symm.injective (hg h)), fun p => ?_⟩
    · exact hR a
    · have := hS (e.symm p.1)
      rwa [show f (e.symm p.1) = p.1.1 from by
        rw [← congrArg Sigma.fst (e.apply_symm_apply p.1)]; rfl] at this
  · rintro ⟨n, h₁, h₂⟩
    obtain ⟨g, hg, h⟩ := assignment_compVia (assignment_of_matching h₁) h₂
    exact ⟨g, hg, fun a => let ⟨p, _, hR, hS⟩ := h a; ⟨p.1, p.1.2, hR, hS⟩⟩

end Cascade.Matching
