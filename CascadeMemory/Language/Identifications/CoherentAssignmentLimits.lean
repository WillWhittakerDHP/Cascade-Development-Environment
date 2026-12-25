import CascadeMemory.Language.Identifications.CoherentAssignment

/-!
# Forced distinctness, and determinacy when no choice is consistent

* `forall_ident_ne_iff`: when identifiers exist, `a` and `b` receive distinct identifiers under every assignment iff
  their classes are joined by a pushed-forward conflict; the counterpart of `forall_ident_eq_iff`.
* `determinate_of_no_consistent`: when the twisted triangle is the only choice, none is consistent, and every question
  of identification is determinate with both answers at once.
-/

universe u

namespace Cascade.Language.Identifications.CoherentAssignment

open Relation Network Examples.TwistedTriangle


/-- The only-twisted family. -/
def S3 : ∀ e : Link, Set (Parts e.src ≃ Parts e.tgt) := fun e => {twisted e}

theorem no_consistent_S3 (c : Choice) : ¬ Consistent S3 c := by
  rintro ⟨hmem, hid⟩
  have : c = twisted := funext fun e => hmem e
  subst this
  exact twisted_no_ident hid

theorem determinate_of_no_consistent (a b : Σ d, Parts d) :
    (∀ c, Consistent S3 c → Identified c a b) ∧ (∀ c, Consistent S3 c → ¬ Identified c a b) :=
  ⟨fun c hc => absurd hc (no_consistent_S3 c), fun c hc => absurd hc (no_consistent_S3 c)⟩

section ForcedDistinct

variable {V : Type u}

theorem forall_ident_ne_iff {E D : V → V → Prop} (hc : ∀ a b, D a b → ¬ EqvGen E a b)
    (a b : V) :
    (∀ (I : Type u) (f : V → I), IsIdent E D f → f a ≠ f b) ↔
      (QConflict E D (Quot.mk _ a) (Quot.mk _ b) ∨ QConflict E D (Quot.mk _ b) (Quot.mk _ a)) := by
  classical
  have hloop := (loopFree_iff E D).2 hc
  constructor
  · intro h
    by_contra hn
    rw [not_or] at hn
    obtain ⟨hab, hba⟩ := hn
    obtain ⟨qa, hqa⟩ : ∃ q : Quot (EqvGen E), q = Quot.mk _ a := ⟨_, rfl⟩
    obtain ⟨qb, hqb⟩ : ∃ q : Quot (EqvGen E), q = Quot.mk _ b := ⟨_, rfl⟩
    rw [← hqa, ← hqb] at hab hba
    have hg : ∀ p q, QConflict E D p q →
        (if p = qb then qa else p) ≠ (if q = qb then qa else q) := by
      intro p q hpq
      have hpq' : p ≠ q := fun h => hloop p (h ▸ hpq)
      by_cases hp : p = qb <;> by_cases hq : q = qb
      · exact absurd (hp.trans hq.symm) hpq'
      · rw [if_pos hp, if_neg hq]
        intro hqa'
        subst hp hqa'
        exact hba hpq
      · rw [if_neg hp, if_pos hq]
        intro hpa
        subst hq hpa
        exact hab hpq
      · rw [if_neg hp, if_neg hq]
        exact hpq'
    let f : V → Quot (EqvGen E) := fun x =>
      if Quot.mk (EqvGen E) x = qb then qa else Quot.mk (EqvGen E) x
    have hf : IsIdent E D f :=
      ⟨fun x y hxy => by
          simp only [f, Quot.sound (EqvGen.rel x y hxy)],
        fun x y hxy => hg _ _ ⟨x, y, hxy, rfl, rfl⟩⟩
    apply h _ f hf
    show (if Quot.mk (EqvGen E) a = qb then qa else Quot.mk (EqvGen E) a) =
      (if Quot.mk (EqvGen E) b = qb then qa else Quot.mk (EqvGen E) b)
    rw [← hqa, ← hqb, if_pos rfl]
    split <;> rfl
  · rintro (⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩) I f hf hfab
    · have h1 : f x = f a := eq_of_eqvGen hf.1 (Quotient.exact (s := EqvGen.setoid E) hx)
      have h2 : f y = f b := eq_of_eqvGen hf.1 (Quotient.exact (s := EqvGen.setoid E) hy)
      exact hf.2 x y hxy (by rw [h1, h2, hfab])
    · have h1 : f x = f b := eq_of_eqvGen hf.1 (Quotient.exact (s := EqvGen.setoid E) hx)
      have h2 : f y = f a := eq_of_eqvGen hf.1 (Quotient.exact (s := EqvGen.setoid E) hy)
      exact hf.2 x y hxy (by rw [h1, h2, hfab])

end ForcedDistinct

end Cascade.Language.Identifications.CoherentAssignment
