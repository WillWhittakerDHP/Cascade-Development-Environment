import Research.CoherentIdentification

/-!
# Probes of card vp7t4e68 (B021, critic-2)

* `count_statement_independent_of_sigma` : the statement of
  `Triangle.twisted_preserves_constant_counts` does not mention `twisted`; it holds for any
  pair of descriptions with the same cardinality.
* `determinate_of_no_consistent` : `Determinate` holds vacuously for every pair when no
  choice is consistent.
* `forall_ident_ne_iff` : under the criterion, a and b receive distinct identifiers under every
  assignment iff their classes are joined by a pushed-forward conflict (forced distinctness),
  the counterpart of `forall_ident_eq_iff`.
-/

universe u

namespace CoherentIdentification

open Relation Network Triangle

/-- The count statement holds for any equivalence, not only `twisted`. -/
theorem count_statement_independent_of_sigma {P : Type*} [DecidableEq P] (c v : P)
    (e : Link) :
    (Finset.univ.filter (fun x : Parts e.src => (fun _ => c) x = v)).card =
      (Finset.univ.filter (fun y : Parts e.tgt => (fun _ => c) y = v)).card := rfl

/-- The only-twisted family. -/
def S3 : ∀ e : Link, Set (Parts e.src ≃ Parts e.tgt) := fun e => {twisted e}

theorem no_consistent_S3 (c : Choice) : ¬ Consistent S3 c := by
  rintro ⟨hmem, hid⟩
  have : c = twisted := funext fun e => hmem e
  subst this
  exact twisted_no_ident hid

/-- Vacuity: with no consistent choice every identification question is "determinate",
in both directions at once. -/
theorem determinate_of_no_consistent (a b : Σ d, Parts d) :
    (∀ c, Consistent S3 c → Identified c a b) ∧ (∀ c, Consistent S3 c → ¬ Identified c a b) :=
  ⟨fun c hc => absurd hc (no_consistent_S3 c), fun c hc => absurd hc (no_consistent_S3 c)⟩

section ForcedDistinct

variable {V : Type u}

/-- Forced distinctness: under the criterion, `a` and `b` get distinct identifiers under every
assignment iff their classes are joined by a conflict. -/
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
    · have h1 : f x = f a := eq_of_eqvGen hf.1 (quotMk_eq_iff.mp hx)
      have h2 : f y = f b := eq_of_eqvGen hf.1 (quotMk_eq_iff.mp hy)
      exact hf.2 x y hxy (by rw [h1, h2, hfab])
    · have h1 : f x = f b := eq_of_eqvGen hf.1 (quotMk_eq_iff.mp hx)
      have h2 : f y = f a := eq_of_eqvGen hf.1 (quotMk_eq_iff.mp hy)
      exact hf.2 x y hxy (by rw [h1, h2, hfab])

end ForcedDistinct

end CoherentIdentification
