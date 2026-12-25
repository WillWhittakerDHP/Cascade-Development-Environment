import Cascade.Answer.Field
import Mathlib.Data.Set.Prod

/-!
# Recombining marginals: the marginal hull as a Galois closure

* **Enlargements.**  Recombined marginals contain the joint family (`subset_hull`).  A determined answer over a superset
  is right whenever the exact family is nonempty (`over_determined_sound`); over an empty exact family a superset may be
  determined.  The hull of the empty family is empty, so recombining marginals can only turn a determined answer into
  several.  Ignoring a coupling can also turn an empty field into a determined one or into several answers
  (`coupling_false_underdetermined` and `coupling_empty_to_several` in
  `Cascade.Answer.Field.LawCharacterization.Counterexamples`).
* **The marginal hull is a Galois closure.**  Taking both projections is left adjoint to forming
  products (`hull_gc`); the marginal product `hull Γ` is the closure: extensive, monotone,
  idempotent, the least product containing `Γ` (`hull_least`), with the marginals of `Γ` (`hull_marginals`).
* **The field of the marginal product is the union of the fields of all families with the same marginals**
  (`field_hull_eq_iUnion`).  For nonempty `Γ` the hull is therefore determined `b` iff every family with the marginals
  of `Γ` is (`hull_determined_iff`, in the same namespace as the two examples above).
-/

namespace Cascade.Agreement.Rejoining.MarginalHull
open Cascade.Answer

variable {X Y A : Type}

/-! ## The readout under enlargement -/

theorem over_determined_sound {F F' : Set A} (h : F ⊆ F') (hne : F.Nonempty) {b : A}
    (h' : F' = {b}) : F = {b} := by
  subst h'
  exact (Set.Nonempty.subset_singleton_iff hne).1 h

/-! ## The marginal hull -/

/-- The marginal product (hull) of a family of pairs: the product of its two projections
(catalogues). -/
def hull {X Y : Type*} (Γ : Set (X × Y)) : Set (X × Y) := (Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ)

theorem subset_hull {X Y : Type*} (Γ : Set (X × Y)) : Γ ⊆ hull Γ := fun p hp =>
  ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩

/-! ## The Galois connection -/

theorem hull_gc {X Y : Type*} (Γ : Set (X × Y)) (S : Set X) (T : Set Y) :
    Γ ⊆ S ×ˢ T ↔ Prod.fst '' Γ ⊆ S ∧ Prod.snd '' Γ ⊆ T := by
  constructor
  · intro h
    exact ⟨by rintro _ ⟨p, hp, rfl⟩; exact (h hp).1, by rintro _ ⟨p, hp, rfl⟩; exact (h hp).2⟩
  · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 ⟨p, hp, rfl⟩, h2 ⟨p, hp, rfl⟩⟩

theorem hull_mono {X Y : Type*} {Γ Δ : Set (X × Y)} (h : Γ ⊆ Δ) : hull Γ ⊆ hull Δ :=
  Set.prod_mono (Set.image_mono h) (Set.image_mono h)

theorem hull_least {X Y : Type*} (Γ : Set (X × Y)) (S : Set X) (T : Set Y) :
    Γ ⊆ S ×ˢ T ↔ hull Γ ⊆ S ×ˢ T := by
  rw [hull_gc, hull]
  constructor
  · rintro ⟨h1, h2⟩; exact Set.prod_mono h1 h2
  · intro h
    rcases Γ.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have hx : (Prod.fst '' Γ).Nonempty := ⟨p.1, p, hp, rfl⟩
      have hy : (Prod.snd '' Γ).Nonempty := ⟨p.2, p, hp, rfl⟩
      exact (Set.prod_subset_prod_iff.1 h).elim id (fun h' => h'.elim
        (fun e => absurd e hx.ne_empty) (fun e => absurd e hy.ne_empty))

theorem hull_marginals {X Y : Type*} (Γ : Set (X × Y)) :
    Prod.fst '' hull Γ = Prod.fst '' Γ ∧ Prod.snd '' hull Γ = Prod.snd '' Γ := by
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [hull]
  · have hx : (Prod.fst '' Γ).Nonempty := ⟨p.1, p, hp, rfl⟩
    have hy : (Prod.snd '' Γ).Nonempty := ⟨p.2, p, hp, rfl⟩
    exact ⟨Set.fst_image_prod _ hy, Set.snd_image_prod hx _⟩

theorem hull_idem {X Y : Type*} (Γ : Set (X × Y)) : hull (hull Γ) = hull Γ := by
  rw [hull, (hull_marginals Γ).1, (hull_marginals Γ).2]; rfl

theorem field_hull_eq_iUnion (Γ : Set (X × Y)) (q : X × Y → A) :
    Field (hull Γ) q =
      ⋃ Δ ∈ {Δ : Set (X × Y) | Prod.fst '' Δ = Prod.fst '' Γ ∧ Prod.snd '' Δ = Prod.snd '' Γ},
        Field Δ q := by
  apply Set.Subset.antisymm
  · intro a ha
    exact Set.mem_biUnion (x := hull Γ) (hull_marginals Γ) ha
  · refine Set.iUnion₂_subset fun Δ hΔ => ?_
    have : hull Δ = hull Γ := by rw [hull, hΔ.1, hΔ.2]; rfl
    exact Field.mono (this ▸ subset_hull Δ) q

end Cascade.Agreement.Rejoining.MarginalHull
