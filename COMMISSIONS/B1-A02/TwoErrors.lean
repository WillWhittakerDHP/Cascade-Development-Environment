import Cascade.Answer.Field
import Cascade.Assembly
import Mathlib.Data.Set.Prod

/-!
# B1-A02 — the two errors of §5.3 as one inequality, and the marginal hull as a Galois closure

* **One inequality, two regimes.**  Both errors of Book I §5.3 evaluate a superset of the exact
  family on the coordinates the question reads: recombined marginals contain the joint family
  (`subset_hull`), and a factor evaluated alone contains the projection of any coupled join onto
  it (`fst_join_subset`).  By monotonicity both only enlarge the field.  A determined answer over
  the superset is right when the exact family is nonempty (`over_determined_sound`); over an empty
  exact family any field is possible.  The two errors are the two non-monotone steps of the readout
  "empty / one answer / several answers" under enlargement: `∅ → {b}` (spurious confidence, the
  coupling error) and `{b} → several` (false underdetermination, the marginal error).
  Under-approximation makes the reverse steps (`under_steps`).
* **The marginal hull is a Galois closure.**  Taking both projections is left adjoint to forming
  products (`hull_gc`); the marginal product `hull Γ` is the closure: extensive, monotone,
  idempotent, the least product containing `Γ` (`hull_least`).
* **The marginal product is the best sound answer from marginals.**  The field over the hull is
  the union of the fields over all families with the same marginals (`field_hull_eq_iUnion`), so
  any procedure that sees only the marginals and never errs on a determined answer must report at
  least the field over the hull.
-/

namespace B1A02.TwoErrors
open Cascade.Answer

variable {X Y A : Type}

/-! ## The readout under enlargement -/

/-- Over a nonempty exact field, a determined answer over a superset is right. -/
theorem over_determined_sound {F F' : Set A} (h : F ⊆ F') (hne : F.Nonempty) {b : A}
    (h' : F' = {b}) : F = {b} := by
  subst h'
  exact (Set.Nonempty.subset_singleton_iff hne).1 h

/-- Over an empty exact field, any field is an enlargement: a superset may be determined. -/
theorem over_empty_any (F' : Set A) : (∅ : Set A) ⊆ F' := Set.empty_subset _

/-- Field enlargement never moves between two different determined answers, never from a
determined answer to the empty field, and never from several answers to fewer than two. -/
theorem over_steps {F F' : Set A} (h : F ⊆ F') :
    (∀ b c, F = {b} → F' = {c} → b = c) ∧
    (∀ b, F = {b} → F'.Nonempty) ∧
    (∀ b c, b ∈ F → c ∈ F → b ≠ c → b ∈ F' ∧ c ∈ F') := by
  refine ⟨fun b c hb hc => ?_, fun b hb => ⟨b, h (hb ▸ rfl)⟩, fun b c hb hc _ => ⟨h hb, h hc⟩⟩
  have : b ∈ F' := h (hb ▸ rfl)
  rw [hc] at this; exact this

/-- Under-approximation (`F' ⊆ F`) makes the reverse steps: from several answers to one, and from
one answer to none, both possible. -/
theorem under_steps :
    (({true} : Set Bool) ⊆ {true, false} ∧ ({true, false} : Set Bool) ≠ {true}) ∧
    ((∅ : Set Bool) ⊆ {true}) := by
  refine ⟨⟨by simp, fun h => ?_⟩, Set.empty_subset _⟩
  have : false ∈ ({true} : Set Bool) := h ▸ (by simp)
  simp at this

/-! ## Both §5.3 errors are enlargements -/

/-- The projection of a coupled join onto a factor lies in that factor: evaluating the factor
alone is an over-approximation, whatever the coupling. -/
theorem fst_join_subset (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) :
    Prod.fst '' Cascade.Assembly.join Γ₁ Γ₂ K ⊆ Γ₁ := by
  rintro _ ⟨p, hp, rfl⟩; exact hp.1

/-- The marginal product (hull) of a family of pairs. -/
def hull (Γ : Set (X × Y)) : Set (X × Y) := (Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ)

theorem subset_hull (Γ : Set (X × Y)) : Γ ⊆ hull Γ := fun p hp =>
  ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩

/-! ## The Galois connection -/

/-- **Projections ⊣ products.** -/
theorem hull_gc (Γ : Set (X × Y)) (S : Set X) (T : Set Y) :
    Γ ⊆ S ×ˢ T ↔ Prod.fst '' Γ ⊆ S ∧ Prod.snd '' Γ ⊆ T := by
  constructor
  · intro h
    exact ⟨by rintro _ ⟨p, hp, rfl⟩; exact (h hp).1, by rintro _ ⟨p, hp, rfl⟩; exact (h hp).2⟩
  · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 ⟨p, hp, rfl⟩, h2 ⟨p, hp, rfl⟩⟩

theorem hull_mono {Γ Δ : Set (X × Y)} (h : Γ ⊆ Δ) : hull Γ ⊆ hull Δ :=
  Set.prod_mono (Set.image_mono h) (Set.image_mono h)

/-- The hull is the least product containing the family. -/
theorem hull_least (Γ : Set (X × Y)) (S : Set X) (T : Set Y) :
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

/-- The marginals of the hull are the marginals of the family. -/
theorem hull_marginals (Γ : Set (X × Y)) :
    Prod.fst '' hull Γ = Prod.fst '' Γ ∧ Prod.snd '' hull Γ = Prod.snd '' Γ := by
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [hull]
  · have hx : (Prod.fst '' Γ).Nonempty := ⟨p.1, p, hp, rfl⟩
    have hy : (Prod.snd '' Γ).Nonempty := ⟨p.2, p, hp, rfl⟩
    exact ⟨Set.fst_image_prod _ hy, Set.snd_image_prod hx _⟩

theorem hull_idem (Γ : Set (X × Y)) : hull (hull Γ) = hull Γ := by
  rw [hull, (hull_marginals Γ).1, (hull_marginals Γ).2]; rfl

/-- **The marginal product is the best sound answer from marginals**: its field is the union of the
fields of all families with the same marginals. -/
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

end B1A02.TwoErrors
