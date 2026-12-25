import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations
import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly
import CascadeMemory.Assembly.FieldLocality.Rectangles
import Cascade.Relational
import Mathlib.Order.Setoid.Basic
import Mathlib.Basic.Rel

open Cascade.Sufficiency.PointDetermination (ext ext_descent_iff)


/-!
# Equivalent forms of `Resolves`, of additive extension and of amalgamation

* `Resolves D α f` is `Function.FactorsThrough` on `D` (`resolves_iff_factorsThrough`), and on the whole carrier
  `Setoid.ker α ≤ Setoid.ker f` (`resolves_univ_iff_ker_le`).  `Recognizes` is `Resolves` for a `Prop`-valued payload
  (`recognizes_iff_resolves`), and `RightSat` and `LeftSat` are `Resolves` on the whole carrier for the row and the
  column payload (`rightSat_iff_resolves_univ`, `leftSat_iff_resolves_univ`).
* `SuffOn` carries a decoder.  With an empty family, an empty answer type and an inhabited view type `Resolves` holds
  and there is no decoder (`resolves_without_decoder`).
* The additive extension of a contribution is a relation image (`ext_eq_setRel_image`) and a bounded union
  (`ext_eq_biUnion`).
* A family amalgamates iff its pair image is the fibre product of its part images over the interface
  (`amalg_iff_image_eq_join`).  The product family of `FibreConstancy.amalg_without_fd` amalgamates, and its inside
  readout is not a function of the interface value (`prod_no_fdins`).
-/

namespace Cascade.Observation.PointDetermination.Correspondences
open Cascade.Observation Cascade.Sufficiency Cascade.Assembly

/-! ## 1. The pointwise predicate and its instances -/
section Pointwise
variable {M V A : Type}

theorem resolves_iff_factorsThrough (D : Set M) (α : M → V) (f : M → A) :
    Resolves D α f ↔ Function.FactorsThrough (fun m : D => f m) (fun m : D => α m) :=
  ⟨fun h a b e => h a a.2 b b.2 e, fun h m hm m' hm' e => @h ⟨m, hm⟩ ⟨m', hm'⟩ e⟩

theorem resolves_univ_iff_ker_le (α : M → V) (f : M → A) :
    Resolves Set.univ α f ↔ Setoid.ker α ≤ Setoid.ker f :=
  ⟨fun h a b e => h a trivial b trivial e, fun h _ _ _ _ e => h e⟩

theorem recognizes_iff_resolves (D : Set M) (α : M → V) (e : M → Prop) :
    Recognizes D α e ↔ Resolves D α e :=
  ⟨fun h m hm m' hm' hα => propext (h m hm m' hm' hα),
   fun h m hm m' hm' hα => by rw [h m hm m' hm' hα]⟩

theorem rightSat_iff_resolves_univ {γ : Type} (h : M → V) (S : M → γ → Prop) :
    Cascade.Relational.RightSat h S ↔ Resolves Set.univ h (fun m => {c | S m c}) := by
  constructor
  · intro hs m _ m' _ e; ext c
    exact ⟨fun hc => hs m' m c e.symm hc, fun hc => hs m m' c e hc⟩
  · intro hr m m' c e hc
    have hrow : {c | S m c} = {c | S m' c} := hr m trivial m' trivial e
    have h2 : c ∈ {c | S m' c} := hc
    rw [← hrow] at h2; exact h2

theorem leftSat_iff_resolves_univ {α' : Type} (R : α' → M → Prop) (h : M → V) :
    Cascade.Relational.LeftSat R h ↔ Resolves Set.univ h (fun m => {a | R a m}) := by
  constructor
  · intro hs m _ m' _ e; ext a
    exact ⟨fun ha => hs a m m' ha e, fun ha => hs a m' m ha e.symm⟩
  · intro hr a m m' ha e
    have hcol : {a | R a m} = {a | R a m'} := hr m trivial m' trivial e
    have h2 : a ∈ {a | R a m} := ha
    rw [hcol] at h2; exact h2

theorem resolves_without_decoder :
    Resolves (∅ : Set Empty) (fun _ => ()) (fun e : Empty => e) ∧
      ¬ ∃ q' : Unit → Empty, SuffOn (∅ : Set Empty) (fun e : Empty => e) (fun _ => ()) q' :=
  ⟨fun m hm => absurd hm (Set.notMem_empty m), fun ⟨q', _⟩ => (q' ()).elim⟩

end Pointwise

/-! ## 2. The additive extension is Mathlib's relation image / bounded union -/
section Additive
variable {M X : Type}

theorem ext_eq_setRel_image (R : M → Set X) (Γ : Set M) :
    PointDetermination.ext R Γ = SetRel.image {p : M × X | p.2 ∈ R p.1} Γ := rfl

theorem ext_eq_biUnion (R : M → Set X) (Γ : Set M) :
    PointDetermination.ext R Γ = ⋃ m ∈ Γ, R m := by
  ext x; simp [PointDetermination.ext]

end Additive

/-! ## 3. Functional dependence on the interface value; amalgamation as fibre product -/
section FD
variable {M X Y I : Type} {Γ : Set M}

/-! The functional dependencies of the outside and of the inside readout on the interface value
(`∀ m ∈ Γ, ∀ m' ∈ Γ, val S m = val S m' → S.out m = S.out m'`, and the same for `S.ins`)
are `Resolves Γ (val S) S.out` and `Resolves Γ (val S) S.ins`. -/

theorem prod_no_fdins :
    ¬ Resolves Set.univ (val (FieldLocality.Rectangles.rectangle Bool Bool))
      (FieldLocality.Rectangles.rectangle Bool Bool).ins :=
  fun h => by
  have := h (true, true) trivial (false, true) trivial rfl
  simp [FieldLocality.Rectangles.rectangle] at this

theorem amalg_iff_image_eq_join (S : PreSurgery Γ X Y I) :
    Amalg S ↔ (fun m => (S.ins m, S.out m)) '' Γ =
      join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by
  constructor
  · intro hA
    ext ⟨x, y⟩; constructor
    · rintro ⟨m, hm, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, e⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' e
      refine ⟨m'', hm'', ?_⟩
      show (S.ins m'', S.out m'') = (S.ins m, S.out m')
      rw [e1, e2]
  · intro h m hm m' hm' e
    have : (S.ins m, S.out m') ∈ join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) :=
      ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, e⟩
    rw [← h] at this
    obtain ⟨m'', hm'', he⟩ := this
    simp only [Prod.mk.injEq] at he
    exact ⟨m'', hm'', he.1, he.2⟩

end FD
end Cascade.Observation.PointDetermination.Correspondences
