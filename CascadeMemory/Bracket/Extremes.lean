import Cascade.Bracket
import Mathlib.Data.Set.Insert
import Mathlib.Order.Monotone.Basic

/-!
# What the extremes of a family decide

* A band `[a, b]` contains a monotone value throughout a family iff it does so at the family's bottom and top, and
  the comparisons may be made after any `ρ` that preserves and reflects the order (`forall_band_iff`).  With `ρ = id`
  and the least and greatest fixed points this is `Feedback.ResponseWarrants.band_iff`.  With the family of the one
  balance and `ρ` the strictly increasing residual, which is `0` there, it is
  `Feedback.ResponseWarrants.Loops.band_iff_residual_signs`.
* Monotonicity belongs to a question relative to a relation.  A question monotone along a relation is monotone
  along every finer one (`Mono.of_le`), and a family with a top along the finer has it along the coarser (`Tops.of_le`).
  Along equality every question is monotone, and only singletons have a top (`Observation.FibreConstancy.tops_eq_iff`).
* A bottom and a top may both lie outside the family, though they decide every monotone question
  (`extremes_not_mem`).  Hence they need not form a list of members with every answer, as `Cascade.AnswerExact` asks.
  Along an antisymmetric transitive relation they are members (`tops_iff_equiv`, `bottoms_iff_equiv`).
-/

set_option autoImplicit false

namespace Cascade.Bracket

variable {M : Type*} {le le' : M → M → Prop} {Γ : Set M} {b t : M}

theorem forall_band_iff {A C : Type*} [Preorder A] [Preorder C] (hb : Bottoms le Γ b) (ht : Tops le Γ t)
    {π : M → A} (hπ : ∀ x y, le x y → π x ≤ π y) {ρ : A → C} (hρ : ∀ x y, ρ x ≤ ρ y ↔ x ≤ y) (lo hi : A) :
    (∀ m ∈ Γ, lo ≤ π m ∧ π m ≤ hi) ↔ ρ lo ≤ ρ (π b) ∧ ρ (π t) ≤ ρ hi := by
  rw [hρ, hρ, ← forall_iff hb fun x y h (hx : lo ≤ π x) => hx.trans (hπ x y h),
    ← forall_iff (le := Function.swap le) (b := t) ht fun x y h (hx : π x ≤ hi) => (hπ y x h).trans hx]
  exact forall₂_and

theorem Mono.of_le {q : M → Prop} (h : Mono le q) (hle : le' ≤ le) : Mono le' q :=
  fun x y hxy => h x y (hle x y hxy)

theorem Tops.of_le (h : Tops le' Γ t) (hle : le' ≤ le) : Tops le Γ t :=
  ⟨fun m hm => hle m t (h.1 m hm), h.2.imp fun m hm => ⟨hm.1, hle t m hm.2⟩⟩

theorem extremes_not_mem :
    let le : Bool × Bool → Bool × Bool → Prop := fun x y => x.1 ≤ y.1
    let Γ : Set (Bool × Bool) := {(false, false), (true, false)}
    Bottoms le Γ (false, true) ∧ Tops le Γ (true, true) ∧ (false, true) ∉ Γ ∧ (true, true) ∉ Γ ∧
      Mono le (·.1 = true) := by
  simp [Bottoms, Tops, Mono]

end Cascade.Bracket
