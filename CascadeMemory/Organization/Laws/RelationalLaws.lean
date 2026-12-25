import CascadeMemory.Organization.Laws.Separable
import Mathlib.Logic.Relation
import Mathlib.Logic.Relator
import Mathlib.Order.Disjoint
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Laws on named relations, by coordinates

A family `n : N → B → B → Prop` of named relations is a classification in two ways: its bearers may be the sources,
each with its rows (`Law B N B`), or the ordered pairs (`onPairs`).  Whether a law is separable depends on that
choice: functionality is pointwise on rows and, with two distinct bearers, not separable on pairs.  Converse and
composition are then separable on neither: `separable_of_onPairs` carries failure on rows to pairs.  Exclusion is
pointwise on pairs, hence on rows (`pointwise_of_onPairs`).
-/

set_option autoImplicit false

namespace Cascade.Organization.SeparableLaws
open Organization.Laws _root_.Organization.Perspectives

variable {B N : Type}

/-- A law on named relations, read with the ordered pairs as bearers. -/
def onPairs (L : Organization.Laws.Law B N B) : Organization.Laws.Law (B × B) N Unit :=
  fun c => L fun n a b => c n (a, b) ()

/-- No pair stands in both relations. -/
def Excludes (n₁ n₂ : N) : Organization.Laws.Law B N B := fun c => ∀ a b, ¬ (c n₁ a b ∧ c n₂ a b)

/-- Each source has at most one target. -/
def Functional (n : N) : Organization.Laws.Law B N B := fun c => Relator.RightUnique (c n)

/-- The second relation is the converse of the first. -/
def Converse (n₁ n₂ : N) : Organization.Laws.Law B N B := fun c => ∀ a b, c n₂ a b ↔ c n₁ b a

/-- A step of the first relation followed by one of the second is a step of the third. -/
def Composes (n₁ n₂ n₃ : N) : Organization.Laws.Law B N B :=
  fun c => ∀ a b d, c n₁ a b → c n₂ b d → c n₃ a d

theorem separable_of_onPairs {L : Organization.Laws.Law B N B} (h : Separable (onPairs L)) : Separable L := by
  obtain ⟨A, hA⟩ := h
  exact ⟨fun a => {s | ∀ b, (fun n => {_u | b ∈ s n}) ∈ A (a, b)},
    fun c => (hA fun n x _ => c n x.1 x.2).trans Prod.forall⟩

theorem pointwise_of_onPairs {L : Organization.Laws.Law B N B} (h : Pointwise (onPairs L)) :
    Pointwise L := by
  obtain ⟨A, hA⟩ := h
  exact ⟨{s | ∀ b, (fun n => {_u | b ∈ s n}) ∈ A}, fun c => (hA fun n x _ => c n x.1 x.2).trans Prod.forall⟩

theorem excludes_onPairs_pointwise (n₁ n₂ : N) : Pointwise (onPairs (B := B) (Excludes n₁ n₂)) :=
  ⟨{t | ¬ (() ∈ t n₁ ∧ () ∈ t n₂)}, fun c => (Prod.forall (p := fun x => ¬ (c n₁ x () ∧ c n₂ x ()))).symm⟩

theorem functional_pointwise (n : N) : Pointwise (Functional (B := B) n) :=
  ⟨{t | (t n).Subsingleton}, fun _ => ⟨fun h _ _ hx _ hy => h hx hy, fun h a _ _ hx hy => h a hx hy⟩⟩

variable {a b : B} (hab : a ≠ b)
include hab

theorem functional_onPairs_not_separable (n : N) : ¬ Separable (onPairs (B := B) (Functional n)) := by
  intro h
  have : Relator.RightUnique fun x y => (x, y) = (a, a) ∨ (x, y) = (a, b) :=
    (separable_iff_mixing _).1 h (fun _ x _ => x = (a, a) ∨ x = (a, b)) fun x => ?_
  · exact hab (this (.inl rfl) (.inr rfl))
  by_cases hx : x = (a, a)
  · exact ⟨fun _ y _ => y = (a, a), fun _ _ _ h h' => by simp_all, by funext m; ext y; simp [sig, hx]⟩
  · exact ⟨fun _ y _ => y = (a, b), fun _ _ _ h h' => by simp_all, by funext m; ext y; simp [sig, hx]⟩

theorem converse_not_separable (n₁ n₂ : N) : ¬ Separable (Converse (B := B) n₁ n₂) := by
  intro h
  let c : Classif B N B := fun m x y => m = n₁ ∧ x = a ∧ y = b ∨ m = n₂ ∧ x = b ∧ y = a
  have := (separable_iff_mixing _).1 h (fun m x y => x = a ∧ c m x y) (fun x => ?_) b a
  · simp [c, hab.symm] at this
  by_cases hx : x = a
  · exact ⟨c, fun _ _ => by simp only [c]; tauto, by funext m; ext y; simp [sig, hx]⟩
  · exact ⟨fun _ _ _ => False, fun _ _ => Iff.rfl, by funext m; ext y; simp [sig, hx]⟩

theorem composes_not_separable (n₁ n₂ n₃ : N) : ¬ Separable (Composes (B := B) n₁ n₂ n₃) := by
  intro h
  have := (separable_iff_mixing _).1 h (fun m x y => m = n₁ ∧ x = a ∧ y = b ∨ m = n₂ ∧ x = b ∧ y = a)
    (fun x => ?_) a b a (by simp) (by simp)
  · simp [hab] at this
  by_cases hx : x = a
  · exact ⟨fun m x y => m = n₁ ∧ x = a ∧ y = b, fun _ _ _ h h' => (hab (h'.2.1.symm.trans h.2.2)).elim,
      by funext m; ext y; simp [sig, hx, hab]⟩
  · exact ⟨fun m x y => m = n₂ ∧ x = b ∧ y = a, fun _ _ _ h h' => (hab (h.2.2.symm.trans h'.2.1)).elim,
      by funext m; ext y; simp [sig, hx]⟩

end Cascade.Organization.SeparableLaws
