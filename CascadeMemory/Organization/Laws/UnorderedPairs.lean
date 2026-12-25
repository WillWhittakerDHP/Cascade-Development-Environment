import CascadeMemory.Organization.Laws.RelationalLaws
import Mathlib.Data.Sym.Sym2

/-!
# Laws on named relations, with unordered pairs as coordinates

When each unordered pair carries the names holding of it in either orientation, converse and exclusion become one
condition required of every pair.  With two distinct bearers, functionality and composition still are not separable.
-/

set_option autoImplicit false

namespace Cascade.Organization.SeparableLaws

variable {B N : Type}

/-- One condition, the same for every unordered pair, on the names holding in its two orientations, taken up to
exchange. -/
def PointwiseOnUnorderedPairs (L : Organization.Laws.Law B N B) : Prop :=
  ∃ T : Set (Sym2 (Set N)), ∀ c, L c ↔ ∀ a b, s({n | c n a b}, {n | c n b a}) ∈ T

/-- A condition for each pair on the names holding in its two orientations.  It may depend on the pair and on which
orientation is which. -/
def SeparableOnUnorderedPairs (L : Organization.Laws.Law B N B) : Prop :=
  ∃ A : B → B → Set (Set N × Set N), ∀ c, L c ↔ ∀ a b, ({n | c n a b}, {n | c n b a}) ∈ A a b

theorem converse_pointwiseOnUnorderedPairs (n₁ n₂ : N) : PointwiseOnUnorderedPairs (Converse (B := B) n₁ n₂) := by
  refine ⟨{e | ∀ u v, e = s(u, v) → (n₂ ∈ u ↔ n₁ ∈ v)}, fun c => ⟨fun h a b u v e => ?_, fun h a b => h a b _ _ rfl⟩⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
  exacts [h a b, h b a]

theorem excludes_pointwiseOnUnorderedPairs (n₁ n₂ : N) : PointwiseOnUnorderedPairs (Excludes (B := B) n₁ n₂) :=
  ⟨{e | ∀ u ∈ e, ¬ (n₁ ∈ u ∧ n₂ ∈ u)}, fun _ =>
    ⟨fun h a b => Sym2.ball.2 ⟨h a b, h b a⟩, fun h a b => (Sym2.ball.1 (h a b)).1⟩⟩

variable {a b : B} (hab : a ≠ b)
include hab

theorem functional_not_separableOnUnorderedPairs (n : N) :
    ¬ SeparableOnUnorderedPairs (Functional (B := B) n) := by
  rintro ⟨A, hA⟩
  refine hab ((hA fun _ x y => x = a ∧ (y = a ∨ y = b)).2 (fun x y => ?_) ⟨rfl, .inl rfl⟩ ⟨rfl, .inr rfl⟩)
  by_cases h : x = y
  · convert (hA fun _ x y => x = a ∧ y = a).1 (fun _ _ _ h h' => h.2.trans h'.2.symm) x y using 4 <;> grind
  · convert (hA fun _ x y => x = a ∧ y = b).1 (fun _ _ _ h h' => h.2.trans h'.2.symm) x y using 4 <;> grind

theorem composes_not_separableOnUnorderedPairs (n₁ n₂ n₃ : N) :
    ¬ SeparableOnUnorderedPairs (Composes (B := B) n₁ n₂ n₃) := by
  rintro ⟨A, hA⟩
  refine ((hA fun _ x y => x = a ∧ y = b ∨ x = b ∧ y = a).2 (fun x y => ?_) a b a (by simp) (by simp)).elim
    (fun h => hab h.2) (fun h => hab h.1)
  by_cases h : x = y
  · convert (hA fun _ _ _ => False).1 (fun _ _ _ h => h.elim) x y using 4 <;> grind
  · convert (hA fun _ x y => (x = a ∨ x = b) ∧ (y = a ∨ y = b)).1 (fun _ _ _ h h' => ⟨h.1, h'.2⟩) x y using 4 <;> grind

end Cascade.Organization.SeparableLaws
