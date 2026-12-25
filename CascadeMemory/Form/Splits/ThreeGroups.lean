import CascadeMemory.Form.Splits.CrossedCuts
import CascadeMemory.Form.Splits.RelativeSplits

/-!
# Two gates on three groups

Every partition of three coordinates other than the one-block partition is the discrete one or separates one
coordinate from the other two (`eq_bot_or_single`), so with `AndSplitFine.coarsen` and `OrSplitFine.coarsen` the
splits along the three `{i} | rest` cover all proper ones.  A conjunction along the rows and a disjunction along
the columns of a square of groups `A B / C D` become, once the state of `A` is fixed, two splits of three groups:
the conjunction separates `B`, the disjunction separates `C` (`slice_splits`).

Every table with both splits lies inside the set where the conjunction and the disjunction agree, and there its
verdict is the conjunction's, so two admitted states with different verdicts in the table differ in the conjunction's
verdict too (`subset_agreement`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RelativeSplit

theorem eq_bot_or_single (r : Setoid (Fin 3)) (h : r ≠ ⊤) :
    r = ⊥ ∨ ∃ i, ∀ a b, r a b ↔ a = b ∨ a ≠ i ∧ b ≠ i := by
  classical
  have key : ∀ f : Fin 3 → Fin 3 → Bool, (∀ a, f a a) → (∀ a b, f a b → f b a) → (∀ a b c, f a b → f b c → f a c) →
      (∀ a b, f a b) ∨ (∀ a b, f a b → a = b) ∨ ∃ i, ∀ a b, f a b ↔ a = b ∨ a ≠ i ∧ b ≠ i := by decide +kernel
  have := key (fun a b => decide (r a b)) (by simp) (by simpa using fun a b => r.symm)
    (by simpa using fun a b c => r.trans)
  simp only [decide_eq_true_eq] at this
  rcases this with h1 | h1 | h1
  · exact absurd (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => h1 a b⟩) h
  · exact .inl (Setoid.ext fun a b => ⟨h1 a b, fun e => e ▸ r.refl a⟩)
  · exact .inr h1

theorem slice_splits {A B C D : Type} {Γ : Set (A × B × C × D)} {T : A × B × C × D → Bool}
    {f : A → B → Bool} {g : C → D → Bool} {p : A → C → Bool} {q : B → D → Bool}
    (hA : ∀ a b c d, (a, b, c, d) ∈ Γ → T (a, b, c, d) = CrossedCuts.rowAnd f g a b c d)
    (hO : ∀ a b c d, (a, b, c, d) ∈ Γ → T (a, b, c, d) = CrossedCuts.colOr p q a b c d) (a : A) :
    AndSplit1 {y | (a, y) ∈ Γ} (fun y => T (a, y)) ∧ OrSplit2 {y | (a, y) ∈ Γ} (fun y => T (a, y)) :=
  ⟨⟨f a, g, fun _ h => hA _ _ _ _ h⟩, ⟨p a, q, fun _ h => hO _ _ _ _ h⟩⟩

theorem subset_agreement {A B C D : Type} {Γ : Set (A × B × C × D)} {T : A × B × C × D → Bool}
    {f : A → B → Bool} {g : C → D → Bool} {p : A → C → Bool} {q : B → D → Bool}
    (hA : ∀ a b c d, (a, b, c, d) ∈ Γ → T (a, b, c, d) = CrossedCuts.rowAnd f g a b c d)
    (hO : ∀ a b c d, (a, b, c, d) ∈ Γ → T (a, b, c, d) = CrossedCuts.colOr p q a b c d) :
    Γ ⊆ {x | CrossedCuts.rowAnd f g x.1 x.2.1 x.2.2.1 x.2.2.2 = CrossedCuts.colOr p q x.1 x.2.1 x.2.2.1 x.2.2.2} ∧
      ∀ x ∈ Γ, ∀ x' ∈ Γ, T x ≠ T x' →
        CrossedCuts.rowAnd f g x.1 x.2.1 x.2.2.1 x.2.2.2 ≠ CrossedCuts.rowAnd f g x'.1 x'.2.1 x'.2.2.1 x'.2.2.2 :=
  ⟨fun ⟨a, b, c, d⟩ h => (hA a b c d h).symm.trans (hO a b c d h),
    fun ⟨a, b, c, d⟩ h ⟨a', b', c', d'⟩ h' => by rw [hA a b c d h, hA a' b' c' d' h']; exact id⟩

end Cascade.Form.Splits.RelativeSplit
