import CascadeMemory.Organization.Occurrence.SpanMultiplicity

/-!
# When a composite occurrence is determined by its ends

Two ends have exactly one occurrence of a composite between them exactly when one middle contributes, and it has one
occurrence on each leg (`existsUnique_spanEnds_iff`).  So the composite of two simple legs is simple exactly when no
two ends are joined through two different middles, and `Examples.SpanComposition.two_middles_mult` is a composite of
simple legs that is not simple.  Simple legs are not necessary: parallel occurrences on a leg at a middle that does not
contribute change nothing (`simple_with_unused_parallel`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.SpanMultiplicity

open _root_.Organization.Occurrence

variable {O₁ O₂ A B C : Type} {e₁ : O₁ → A × B} {e₂ : O₂ → B × C}

theorem spanEnds_eq_iff {o : SpanComp e₁ e₂} {a : A} {c : C} :
    spanEnds e₁ e₂ o = (a, c) ↔ ∃ b, e₁ o.1.1 = (a, b) ∧ e₂ o.1.2 = (b, c) := by
  have := o.2
  simp only [spanEnds, Prod.ext_iff] at this ⊢
  grind

theorem existsUnique_spanEnds_iff {a : A} {c : C} : (∃! o, spanEnds e₁ e₂ o = (a, c)) ↔
    ∃ b, (∃! i, e₁ i = (a, b)) ∧ (∃! j, e₂ j = (b, c)) ∧ ∀ b', img e₁ a b' → img e₂ b' c → b' = b := by
  simp only [spanEnds_eq_iff]
  constructor
  · rintro ⟨⟨⟨i, j⟩, h⟩, ⟨b, hi, hj⟩, hu⟩
    have key (b' : B) (i' : O₁) (j' : O₂) (hi' : e₁ i' = (a, b')) (hj' : e₂ j' = (b', c)) : i' = i ∧ j' = j :=
      Prod.ext_iff.1 (congrArg Subtype.val (hu ⟨(i', j'), by simp [hi', hj']⟩ ⟨b', hi', hj'⟩))
    exact ⟨b, ⟨i, hi, fun i' h' => (key b i' j h' hj).1⟩, ⟨j, hj, fun j' h' => (key b i j' hi h').2⟩,
      fun b' ⟨i', h1⟩ ⟨j', h2⟩ => by simpa [(key b' i' j' h1 h2).1, hi, eq_comm] using h1⟩
  · rintro ⟨b, ⟨i, hi, hiu⟩, ⟨j, hj, hju⟩, hb⟩
    refine ⟨⟨(i, j), by simp [hi, hj]⟩, ⟨b, hi, hj⟩, fun o ⟨b', h1, h2⟩ => ?_⟩
    obtain rfl := hb b' ⟨_, h1⟩ ⟨_, h2⟩
    exact Subtype.ext (Prod.ext (hiu _ h1) (hju _ h2))

theorem simple_spanEnds_iff (h₁ : Simple e₁) (h₂ : Simple e₂) : Simple (spanEnds e₁ e₂) ↔
    ∀ a c b b', img e₁ a b → img e₂ b c → img e₁ a b' → img e₂ b' c → b = b' := by
  constructor
  · rintro h a c b b' ⟨i, hi⟩ ⟨j, hj⟩ ⟨i', hi'⟩ ⟨j', hj'⟩
    have := @h ⟨(i, j), by simp [hi, hj]⟩ ⟨(i', j'), by simp [hi', hj']⟩
      ((spanEnds_eq_iff.2 ⟨b, hi, hj⟩).trans (spanEnds_eq_iff.2 ⟨b', hi', hj'⟩).symm)
    obtain rfl : i = i' := (Prod.ext_iff.1 (congrArg Subtype.val this)).1
    exact (Prod.ext_iff.1 (hi.symm.trans hi')).2
  · intro h o o' ho
    obtain ⟨b, h1, h2⟩ := spanEnds_eq_iff.1 (Prod.mk.eta (p := spanEnds e₁ e₂ o)).symm
    obtain ⟨b', h3, h4⟩ := spanEnds_eq_iff.1 (ho.symm.trans (Prod.mk.eta (p := spanEnds e₁ e₂ o)).symm)
    obtain rfl := h _ _ b b' ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ ⟨_, h4⟩
    exact Subtype.ext (Prod.ext (h₁ (h1.trans h3.symm)) (h₂ (h2.trans h4.symm)))

theorem simple_with_unused_parallel : ∃ (e₁ : Fin 3 → Unit × Bool) (e₂ : Unit → Bool × Unit),
    ¬ Simple e₁ ∧ Simple (spanEnds e₁ e₂) ∧ img (spanEnds e₁ e₂) () () :=
  ⟨fun i => ((), decide (i = 0)), fun _ => (true, ()), by unfold Simple; decide, by
    rintro ⟨⟨i, _⟩, hi⟩ ⟨⟨j, _⟩, hj⟩ -
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : j = 0 := by simpa using hj
    rfl, ⟨⟨(0, ()), rfl⟩, rfl⟩⟩

end Cascade.Organization.Occurrence.SpanMultiplicity
