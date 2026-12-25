import CascadeMemory.Organization.Correspondence.Readability

/-!
# Source readings on every subfamily

A target record has a commuting source reading on every subfamily of a domain exactly when it is constant on the
partners of each source in the domain (`forall_subfamily_reading_iff`).  If only some subfamilies are admitted, readings
on all of them force that constancy, for every relation and record, exactly when every singleton of the domain is
admitted (`constancy_forced_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Readability

variable {A : Type} {D : A → Prop}

theorem constant_of_singleton_reading {B : Type} {R : A → B → Prop} {q' : B → Prop} {a : A}
    (h : ∃ q, orderA R (· = a) q = orderB R (· = a) q') {t t' : B} (ht : R a t) (ht' : R a t') (hq : q' t) :
    q' t' := by
  obtain ⟨_, -, rfl, h'⟩ := (exists_source_reading_iff R (· = a) q').1 h t ⟨a, ht, rfl⟩ hq
  exact h' t' ht'

theorem forall_subfamily_reading_iff {B : Type} (R : A → B → Prop) (q' : B → Prop) :
    (∀ F ≤ D, ∃ q, orderA R F q = orderB R F q') ↔
      ∀ a, D a → ∀ t t', R a t → R a t' → (q' t ↔ q' t') := by
  constructor
  · intro h a ha t t' ht ht'
    have h := h (· = a) (by rintro _ rfl; exact ha)
    exact ⟨constant_of_singleton_reading h ht ht', constant_of_singleton_reading h ht' ht⟩
  · intro h F hF
    refine (exists_source_reading_iff R F q').2 ?_
    rintro b ⟨a, hb, ha⟩ hq
    exact ⟨a, hb, ha, fun t ht => (h a (hF a ha) b t hb ht).1 hq⟩

theorem constancy_forced_iff {K : Set (A → Prop)} :
    (∀ (B : Type) (R : A → B → Prop) (q' : B → Prop), (∀ F ∈ K, ∃ q, orderA R F q = orderB R F q') →
      ∀ a, D a → ∀ t t', R a t → R a t' → (q' t ↔ q' t')) ↔ ∀ a, D a → (· = a) ∈ K := by
  constructor
  · intro h a ha
    by_contra hn
    refine Bool.false_ne_true ((h Bool (fun s b => s = a ∨ b = true) (· = true) (fun F hF => ?_) a ha
      false true (.inl rfl) (.inl rfl)).2 rfl)
    refine (exists_source_reading_iff _ F _).2 ?_
    rintro _ ⟨s, -, hs⟩ rfl
    obtain ⟨s', hs', hne⟩ : ∃ s', F s' ∧ s' ≠ a := by
      by_contra hall
      push Not at hall
      refine hn ((funext fun s' => propext ⟨?_, hall s'⟩ : (· = a) = F) ▸ hF)
      rintro rfl; exact hall s hs ▸ hs
    exact ⟨s', .inr rfl, hs', fun b hb => hb.resolve_left hne⟩
  · intro h B R q' hr a ha t t' ht ht'
    have h := hr _ (h a ha)
    exact ⟨constant_of_singleton_reading h ht ht', constant_of_singleton_reading h ht' ht⟩

end Cascade.Organization.Correspondence.Readability
