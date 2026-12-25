import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# Bisimulations between two systems

A bisimulation between two transition systems with the same labels is a bisimulation of their disjoint sum
(`isBisimBetween_iff`).  So a state of one and a state of the other are related by a bisimulation between the systems
iff they are bisimilar in the sum (`exists_isBisimBetween_iff`), and results on one system apply to two.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation

variable {S S' L : Type*} {T : LTS S L} {T' : LTS S' L}

/-- The disjoint sum: each state steps as in its own system. -/
def LTS.sum (T : LTS S L) (T' : LTS S' L) : LTS (S ⊕ S') L where
  step a := Sum.LiftRel (T.step a) (T'.step a)

/-- Every step from one of two related states is matched by a step with the same label from the other, into related
states. -/
def IsBisimBetween (T : LTS S L) (T' : LTS S' L) (Z : S → S' → Prop) : Prop :=
  ∀ s s', Z s s' → ∀ a,
    (∀ t, T.step a s t → ∃ t', T'.step a s' t' ∧ Z t t') ∧ ∀ t', T'.step a s' t' → ∃ t, T.step a s t ∧ Z t t'

theorem IsBisim.between {R : S ⊕ S' → S ⊕ S' → Prop} (h : IsBisim (T.sum T') R) :
    IsBisimBetween T T' fun s s' => R (.inl s) (.inr s') := by
  refine fun s s' hs a => ⟨fun t ht => ?_, fun t' ht' => ?_⟩
  · obtain ⟨_, ⟨⟩ | ⟨ht'⟩, hr⟩ := (h _ _ hs a).1 _ (.inl ht)
    exact ⟨_, ht', hr⟩
  · obtain ⟨_, ⟨ht⟩ | ⟨⟩, hr⟩ := (h _ _ hs a).2 _ (.inr ht')
    exact ⟨_, ht, hr⟩

theorem isBisimBetween_iff {Z : S → S' → Prop} :
    IsBisimBetween T T' Z ↔ IsBisim (T.sum T') (Relation.Map Z Sum.inl Sum.inr) := by
  constructor
  · rintro h _ _ ⟨s, s', hs, rfl, rfl⟩ a
    refine ⟨?_, ?_⟩
    · rintro _ (⟨ht⟩ | _)
      obtain ⟨t', ht', hz⟩ := (h s s' hs a).1 _ ht
      exact ⟨_, .inr ht', _, _, hz, rfl, rfl⟩
    · rintro _ (_ | ⟨ht'⟩)
      obtain ⟨t, ht, hz⟩ := (h s s' hs a).2 _ ht'
      exact ⟨_, .inl ht, _, _, hz, rfl, rfl⟩
  · intro h
    have := h.between
    simpa [Relation.Map] using this

theorem exists_isBisimBetween_iff {s : S} {s' : S'} :
    (∃ Z, IsBisimBetween T T' Z ∧ Z s s') ↔ Bisimilar (T.sum T') ⊤ (.inl s) (.inr s') :=
  ⟨fun ⟨_, h, hs⟩ => ⟨_, ⟨isBisimBetween_iff.1 h, fun _ _ _ => trivial⟩, _, _, hs, rfl, rfl⟩,
    fun ⟨_, h, hs⟩ => ⟨_, h.1.between, hs⟩⟩

end Cascade.Dynamics.Bisimulation
