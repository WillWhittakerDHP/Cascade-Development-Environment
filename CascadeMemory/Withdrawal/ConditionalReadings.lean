import CascadeMemory.Withdrawal.Exclusion

/-!
# Withdrawal · what dry readings exclude, each responding only under conditions

A situation is an answer together with the conditions that hold.  The reading `i` is wet when it responds to the answer
and every condition in `needs i` holds, and dry otherwise.  The premises say that a reading is dry or that a condition
holds; answers and conditions vary independently, and which readings respond is a parameter.

* Suppose that the readings in `W` are observed wet and the conditions in `F` observed to fail, no condition in `F`
  being a premise or needed by a reading in `W`.  Then `S` excludes the answers `X` exactly when, for every answer in
  `X` to which all of `W` respond, some reading responds to it whose dryness is in `S` and whose conditions are each in
  `S` or needed by a reading in `W` (`observed_excludes_iff`).
* Observing only that conditions outside `S` fail changes nothing (`failed_excludes_iff`).
* With nothing observed, if every reading that responds to one answer in `X` responds to all of them, `S` excludes `X`
  exactly when it contains the dryness of one such reading and all the conditions it needs (`dry_excludes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal
open Cascade.Support

variable {I C A : Type} (needs : I → Set C) (responds : I → A → Prop)

/-- Premises about readings that may respond to an answer.  `inr c`: condition `c` holds.  `inl i`: reading
`i` is dry, where `i` is wet iff it responds to the answer and all the conditions it needs hold. -/
def dryPrem : I ⊕ C → A × (C → Prop) → Prop
  | .inl i, m => ¬ (responds i m.1 ∧ ∀ c ∈ needs i, m.2 c)
  | .inr c, m => m.2 c

/-- The situations in which every reading in `W` is wet and every condition in `F` fails. -/
def observed (W : Set I) (F : Set C) : Set (A × (C → Prop)) :=
  {m | (∀ i ∈ W, responds i m.1 ∧ ∀ c ∈ needs i, m.2 c) ∧ ∀ c ∈ F, ¬ m.2 c}

/-- The premises `S` exclude the answers `X`. -/
abbrev DryExcludes (X : Set A) (S : Set (I ⊕ C)) : Prop :=
  Excludes Set.univ (dryPrem needs responds) Prod.fst X S

/-- The dry reading `i` together with the conditions it needs. -/
def dryGround (i : I) : Set (I ⊕ C) := insert (.inl i) (.inr '' needs i)

variable {needs responds}

theorem observed_empty : observed needs responds ∅ ∅ = Set.univ := by simp [observed]

theorem observed_excludes_iff {W : Set I} {F : Set C} {S : Set (I ⊕ C)} (hS : ∀ c ∈ F, .inr c ∉ S)
    (hW : ∀ i ∈ W, Disjoint (needs i) F) (X : Set A) :
    Excludes (observed needs responds W F) (dryPrem needs responds) Prod.fst X S ↔
      ∀ a ∈ X, (∀ i ∈ W, responds i a) →
        ∃ i, responds i a ∧ dryGround needs i ⊆ S ∪ .inr '' ⋃ j ∈ W, needs j := by
  simp only [dryGround, Set.insert_subset_iff, Set.image_subset_iff]
  constructor
  · intro h a ha hWa
    by_contra hn
    refine h (a, fun c => .inr c ∈ S ∨ ∃ j ∈ W, c ∈ needs j)
      ⟨⟨fun i hi => ⟨hWa i hi, fun c hc => .inr ⟨i, hi, hc⟩⟩, ?_⟩, ?_⟩ ha
    · rintro c hc (h' | ⟨j, hj, h'⟩)
      exacts [hS c hc h', Set.disjoint_left.1 (hW j hj) h' hc]
    · rintro (i | c) hp
      · exact fun hi => hn ⟨i, hi.1, .inl hp, fun c hc => by simpa using hi.2 c hc⟩
      · exact .inl hp
  · intro h m hm hX
    obtain ⟨i, hi, hd, hc⟩ := h m.1 hX fun i hi => (hm.1.1 i hi).1
    refine hm.2 (.inl i) (by simpa using hd) ⟨hi, fun c h => ?_⟩
    rcases hc h with h' | h'
    · exact hm.2 _ h'
    · obtain ⟨j, hj, h'⟩ : ∃ j ∈ W, c ∈ needs j := by simpa using h'
      exact (hm.1.1 j hj).2 c h'

theorem dry_excludes_iff_forall (X : Set A) (S : Set (I ⊕ C)) :
    DryExcludes needs responds X S ↔ ∀ a ∈ X, ∃ i, responds i a ∧ dryGround needs i ⊆ S := by
  simpa [observed_empty] using
    observed_excludes_iff (needs := needs) (responds := responds) (W := ∅) (F := ∅) (S := S) (by simp) (by simp) X

theorem failed_excludes_iff {F : Set C} {S : Set (I ⊕ C)} (hS : ∀ c ∈ F, .inr c ∉ S) (X : Set A) :
    Excludes (observed needs responds ∅ F) (dryPrem needs responds) Prod.fst X S ↔
      DryExcludes needs responds X S := by
  rw [dry_excludes_iff_forall, observed_excludes_iff hS (by simp)]
  simp

theorem dry_excludes_iff {X : Set A} {a : A} (ha : a ∈ X)
    (hle : ∀ b ∈ X, ∀ i, responds i a → responds i b) (S : Set (I ⊕ C)) :
    DryExcludes needs responds X S ↔ ∃ i, responds i a ∧ dryGround needs i ⊆ S := by
  rw [dry_excludes_iff_forall]
  exact ⟨fun h => h a ha, fun ⟨i, hi, h⟩ b hb => ⟨i, hle b hb i hi, h⟩⟩

end Cascade.Withdrawal
