import Cascade.Family
import Cascade.Observation

/-!
# Gen9Recovery.Discrimination — a record stated through an observation that does not vary keeps all or none

Recovered lead (Gen 9 common research queue item 28(b), from 2March01; coverage rows B1-R24 / X-02): *"In Book I
`Records`: a qualification that factors through an observation constant on the family keeps all of it or
none (half already present as `Records.qualify_of_not_discriminates`).  No Book II step waits; 2March01 proves
the membership instance (`membership_record_all_or_none`) directly."*  The general rule was never placed.

Over Version N's `Cascade.Family.restrict` it is an equivalence:

* `constant_iff_all_or_none`, forward — if the observation takes one value on the family, every record stated
  through it keeps the whole family or empties it ("all or none").
* `constant_iff_all_or_none`, backward — conversely, if every record stated through the observation is
  all-or-none on the family, the observation is constant on it.  So "the observation discriminates within the family" is
  exactly "some record stated through it removes some situations and keeps others" (`discriminates_iff`).
* `resolves_of_constant_iff` — a constant observation resolves a question iff the question is already
  constant on the family (it restates nothing): the link to `Cascade.Observation.Resolves`.

"The observation is constant on the family" is written with the adopted predicate, as
`Resolves Γ (fun _ => ()) obs`: the observation that sees nothing already resolves it.

The Gen 9 instance: with membership fixed across the family, a membership-only record removes all accounts or
none (2March01).
-/

namespace Gen9Recovery.Discrimination
open Cascade.Family Cascade.Observation

variable {M O A : Type} {Γ : Set M} {obs : M → O}


/-- **All or none**, and **the converse**: an observation constant on the family makes every record stated
through it keep the whole family or empty it, and all-or-none for every record through the observation
forces it to be constant. -/
theorem constant_iff_all_or_none :
    Resolves Γ (fun _ => ()) obs ↔ ∀ p : O → Prop, restrict Γ (p ∘ obs) = Γ ∨ restrict Γ (p ∘ obs) = ∅ := by
  refine ⟨fun hc p => ?_, fun h m hm m' hm' _ => ?_⟩
  · by_cases h : ∃ m ∈ Γ, p (obs m)
    · obtain ⟨m₀, hm₀, hp⟩ := h
      left
      ext m
      exact ⟨fun hm => hm.1, fun hm => ⟨hm, by show p (obs m); rw [hc m hm m₀ hm₀ rfl]; exact hp⟩⟩
    · right
      ext m
      simp only [restrict, Set.mem_ofPred_eq, Function.comp, Set.mem_empty_iff_false, iff_false]
      exact fun hm => h ⟨m, hm.1, hm.2⟩
  rcases h (fun o => o = obs m) with hall | hnone
  · have : m' ∈ restrict Γ ((fun o => o = obs m) ∘ obs) := by rw [hall]; exact hm'
    exact this.2.symm
  · have : m ∈ restrict Γ ((fun o => o = obs m) ∘ obs) := ⟨hm, rfl⟩
    rw [hnone] at this
    exact absurd this (Set.notMem_empty m)

/-- An observation discriminates within the family exactly when some record stated through it removes some
situations and keeps others. -/
theorem discriminates_iff :
    ¬ Resolves Γ (fun _ => ()) obs ↔ ∃ p : O → Prop, restrict Γ (p ∘ obs) ≠ Γ ∧ restrict Γ (p ∘ obs) ≠ ∅ := by
  rw [constant_iff_all_or_none]
  constructor
  · intro h
    by_contra hne
    exact h fun p => by
      by_contra hp
      exact hne ⟨p, fun h1 => hp (Or.inl h1), fun h2 => hp (Or.inr h2)⟩
  · rintro ⟨p, h1, h2⟩ h
    rcases h p with h' | h'
    · exact h1 h'
    · exact h2 h'

/-- A constant observation resolves exactly the questions that are already constant on the family. -/
theorem resolves_of_constant_iff (hc : Resolves Γ (fun _ => ()) obs) (q : M → A) :
    Resolves Γ obs q ↔ Resolves Γ (fun _ => ()) q :=
  ⟨fun h m hm m' hm' _ => h m hm m' hm' (hc m hm m' hm' rfl), fun h m hm m' hm' _ => h m hm m' hm' rfl⟩

end Gen9Recovery.Discrimination
