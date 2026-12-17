import Research.B023.MiddlePassage

/-!
# B023 critic-1: the through-passage fact is an iterated release composition

Research Lean, commission B023 (critic-1). Not part of any release.

* `through_iff_ex_compVia_compVia`: `Through R P S X Y Z` is the release's
  `Ex (compVia R (compVia P S Y) Y) X Z` (passage, then departure, composed through `Y` twice).
* `through_iff_of_release`: B1 (`through_iff`) derived from the release theorem
  `Organization.Lift.ex_compVia_iff` applied with right relation `compVia P S Y`.
* `member_of_state`: state-respecting composition always implies member-level composition of the
  shadows through the projected middle whole (so the StateExample shows strictness of a genuine
  implication).
-/

namespace Research.B023.Critic

open Organization.Lift Organization.Incidence Research.B023.Passage

variable {A M C St : Type}

theorem through_iff_ex_compVia_compVia (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ Ex (compVia R (compVia P S Y) Y) X Z := by
  constructor
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩
    exact ⟨x, hx, z, hz, y, hy, hr, y', hy', hp, hs⟩
  · rintro ⟨x, hx, z, hz, y, hy, hr, y', hy', hp, hs⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩

theorem through_iff_of_release (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ MeetsRect P (Arr R X Y) (Dep S Y Z) := by
  rw [through_iff_ex_compVia_compVia, ex_compVia_iff]
  constructor
  · rintro ⟨y, ⟨⟨x, hx, hr⟩, hy⟩, z, hz, y', hy', hp, hs⟩
    exact ⟨y, ⟨hy, x, hx, hr⟩, y', ⟨hy', z, hz, hs⟩, hp⟩
  · rintro ⟨y, ⟨hy, x, hx, hr⟩, y', ⟨hy', z, hz, hs⟩, hp⟩
    exact ⟨y, ⟨⟨x, hx, hr⟩, hy⟩, z, hz, y', hy', hp, hs⟩

theorem member_of_state (R : A → M × St → Prop) (P : M → M → Prop) (K : St → St → Prop)
    (S : M × St → C → Prop) (X : Set A) (Y : Set (M × St)) (Z : Set C) :
    Through R (prodRel P K) S X Y Z →
      Through (memberL R) P (memberR S) X (Prod.fst '' Y) Z := by
  rintro ⟨x, hx, ⟨y, s⟩, hy, ⟨y', s'⟩, hy', z, hz, hr, ⟨hp, -⟩, hs⟩
  exact ⟨x, hx, y, ⟨_, hy, rfl⟩, y', ⟨_, hy', rfl⟩, z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩

end Research.B023.Critic
