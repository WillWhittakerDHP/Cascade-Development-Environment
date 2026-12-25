import Cascade.Observation

/-!
# When a change descends to a record

A change `T` of situations descends to a map on record values iff the record determines, on the family, the record
after the change (`change_descends_iff`).

* `resolves_iff_factor_self`: a question with values in the record's own type factors through the record iff the record
  resolves it.  Unlike `resolves_iff_factor` it needs no inhabited answer type.
* `descended_unique_on_image`: two descended maps agree on the record values the family shows.
-/

namespace Cascade.Sufficiency.Descent
open Cascade.Observation

variable {M O : Type} {Γ : Set M}

theorem resolves_iff_factor_self {obs q : M → O} :
    Resolves Γ obs q ↔ ∃ g : O → O, ∀ m ∈ Γ, q m = g (obs m) := by
  classical
  constructor
  · intro h
    refine ⟨fun v => if hv : ∃ t, t ∈ Γ ∧ obs t = v then q hv.choose else v, fun m hm => ?_⟩
    have hv : ∃ t, t ∈ Γ ∧ obs t = obs m := ⟨m, hm, rfl⟩
    simp only [hv, dite_true]
    exact h m hm _ hv.choose_spec.1 hv.choose_spec.2.symm
  · rintro ⟨g, hg⟩ m hm m' hm' he
    rw [hg m hm, hg m' hm', he]

theorem change_descends_iff {T : M → M} {obs : M → O} :
    (∃ g : O → O, ∀ m ∈ Γ, obs (T m) = g (obs m)) ↔ Resolves Γ obs (obs ∘ T) :=
  resolves_iff_factor_self.symm

theorem descended_unique_on_image {T : M → M} {obs : M → O} {g g' : O → O}
    (hg : ∀ m ∈ Γ, obs (T m) = g (obs m)) (hg' : ∀ m ∈ Γ, obs (T m) = g' (obs m)) :
    ∀ v ∈ obs '' Γ, g v = g' v := by
  rintro _ ⟨m, hm, rfl⟩
  rw [← hg m hm, ← hg' m hm]

end Cascade.Sufficiency.Descent
