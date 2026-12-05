import Cascade.Observation

/-!
# Gen9Coverage.ChangeDescent — a change descends to a record: no inhabitant needed

Recovered from the independent review of the Gen 9 Book I candidate (1March05 review): the equivalence
`commute_iff_determines` — a change `T` of situations descends to a map on record values iff the record
determines, on the family, the post-change record — was re-derived blind and then checked without the
`Nonempty` hypothesis Gen 9's frozen statement carried.  The first recovery reported the theorem as never
re-reviewed and restated it with the instance (`Gen9Recovery.FiniteSupport.change_descends_iff`, via
`Cascade.Observation.resolves_iff_factor`, which carries `[Nonempty A]`).

`resolves_iff_factor` needs an inhabitant in general (it must produce a value at record values the family never
shows).  When the question takes values in the record's own type — as "the record after the change" does — the
unseen record value itself serves, and no inhabitant is needed:

* `resolves_iff_factor_self` — for `q : M → O` and `obs : M → O`.
* `change_descends_iff` — the Gen 9 statement, instance-free.
* `descended_unique_on_image` — the descended map is unique exactly on the record values the family shows.
* `no_conflating_pair_iff` — the applicable test: no two situations of the family with equal records and
  different records after the change.
-/

namespace Gen9Coverage.ChangeDescent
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

/-- **A change descends to the record iff the record determines its own value after the change.** -/
theorem change_descends_iff {T : M → M} {obs : M → O} :
    (∃ g : O → O, ∀ m ∈ Γ, obs (T m) = g (obs m)) ↔ Resolves Γ obs (obs ∘ T) :=
  resolves_iff_factor_self.symm

theorem descended_unique_on_image {T : M → M} {obs : M → O} {g g' : O → O}
    (hg : ∀ m ∈ Γ, obs (T m) = g (obs m)) (hg' : ∀ m ∈ Γ, obs (T m) = g' (obs m)) :
    ∀ v ∈ obs '' Γ, g v = g' v := by
  rintro _ ⟨m, hm, rfl⟩
  rw [← hg m hm, ← hg' m hm]

theorem no_conflating_pair_iff {T : M → M} {obs : M → O} :
    Resolves Γ obs (obs ∘ T) ↔ ¬ ∃ m ∈ Γ, ∃ m' ∈ Γ, obs m = obs m' ∧ obs (T m) ≠ obs (T m') := by
  constructor
  · rintro h ⟨m, hm, m', hm', he, hne⟩
    exact hne (h m hm m' hm' he)
  · intro h m hm m' hm' he
    by_contra hne
    exact h ⟨m, hm, m', hm', he, hne⟩

end Gen9Coverage.ChangeDescent
