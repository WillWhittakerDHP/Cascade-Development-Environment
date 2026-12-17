import Research.B022.Wholes
import Research.B003.Refinement

/-!
# What an identification must leave behind so that it can be corrected

An identification replaces a state `σ` by `ι σ` (for example: merged records, a shared handle).
Later, a correction or withdrawal asks for answers `L σ` that depend on the original state.
An account that keeps `ι σ` together with a retained description `r σ` supports the correction
exactly when `(ι, r)` resolves `L` (the release's `Cascade.Observation.Resolves`).

* Without an identification (`ι` constant) the later-answer profile `L` itself is the coarsest
  supporting description.
* With an identification, `r` need only separate `L`-classes *inside* the fibres of `ι`; then there
  may be **no coarsest** supporting description: two incomparable supporting descriptions whose
  common coarsening fails.  So "what must be retained" is not a single canonical datum.

Also: under the pair law, adjoining a whole with contents `S` breaks the pair law exactly when some
old whole contains two distinct members of `S` (weaker than the existence of a retraction).
-/

namespace CascadeResearch.Wholes

open Cascade.Observation (Resolves)
open B003.Refinement (resolves_pair_iff_kernel)

section Correction

variable {S T D Y : Type}

/-! Keeping the identified state `ι` and a retained description `r` supports the corrected answers
`L` when `(ι, r)` resolves `L`: `Resolves Γ (fun σ => (ι σ, r σ)) L`, written out by
`B003.Refinement.resolves_pair_iff_kernel` as
`∀ σ ∈ Γ, ∀ σ' ∈ Γ, ι σ = ι σ' → r σ = r σ' → L σ = L σ'`. -/

/-- The later-answer profile always suffices. -/
theorem profile_completes (Γ : Set S) (ι : S → T) (L : S → Y) :
    Resolves Γ (fun σ => (ι σ, L σ)) L :=
  resolves_pair_iff_kernel.2 fun _ _ _ _ _ hr => hr

/-- With no identification to lean on (`ι` constant), a supporting description must refine the
profile: the profile is the coarsest. -/
theorem refines_profile_of_const (Γ : Set S) (t : T) (r : S → D) (L : S → Y)
    (h : Resolves Γ (fun σ => (t, r σ)) L) :
    ∀ σ ∈ Γ, ∀ σ' ∈ Γ, r σ = r σ' → L σ = L σ' :=
  fun σ hσ σ' hσ' hr => resolves_pair_iff_kernel.1 h σ hσ σ' hσ' rfl hr

/-- **No coarsest retained description.** Four states; the identification merges `{0,1}` and
`{2,3}`; the corrected answer separates `0` from `1` and `2` from `3`.  Two retained descriptions,
with classes `{0,2},{1,3}` and `{0,3},{1,2}`, each support the correction, but no description
coarser than both does. -/
theorem no_coarsest_retained :
    let ι : Fin 4 → ℕ := fun i => i.val / 2
    let L : Fin 4 → ℕ := fun i => i.val % 2
    let r₁ : Fin 4 → ℕ := fun i => i.val % 2
    let r₂ : Fin 4 → ℕ := fun i => (i.val / 2 + i.val % 2) % 2
    Resolves Set.univ (fun i => (ι i, r₁ i)) L ∧ Resolves Set.univ (fun i => (ι i, r₂ i)) L ∧
      ∀ (D : Type) (r : Fin 4 → D), (∀ i j, r₁ i = r₁ j → r i = r j) →
        (∀ i j, r₂ i = r₂ j → r i = r j) → ¬ Resolves Set.univ (fun i => (ι i, r i)) L := by
  intro ι L r₁ r₂
  refine ⟨?_, ?_, fun D r h₁ h₂ hs => ?_⟩
  · exact resolves_pair_iff_kernel.2 fun _ _ _ _ _ hr => hr
  · refine resolves_pair_iff_kernel.2 fun i _ j _ hι hr => ?_
    revert hι hr; revert i j; decide
  · have e31 : r 3 = r 1 := h₁ 3 1 (by decide)
    have e01 : r 0 = r 1 := (h₂ 0 3 (by decide)).trans e31
    have := resolves_pair_iff_kernel.1 hs 0 trivial 1 trivial (by decide) e01
    exact absurd this (by decide)

end Correction

section PairLawAdjoin

variable {M W : Type}

/-- **Exact criterion.** If the old incidence satisfies the pair law, the adjoined structure does
iff no old whole contains two distinct members of the new contents. -/
theorem adjoin_pairLaw_iff (I : M → W → Prop) (S : Set M) (hI : PairLaw I) :
    PairLaw (adjoin I S) ↔ ∀ a b w, a ≠ b → a ∈ S → b ∈ S → I a w → I b w → False := by
  constructor
  · intro h a b w hab ha hb hawI hbwI
    exact absurd (h a b none (some w) hab ha hb hawI hbwI) (by simp)
  · intro h a b u v hab hau hbu hav hbv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some w => exact (h a b w hab hau hbu hav hbv).elim
    | some u =>
      cases v with
      | none => exact (h a b u hab hav hbv hau hbu).elim
      | some v => exact congrArg some (hI a b u v hab hau hbu hav hbv)

end PairLawAdjoin

end CascadeResearch.Wholes
