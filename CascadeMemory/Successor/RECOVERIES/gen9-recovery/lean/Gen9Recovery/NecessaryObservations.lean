import Cascade.Observation
import Cascade.Agreement

/-!
# Gen9Recovery.NecessaryObservations — which observations a question needs

Recovered lead (Gen 9 `FUTURE_PLANNING.md` §2, "Necessary observations"; inherited from the Gen 8 plan):
*separating witnesses for each retained key, and the difference between inclusion-minimal and
minimum-cardinality observation sets; the readings `000`, `110`, `101` with answers `0, 1, 1` expose that
difference.*

Stated over Version N's own notions.  A set `S` of observation indices **resolves** `q` on a family `Γ` when
the joint outcome of the observations in `S` resolves `q` in the sense of `Cascade.Observation.Resolves`.

* `resolvesBy_iff` — the pointwise form.
* `ResolvesBy.mono` — more observations still resolve.
* `not_resolvesBy_diff_iff` — an observation of `S` **cannot be dropped** exactly when a *separating
  witness* exists: two members of the family that agree on every other observation of `S` and answer
  differently.
* `irredundant_iff_minimal` — "no single observation can be dropped" is "no proper subset resolves".
* `witness_differs` — in a resolving set, the two members of a separating witness for `i` differ at `i`.
* `Readings.minimal_not_minimum` — the recorded example: `{1, 2}` is irredundant, `{0}` resolves alone;
  an inclusion-minimal resolving set need not have minimum cardinality.

Nothing here says which observation is worth making: cost and availability are supply
(`Cascade.Observation`, closing remark).
-/

namespace Gen9Recovery.NecessaryObservations
open Cascade.Observation

section General
variable {M ι α A : Type} {Γ : Set M} {obs : ι → M → α} {S T : Set ι} {q : M → A}

/-- The joint outcome of the observations in `S`. -/
def viewOn (obs : ι → M → α) (S : Set ι) (m : M) : S → α := fun i => obs i.1 m

/-- The observations in `S` together resolve `q` on `Γ`. -/
def ResolvesBy (Γ : Set M) (obs : ι → M → α) (S : Set ι) (q : M → A) : Prop :=
  Resolves Γ (viewOn obs S) q

theorem resolvesBy_iff :
    ResolvesBy Γ obs S q ↔ ∀ m ∈ Γ, ∀ m' ∈ Γ, (∀ i ∈ S, obs i m = obs i m') → q m = q m' := by
  unfold ResolvesBy Resolves viewOn
  constructor
  · intro h m hm m' hm' he
    exact h m hm m' hm' (funext fun i => he i.1 i.2)
  · intro h m hm m' hm' he
    exact h m hm m' hm' (fun i hi => congrFun he ⟨i, hi⟩)

/-- More observations still resolve. -/
theorem ResolvesBy.mono (hST : S ⊆ T) (h : ResolvesBy Γ obs S q) : ResolvesBy Γ obs T q := by
  rw [resolvesBy_iff] at h ⊢
  exact fun m hm m' hm' he => h m hm m' hm' (fun i hi => he i (hST hi))

/-- The whole language resolves `q` iff `q` is constant on agreement classes within the family. -/
theorem resolvesBy_univ_iff :
    ResolvesBy Γ obs Set.univ q ↔ ∀ m ∈ Γ, ∀ m' ∈ Γ, Cascade.Agreement.Agree obs m m' → q m = q m' := by
  rw [resolvesBy_iff]
  exact ⟨fun h m hm m' hm' ha => h m hm m' hm' (fun i _ => ha i),
         fun h m hm m' hm' he => h m hm m' hm' (fun i => he i trivial)⟩

/-- A **separating witness** for observation `i` within `S`: two members of the family that agree on every
other observation of `S` and answer differently. -/
def SeparatedAt (Γ : Set M) (obs : ι → M → α) (S : Set ι) (q : M → A) (i : ι) : Prop :=
  ∃ m ∈ Γ, ∃ m' ∈ Γ, (∀ j ∈ S, j ≠ i → obs j m = obs j m') ∧ q m ≠ q m'

/-- **An observation cannot be dropped exactly when it has a separating witness.** -/
theorem not_resolvesBy_diff_iff {i : ι} :
    ¬ ResolvesBy Γ obs (S \ {i}) q ↔ SeparatedAt Γ obs S q i := by
  rw [resolvesBy_iff]
  constructor
  · intro h
    by_contra hs
    apply h
    intro m hm m' hm' he
    by_contra hq
    exact hs ⟨m, hm, m', hm', fun j hj hji => he j ⟨hj, hji⟩, hq⟩
  · rintro ⟨m, hm, m', hm', he, hq⟩ h
    exact hq (h m hm m' hm' (fun j hj => he j hj.1 hj.2))

/-- `S` resolves `q` and no single observation of `S` can be dropped. -/
def Irredundant (Γ : Set M) (obs : ι → M → α) (S : Set ι) (q : M → A) : Prop :=
  ResolvesBy Γ obs S q ∧ ∀ i ∈ S, ¬ ResolvesBy Γ obs (S \ {i}) q

/-- **Irredundancy is a separating witness for each retained observation.** -/
theorem irredundant_iff_witnesses :
    Irredundant Γ obs S q ↔ ResolvesBy Γ obs S q ∧ ∀ i ∈ S, SeparatedAt Γ obs S q i := by
  unfold Irredundant
  exact and_congr_right fun _ => forall₂_congr fun i _ => not_resolvesBy_diff_iff

/-- **Irredundant is inclusion-minimal**: no proper subset resolves.  (Monotonicity makes single deletions
enough.) -/
theorem irredundant_iff_minimal :
    Irredundant Γ obs S q ↔ ResolvesBy Γ obs S q ∧ ∀ T ⊆ S, ResolvesBy Γ obs T q → T = S := by
  constructor
  · rintro ⟨hS, hirr⟩
    refine ⟨hS, fun T hT hres => Set.Subset.antisymm hT fun i hi => ?_⟩
    by_contra hiT
    exact hirr i hi (hres.mono fun j hj => ⟨hT hj, fun hji => hiT (hji ▸ hj)⟩)
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun i hi hres => ?_⟩
    have hEq := hmin (S \ {i}) Set.sdiff_subset hres
    have hi' : i ∈ S \ {i} := by rw [hEq]; exact hi
    exact hi'.2 rfl

/-- In a resolving set, the two members of a separating witness for `i` differ at `i`: the observation is
what tells them apart. -/
theorem witness_differs {i : ι} (hS : ResolvesBy Γ obs S q) {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ)
    (he : ∀ j ∈ S, j ≠ i → obs j m = obs j m') (hq : q m ≠ q m') : obs i m ≠ obs i m' := by
  intro hi
  apply hq
  rw [resolvesBy_iff] at hS
  refine hS m hm m' hm' fun j hj => ?_
  by_cases hji : j = i
  · exact hji ▸ hi
  · exact he j hj hji

end General

/-! ## The recorded example: readings `000`, `110`, `101` with answers `0, 1, 1` -/

namespace Readings

/-- Three recorded situations, each read by three observations: `000`, `110`, `101`. -/
def robs : Fin 3 → Fin 3 → Bool := fun i m =>
  match m, i with
  | 0, _ => false
  | 1, 0 => true | 1, 1 => true | 1, 2 => false
  | 2, 0 => true | 2, 1 => false | 2, 2 => true

/-- The answers `0, 1, 1`. -/
def rq : Fin 3 → Bool := fun m => m != 0

theorem first_resolves : ResolvesBy Set.univ robs {0} rq := by
  rw [resolvesBy_iff]
  intro m _ m' _ h
  have h0 := h 0 rfl
  revert h0; revert m m'; decide

theorem last_two_resolve : ResolvesBy Set.univ robs {1, 2} rq := by
  rw [resolvesBy_iff]
  intro m _ m' _ h
  have h1 := h 1 (Or.inl rfl)
  have h2 := h 2 (Or.inr rfl)
  revert h1 h2; revert m m'; decide

theorem last_two_irredundant : Irredundant Set.univ robs {1, 2} rq := by
  rw [irredundant_iff_witnesses]
  refine ⟨last_two_resolve, ?_⟩
  rintro i (rfl | rfl)
  · -- dropping observation 1: `000` and `110` agree on observation 2 and answer differently
    exact ⟨0, trivial, 1, trivial, by
      rintro j (rfl | rfl) hj
      · exact absurd rfl hj
      · rfl, by decide⟩
  · -- dropping observation 2: `000` and `101` agree on observation 1 and answer differently
    exact ⟨0, trivial, 2, trivial, by
      rintro j (rfl | rfl) hj
      · rfl
      · exact absurd rfl hj, by decide⟩

/-- **An inclusion-minimal resolving set need not be a smallest one**: `{1, 2}` is irredundant, and `{0}`
resolves the same question alone. -/
theorem minimal_not_minimum :
    Irredundant Set.univ robs {1, 2} rq ∧ ResolvesBy Set.univ robs {0} rq ∧
      ¬ ({1, 2} : Set (Fin 3)) ⊆ {0} ∧ ¬ ({0} : Set (Fin 3)) ⊆ {1, 2} := by
  refine ⟨last_two_irredundant, first_resolves, fun h => ?_, fun h => ?_⟩
  · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h (Or.inl rfl)
    exact absurd this (by decide)
  · have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h rfl
    rcases this with h | h <;> exact absurd h (by decide)

end Readings

end Gen9Recovery.NecessaryObservations
