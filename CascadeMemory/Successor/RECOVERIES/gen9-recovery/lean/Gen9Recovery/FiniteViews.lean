import Cascade.Agreement
import Cascade.Family

/-!
# Gen9Recovery.FiniteViews — rejoining views: what the finite views of a family determine

Recovered lead (Gen 9 `FUTURE_PLANNING.md` §2, "Rejoining views"; inherited from the Gen 8 plan): *full pair
projections need not justify a full joint tuple.  The parity triple excludes `(0,0,1)` despite its pairwise
coverage; for arbitrary families, the eventually-false-sequence example exposes the role of closedness.*

Version N has the two-coordinate separation (`Cascade.Agreement.Separating.marginals_not_joint`,
`Cascade.Family.pair_field_strict`) and a pairwise-not-joint countermodel in the organization of possibilities.
This module states the general operator behind them and the infinite case N does not treat.

For a family `Γ` of situations `ι → α` and a class `𝒮` of index sets ("the views one may consult"), a situation
is **realized on `𝒮`** when each of its views in `𝒮` is the view of some member of the family.

* `rejoin` — the situations realized on `𝒮`; `subset_rejoin`, `rejoin_mono`, `rejoin_idem`: a closure operator.
  `Γ` is recovered from its `𝒮`-views iff `rejoin 𝒮 Γ = Γ`.
* `rejoin_anti` — consulting more views recovers more.
* `rejoin_eq_of_mem_univ` — if the whole index set may be consulted, every family is recovered.
* `Parity.pairs_full_not_joint` — the parity triple: every view on two coordinates is realized, the family
  excludes `(0,0,1)`.
* `EventuallyFalse.finite_views_not_joint` — over `ℕ`, the all-true sequence has every *finite* view realized
  in the family of eventually-false sequences, and is not a member: finite views recover exactly the
  families closed under this operator, and not every family is.
* `rejoin_field_superset`, `EventuallyFalse.field_changes` — answering from the rejoined family is an outer
  bound (`Cascade.Answer.Field.mono`), and it can add an answer.
-/

namespace Gen9Recovery.FiniteViews
open Cascade.Answer

section General
variable {ι α : Type}

/-- `t` has its view on `S` realized in `Γ`. -/
def RealizedOn (Γ : Set (ι → α)) (S : Set ι) (t : ι → α) : Prop := ∃ s ∈ Γ, ∀ i ∈ S, s i = t i

/-- The situations all of whose views in `𝒮` are realized in `Γ`. -/
def rejoin (𝒮 : Set (Set ι)) (Γ : Set (ι → α)) : Set (ι → α) := {t | ∀ S ∈ 𝒮, RealizedOn Γ S t}

theorem subset_rejoin (𝒮 : Set (Set ι)) (Γ : Set (ι → α)) : Γ ⊆ rejoin 𝒮 Γ :=
  fun t ht _ _ => ⟨t, ht, fun _ _ => rfl⟩

theorem rejoin_mono (𝒮 : Set (Set ι)) {Γ Γ' : Set (ι → α)} (h : Γ ⊆ Γ') : rejoin 𝒮 Γ ⊆ rejoin 𝒮 Γ' :=
  fun _ ht S hS => let ⟨s, hs, he⟩ := ht S hS; ⟨s, h hs, he⟩

theorem rejoin_idem (𝒮 : Set (Set ι)) (Γ : Set (ι → α)) : rejoin 𝒮 (rejoin 𝒮 Γ) = rejoin 𝒮 Γ := by
  refine Set.Subset.antisymm (fun t ht S hS => ?_) (subset_rejoin 𝒮 _)
  obtain ⟨s, hs, he⟩ := ht S hS
  obtain ⟨r, hr, he'⟩ := hs S hS
  exact ⟨r, hr, fun i hi => (he' i hi).trans (he i hi)⟩

/-- Consulting more views recovers more. -/
theorem rejoin_anti {𝒮 𝒯 : Set (Set ι)} (h : 𝒮 ⊆ 𝒯) (Γ : Set (ι → α)) : rejoin 𝒯 Γ ⊆ rejoin 𝒮 Γ :=
  fun _ ht S hS => ht S (h hS)

/-- A view realized on a larger index set is realized on a smaller one. -/
theorem RealizedOn.mono {Γ : Set (ι → α)} {S T : Set ι} {t : ι → α} (hST : S ⊆ T) (h : RealizedOn Γ T t) :
    RealizedOn Γ S t := let ⟨s, hs, he⟩ := h; ⟨s, hs, fun i hi => he i (hST hi)⟩

/-- If the whole index set may be consulted, every family is recovered. -/
theorem rejoin_eq_of_mem_univ {𝒮 : Set (Set ι)} (h : Set.univ ∈ 𝒮) (Γ : Set (ι → α)) : rejoin 𝒮 Γ = Γ := by
  refine Set.Subset.antisymm (fun t ht => ?_) (subset_rejoin 𝒮 Γ)
  obtain ⟨s, hs, he⟩ := ht _ h
  have : s = t := funext fun i => he i trivial
  exact this ▸ hs

/-- Answering from the rejoined family is an outer bound on the field. -/
theorem rejoin_field_superset {A : Type} (𝒮 : Set (Set ι)) (Γ : Set (ι → α)) (q : (ι → α) → A) :
    Field Γ q ⊆ Field (rejoin 𝒮 Γ) q := Field.mono (subset_rejoin 𝒮 Γ) q

/-- A question that reads only the coordinates of one consulted view has the same field over the rejoined
family: rejoining is exact for the questions the views can answer. -/
theorem rejoin_field_eq_of_reads {A : Type} {𝒮 : Set (Set ι)} {S : Set ι} (hS : S ∈ 𝒮) (Γ : Set (ι → α))
    {q : (ι → α) → A} (hq : ∀ s t : ι → α, (∀ i ∈ S, s i = t i) → q s = q t) :
    Field (rejoin 𝒮 Γ) q = Field Γ q := by
  refine Set.Subset.antisymm ?_ (rejoin_field_superset 𝒮 Γ q)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, he⟩ := ht S hS
  exact ⟨s, hs, hq s t he⟩

end General

/-! ## The parity triple -/

namespace Parity

/-- Triples of bits with an even number of `true`. -/
def Γ : Set (Fin 3 → Bool) := {x | (x 0 ^^ x 1 ^^ x 2) = false}

/-- The index sets with at most two coordinates: all views that leave one coordinate out. -/
def pairs : Set (Set (Fin 3)) := {S | ∃ k : Fin 3, S = {i | i ≠ k}}

/-- `(0, 0, 1)`. -/
def t : Fin 3 → Bool := fun i => i == 2

theorem t_not_mem : t ∉ Γ := by
  show ¬ ((t 0 ^^ t 1 ^^ t 2) = false)
  decide

/-- **Every pair view of `(0,0,1)` is realized in the parity family, and `(0,0,1)` is excluded.** -/
theorem pairs_full_not_joint : t ∈ rejoin pairs Γ ∧ t ∉ Γ := by
  refine ⟨?_, t_not_mem⟩
  rintro S ⟨k, rfl⟩
  -- flip the coordinate left out
  refine ⟨fun i => if i = k then !(t i) else t i, ?_, fun i hi => by simp [show i ≠ k from hi]⟩
  show ((if (0 : Fin 3) = k then !(t 0) else t 0) ^^ (if (1 : Fin 3) = k then !(t 1) else t 1) ^^
        (if (2 : Fin 3) = k then !(t 2) else t 2)) = false
  revert k; decide

/-- Indeed every triple has all its pair views realized: the pair views carry no information here. -/
theorem rejoin_pairs_univ : rejoin pairs Γ = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rintro S ⟨k, rfl⟩
  by_cases hx : x ∈ Γ
  · exact ⟨x, hx, fun _ _ => rfl⟩
  · refine ⟨fun i => if i = k then !(x i) else x i, ?_, fun i hi => by simp [show i ≠ k from hi]⟩
    have hx' : (x 0 ^^ x 1 ^^ x 2) = true := by
      have : ¬ (x 0 ^^ x 1 ^^ x 2) = false := hx
      simpa using this
    show ((if (0 : Fin 3) = k then !(x 0) else x 0) ^^ (if (1 : Fin 3) = k then !(x 1) else x 1) ^^
          (if (2 : Fin 3) = k then !(x 2) else x 2)) = false
    revert hx'
    generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
    revert a b c k; decide

end Parity

/-! ## Eventually-false sequences: the role of closedness -/

namespace EventuallyFalse

/-- Sequences of bits that are false from some point on. -/
def Γ : Set (ℕ → Bool) := {s | ∃ N, ∀ n, N ≤ n → s n = false}

/-- The finite index sets — over `ℕ`, the bounded ones. -/
def fin : Set (Set ℕ) := {S | ∃ N, ∀ i ∈ S, i ≤ N}

/-- The all-true sequence. -/
def top : ℕ → Bool := fun _ => true

theorem top_not_mem : top ∉ Γ := by
  rintro ⟨N, h⟩
  exact Bool.noConfusion (h N le_rfl)

/-- Every sequence has all its finite views realized among the eventually-false ones. -/
theorem rejoin_fin_univ : rejoin fin Γ = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  rintro S ⟨N, hN⟩
  refine ⟨fun n => if n ≤ N then t n else false, ⟨N + 1, fun n hn => ?_⟩, fun i hi => ?_⟩
  · have : ¬ n ≤ N := by omega
    simp [this]
  · simp [hN i hi]

/-- **Finite views do not recover the family**: the all-true sequence has every finite view realized and is
not a member.  A family is recovered from its finite views exactly when it is a fixed point of `rejoin fin`
(closed, in the topology of pointwise convergence); this one is not. -/
theorem finite_views_not_joint : top ∈ rejoin fin Γ ∧ top ∉ Γ :=
  ⟨by rw [rejoin_fin_univ]; trivial, top_not_mem⟩

/-- "Is the sequence true everywhere?" -/
noncomputable def allTrue : (ℕ → Bool) → Prop := fun s => ∀ n, s n = true

/-- **The outer bound adds an answer**: over the family the question "true everywhere?" is determined (no),
and over the family rejoined from its finite views it is not. -/
theorem field_changes :
    Field.Determined Γ allTrue False ∧ Field.Underdetermined (rejoin fin Γ) allTrue := by
  constructor
  · refine ⟨⟨fun _ => false, 0, fun _ _ => rfl⟩, fun s hs => ?_⟩
    obtain ⟨N, hN⟩ := hs
    exact eq_false fun h => Bool.noConfusion ((h N).symm.trans (hN N le_rfl))
  · rw [rejoin_fin_univ]
    refine ⟨top, trivial, fun _ => false, trivial, ?_⟩
    have h1 : allTrue top = True := eq_true fun _ => rfl
    have h2 : allTrue (fun _ => false) = False := eq_false fun h => Bool.noConfusion (h 0)
    rw [h1, h2]
    exact fun h => h ▸ trivial

end EventuallyFalse

end Gen9Recovery.FiniteViews
