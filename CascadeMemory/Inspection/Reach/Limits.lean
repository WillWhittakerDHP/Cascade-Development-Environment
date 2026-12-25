import CascadeMemory.Inspection.Reach.Basic

/-!
# Limits of the criteria for clear readings

About the statements of `Inspection/Reach/Basic.lean`:

* `loadSet_eq_of_excluded`: the load of any restriction that yields the exclusion is the same set, the compatible
  `Q`-patterns of `Adm₀`; it does not depend on the restriction.  The load of a restriction that does not yield it is
  a smaller set (`loadSet_eq_iff`).
* `threshold_zero_union_suffices`, `threshold_ge_two_union_fails`: union coverage suffices at `τ = 0`, where every watch
  detects everything, and fails for every `τ ≥ 2`.
* With one examined set `Cov`, every pattern admitted and the question "is something in `S` affected?", exclusion is
  `S ⊆ Cov` (`silence_settles_iff_dependent` with `warrant_univ_iff`, in `Inspection/Reach/DependentRegions.lean`).
* `symmetric_uncertainty_fails`: with the reference uncertain by one joist either way (placements shifted −1, 0, +1
  from `A`), the shared mark does not exclude a run of four: joists 23–26 avoid the −1 placement.
* `totals_change_without_cap`: when all patterns of 1..26 are admitted, the possible totals change (26 is possible
  before, not after); in `unchanged_marginals_and_totals` at most 20 are affected.
-/

namespace Cascade.Inspection.Reach.Limits

open Set Reach

variable {α : Type*}

theorem loadSet_eq_of_excluded {L Adm₀ Adm : Set (Set α)} {Q : Set α → Prop}
    (h : Excluded L Adm Q) :
    loadSet L Adm₀ Adm Q = {P | P ∈ clearCompat L Adm₀ ∧ Q P} := by
  ext P
  constructor
  · rintro ⟨⟨hP0, _⟩, S, hS, hd, hQ⟩
    exact ⟨⟨hP0, S, hS, hd⟩, hQ⟩
  · rintro ⟨⟨hP0, S, hS, hd⟩, hQ⟩
    refine ⟨⟨hP0, fun hP => h P ⟨hP, S, hS, hd⟩ hQ⟩, S, hS, hd, hQ⟩

theorem loadSet_eq_iff {L Adm₀ Adm : Set (Set α)} {Q : Set α → Prop} :
    loadSet L Adm₀ Adm Q = {P | P ∈ clearCompat L Adm₀ ∧ Q P} ↔ Excluded L (Adm₀ ∩ Adm) Q := by
  constructor
  · rintro h P ⟨⟨hP0, hP⟩, hS⟩ hQ
    exact (h.ge ⟨⟨hP0, hS⟩, hQ⟩).1.2 hP
  · refine fun h => Set.Subset.antisymm ?_ ?_
    · rintro P ⟨⟨hP0, _⟩, S, hS, hd, hQ⟩
      exact ⟨⟨hP0, S, hS, hd⟩, hQ⟩
    · rintro P ⟨⟨hP0, S, hS, hd⟩, hQ⟩
      exact ⟨⟨hP0, fun hP => h P ⟨⟨hP0, hP⟩, S, hS, hd⟩ hQ⟩, S, hS, hd, hQ⟩

section Threshold
variable {β : Type*} [DecidableEq β]

theorem threshold_zero_union_suffices (Ws : Finset (Finset β)) (Ev : Set (Finset β))
    (h : ∀ E ∈ Ev, (E ∩ Ws.biUnion id).Nonempty) : quietCompat 0 Ws Ev = ∅ := by
  rw [quiet_excludes_iff]
  intro E hE
  obtain ⟨x, hx⟩ := h E hE
  rw [Finset.mem_inter, Finset.mem_biUnion] at hx
  obtain ⟨-, W, hW, -⟩ := hx
  exact ⟨W, hW, Nat.zero_le _⟩

end Threshold

theorem threshold_ge_two_union_fails {τ : ℕ} (hτ : 2 ≤ τ) :
    (∀ E ∈ ({({0} : Finset ℕ)} : Set (Finset ℕ)),
        (E ∩ (({{0}} : Finset (Finset ℕ)).biUnion id)).Nonempty) ∧
      quietCompat τ ({{0}} : Finset (Finset ℕ)) {({0} : Finset ℕ)} ≠ ∅ := by
  refine ⟨?_, ?_⟩
  · intro E hE
    rw [Set.mem_singleton_iff] at hE
    subst hE
    decide
  · rw [Ne, quiet_excludes_iff]
    intro h
    obtain ⟨W, hW, hd⟩ := h {0} rfl
    rw [Finset.mem_singleton] at hW
    subst hW
    unfold Detects at hd
    have : (({0} : Finset ℕ) ∩ {0}).card = 1 := by decide
    omega

/-- The joists examined under a third placement, one joist before `A`. -/
def SCf : Finset ℕ := {2, 6, 10, 14, 18, 22}

/-- The three possible shared examined sets (placement −1, A, B). -/
def L3 : Set (Set ℕ) := {(SCf : Set ℕ), (SAf : Set ℕ), (SBf : Set ℕ)}

theorem symmetric_uncertainty_fails : ¬ Excluded L3 floorPatterns Q4 := by
  intro h
  refine h ({23, 24, 25, 26} : Set ℕ) ⟨?_, (SCf : Set ℕ), Or.inl rfl, ?_⟩
    ⟨23, by norm_num, le_rfl, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [floor, Set.mem_Icc]
    omega
  · rw [Set.disjoint_left]
    intro x hx hxC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [SCf, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hxC
    omega
  · intro x hx
    simp only [window, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    omega

theorem totals_change_without_cap :
    (∃ P ∈ floorPatterns, P.ncard = 26) ∧
      ¬ ∃ P ∈ clearCompat (sharedL F Reach.G) floorPatterns, P.ncard = 26 := by
  refine ⟨⟨floor, show floor ⊆ floor from fun _ h => h, ?_⟩, ?_⟩
  · exact card_floor
  · exact fun h => absurd (shared_totals.subset h) (by decide)

end Cascade.Inspection.Reach.Limits
