import Research.Inspection.Reach

/-!
# Critique of `Inspection.Reach` (B043, critic-1)

Probes of the statements in `Research/Inspection/Reach.lean`:

* `loadSet_eq_of_excluded`: the load of *any* restriction that yields the exclusion is the same
  set, the compatible `Q`-patterns of `Adm₀`; it does not depend on the restriction.
* `excluded_iff_load_empty_iff_direct`: so `excluded_iff_load_empty` is
  `Excluded L Adm₀ Q ↔ Excluded L Adm₀ Q` after rewriting.
* `threshold_zero_union_suffices`, `threshold_ge_two_union_fails`: union coverage suffices at
  `τ = 0` (degenerately) and fails for every `τ ≥ 2`, not only `τ = 2`.
* `silence_settles_iff_cover`: tw8k9sby (`S ⊆ Cov` under unrestricted events) is the instance
  `L = {Cov}`, `Adm = univ`, `Q = meets S` of `excluded_iff_hits`.
* `symmetric_uncertainty_fails`: with the reference uncertain by one joist *either way*
  (placements shifted −1, 0, +1 from `A`), the shared mark no longer excludes a run of four:
  joists 23–26 avoid the −1 placement.
* `totals_change_without_cap`: with prior "all patterns of 1..26", the possible totals do change
  (26 is possible before, not after): the unchanged-totals statement depends on the cap 20.
-/

namespace Inspection.ReachCritique

open Set Inspection.Reach

variable {α : Type*}

/-- Under any exclusion-yielding restriction the load is the set of compatible `Q`-patterns of
`Adm₀`: an invariant of `(L, Adm₀, Q)`, not of the restriction. -/
theorem loadSet_eq_of_excluded {L Adm₀ Adm : Set (Set α)} {Q : Set α → Prop}
    (h : Excluded L Adm Q) :
    loadSet L Adm₀ Adm Q = {P | P ∈ clearCompat L Adm₀ ∧ Q P} := by
  ext P
  constructor
  · rintro ⟨⟨hP0, _⟩, S, hS, hd, hQ⟩
    exact ⟨⟨hP0, S, hS, hd⟩, hQ⟩
  · rintro ⟨⟨hP0, S, hS, hd⟩, hQ⟩
    refine ⟨⟨hP0, fun hP => h P ⟨hP, S, hS, hd⟩ hQ⟩, S, hS, hd, hQ⟩

/-- Exclusion is, by definition, emptiness of the compatible `Q`-patterns. -/
theorem excluded_iff_compatQ_empty {L Adm₀ : Set (Set α)} {Q : Set α → Prop} :
    Excluded L Adm₀ Q ↔ {P | P ∈ clearCompat L Adm₀ ∧ Q P} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h P ⟨hP, hQ⟩ => h P hP hQ, fun h P hP hQ => h P ⟨hP, hQ⟩⟩

/-- Hence `excluded_iff_load_empty` is the definition of `Excluded` after
`loadSet_eq_of_excluded`. -/
theorem excluded_iff_load_empty_iff_direct {L Adm₀ Adm : Set (Set α)} {Q : Set α → Prop}
    (h : Excluded L Adm Q) :
    (Excluded L Adm₀ Q ↔ loadSet L Adm₀ Adm Q = ∅) ↔
      (Excluded L Adm₀ Q ↔ {P | P ∈ clearCompat L Adm₀ ∧ Q P} = ∅) := by
  rw [loadSet_eq_of_excluded h]

/-- tw8k9sby as an instance: one examined set `Cov`, every pattern admitted, `Q` = meets `S`. -/
theorem silence_settles_iff_cover (Cov S : Set α) :
    Excluded {Cov} Set.univ (fun P => (P ∩ S).Nonempty) ↔ S ⊆ Cov := by
  rw [excluded_iff_hits]
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyC⟩ := h Cov rfl {x} trivial ⟨x, rfl, hx⟩
    rw [Set.mem_singleton_iff] at hy
    exact hy ▸ hyC
  · rintro hSC T rfl P - ⟨x, hxP, hxS⟩
    exact ⟨x, hxP, hSC hxS⟩

section Threshold
variable {β : Type*} [DecidableEq β]

/-- At `τ = 0` union coverage also suffices (degenerate: every watch detects everything). -/
theorem threshold_zero_union_suffices (Ws : Finset (Finset β)) (Ev : Set (Finset β))
    (h : ∀ E ∈ Ev, (E ∩ Ws.biUnion id).Nonempty) : quietCompat 0 Ws Ev = ∅ := by
  rw [quiet_excludes_iff]
  intro E hE
  obtain ⟨x, hx⟩ := h E hE
  rw [Finset.mem_inter, Finset.mem_biUnion] at hx
  obtain ⟨-, W, hW, -⟩ := hx
  exact ⟨W, hW, Nat.zero_le _⟩

end Threshold

/-- For every `τ ≥ 2` union coverage fails to suffice: one watch `{0}`, one event `{0}`. -/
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

/-- Symmetric uncertainty: a third placement one joist before `A`. -/
def SCf : Finset ℕ := {2, 6, 10, 14, 18, 22}

/-- The three possible shared examined sets (placement −1, A, B). -/
def L3 : Set (Set ℕ) := {(SCf : Set ℕ), (SAf : Set ℕ), (SBf : Set ℕ)}

/-- With the reference uncertain by one joist either way, all-clear no longer excludes a run of
four: `{23,24,25,26}` is cleared by the −1 placement. -/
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

/-- Without the cap 20, possible totals do change: 26 is a possible total a priori, and no
compatible pattern has 26 joists. -/
theorem totals_change_without_cap :
    (∃ P ∈ floorPatterns, P.ncard = 26) ∧
      ¬ ∃ P ∈ clearCompat (sharedL F G) floorPatterns, P.ncard = 26 := by
  refine ⟨⟨floor, show floor ⊆ floor from fun _ h => h, ?_⟩, ?_⟩
  · rw [floor_eq, Set.ncard_coe_finset]; decide
  · rintro ⟨P, hP, hn⟩
    have := shared_total_le_twenty hP
    omega

end Inspection.ReachCritique
