import Research.B012.WitnessBound

open B004.Progress (KWitnessed)


/-!
# B012 critic-1 — exact form of the access-relative witness bound; hypotheses of the
# minimal-obstruction bridge; what the blocker "duality" adds

Research Lean (not adopted), commission B012, participant critic-1, Cascade 1.0.1.

* `witness_bound_iff`: the conclusion of `exists_small_aObstruction` holds (for given `t`, `A`, `k`)
  **iff** `mentionSome R` is k-witnessed on A-inseparable states only. `KWitnessed k` is sufficient,
  not necessary: `witness_bound_without_kWitnessed` (AllBut on `Fin 3`, identity test accessible).
* `minimal_aObstruction_needs_response`: `minimal_aObstruction_iff` fails without `Nonempty Y`.
* `obstruction_not_certificate_under_access`: a minimal non-member of `mentionSome R` need not be an
  impossibility certificate once tests are accessible (AllBut on `Fin 3` is settleable in 1 reading).
* `blocker_minimals_eq`, `minimals_blocker_minimals`: over a finite carrier the transversals of
  `Min U` are the transversals of `U`, so the complements of `Max Uᶜ` are exactly the minimal
  transversals of the obstructions (the Edmonds–Fulkerson content). `blocker_minimals_infinite`:
  this fails over `ℕ` (`U` = infinite sets).
-/

namespace B012.AccessWitness

open Inquiry.Resolution A009.Settle B004.Progress B004.OverlapResolution B012.UpperBoundary
  B012.WitnessBound

variable {X Y ι O : Type}

/-- `I` is k-witnessed on the states satisfying `P`. -/
def KWitnessedOn (k : ℕ) (I : Set (Set X)) (P : Set X → Prop) : Prop :=
  ∀ Γ, P Γ → (∀ T ⊆ Γ, T.encard ≤ k → T ∈ I) → Γ ∈ I

/-- **Exact witness bound.** With a response, every A-obstruction contains a small one iff
`mentionSome R` is k-witnessed on A-inseparable states. -/
theorem witness_bound_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (k : ℕ) :
    (∀ Δ, IsAObstruction R t A Δ → ∃ T ⊆ Δ, IsAObstruction R t A T ∧ T.encard ≤ k) ↔
      KWitnessedOn k (mentionSome R : Set (Set X)) (Inseparable t A) := by
  constructor
  · intro h Γ hΓ hsmall
    by_contra hΓI
    have hne : Γ.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun e => hΓI (e ▸ empty_mem_mentionSome R)
    obtain ⟨T, hTΓ, hT, hTk⟩ := h Γ ⟨hne, hΓ, hΓI⟩
    exact hT.2.2 (hsmall T hTΓ hTk)
  · intro h Δ hΔ
    by_contra hcon
    apply hΔ.2.2
    apply h Δ hΔ.2.1
    intro T hT hTk
    by_contra hTI
    have hne : T.Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun e => hTI (e ▸ empty_mem_mentionSome R)
    exact hcon ⟨T, hT, ⟨hne, B012.WitnessBound.Inseparable.mono hΔ.2.1 hT, hTI⟩, hTk⟩

/-- `KWitnessed` implies the relative form. -/
theorem KWitnessed.on {k : ℕ} {I : Set (Set X)} (h : KWitnessed k I) (P : Set X → Prop) :
    KWitnessedOn k I P := fun Γ _ hs => h Γ hs

/-- **The hypothesis of C1 is not necessary.** AllBut on `Fin 3` with the identity test accessible:
the bound holds at `k = 1` (every A-obstruction is a singleton-bounded one; in fact there are none),
yet `mentionSome AllBut` is not 1-witnessed. -/
theorem witness_bound_without_kWitnessed :
    let t : Unit → Fin 3 → Fin 3 := fun _ x => x
    (∀ Δ, IsAObstruction (AllBut (W := Fin 3)) t Set.univ Δ →
        ∃ T ⊆ Δ, IsAObstruction (AllBut (W := Fin 3)) t Set.univ T ∧ T.encard ≤ 1) ∧
      ¬ KWitnessed 1 (mentionSome (AllBut (W := Fin 3))) := by
  intro t
  refine ⟨(witness_bound_iff _ t _ 1).2 ?_, fun h => ?_⟩
  · intro Γ hΓ _
    rw [mem_mentionSome_allBut_iff]
    intro hu
    have := hΓ () trivial 0 (hu ▸ Set.mem_univ _) 1 (hu ▸ Set.mem_univ _)
    exact absurd this (by decide)
  · have := (allBut_kWitnessed_iff 3 1).1 h
    omega

/-- **`minimal_aObstruction_iff` needs a response.** With `Y` empty, `{()}` is a minimal
A-obstruction but not an obstruction of `mentionSome R` (its proper subset `∅` does not resolve). -/
theorem minimal_aObstruction_needs_response :
    let R : Unit → Empty → Prop := fun _ _ => True
    let t : Empty → Unit → Unit := fun _ _ => ()
    Minimal (IsAObstruction R t Set.univ) ({()} : Set Unit) ∧
      ¬ IsObstruction (mentionSome R) ({()} : Set Unit) := by
  intro R t
  refine ⟨⟨⟨⟨(), rfl⟩, fun i => i.elim, fun ⟨b, _⟩ => b.elim⟩, fun T hT hTs => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hT.1
    intro u hu
    cases u; cases x; exact hx
  · have h2 := h.2 ∅ (Set.ssubset_iff_subset_ne.2 ⟨Set.empty_subset _, fun e =>
      (Set.singleton_ne_empty ()) e.symm⟩)
    obtain ⟨b, _⟩ := h2
    exact b.elim

/-- **Under access, a minimal non-member is not an impossibility certificate.** AllBut on `Fin 3`:
`univ` is the obstruction (minimal member of the complement), yet with the identity test
accessible one reading settles `univ`. -/
theorem obstruction_not_certificate_under_access :
    let t : Unit → Fin 3 → Fin 3 := fun _ x => x
    IsObstruction (mentionSome (AllBut (W := Fin 3))) Set.univ ∧
      Settleable (AllBut (W := Fin 3)) t Set.univ 1 Set.univ := by
  intro t
  refine ⟨(allBut_obstruction_iff _).2 rfl, ⟨.ask () (fun o => .stop (o + 1)),
    ⟨trivial, fun _ => trivial⟩, fun o x hx => ?_⟩⟩
  obtain ⟨-, hxo⟩ := hx
  simp only [t] at hxo
  subst hxo
  show x + 1 ≠ x
  revert x; decide

/-! ## The blocker: what is relabelling and what is duality -/

section Blocker

variable {β : Type}

/-- Transversals of `Min U` are transversals of `U` (finite carrier). -/
theorem blocker_minimals_eq [Finite β] {U : Set (Set β)} (hU : IsUpperSet U) :
    blocker (minimals U) = blocker U := by
  ext T
  constructor
  · intro hT S hS
    obtain ⟨m, hm, hmS⟩ := exists_minimal_le_of_mem hS
    obtain ⟨x, hxm, hxT⟩ := hT m hm
    exact ⟨x, hmS hxm, hxT⟩
  · intro hT S hS
    exact hT S hS.1

/-- **Edmonds–Fulkerson form** (finite carrier): the minimal transversals of the obstructions
`Min U` are exactly the complements of the maximal non-members `Max Uᶜ`. -/
theorem minimals_blocker_minimals [Finite β] {U : Set (Set β)} (hU : IsUpperSet U) :
    minimals (blocker (minimals U)) = compl '' maximalsCompl U := by
  rw [blocker_minimals_eq hU, compl_image_maximalsCompl_eq_minimals_blocker hU]

/-- The relabelling part needs nothing: `blocker U` is the complement-preimage of `Uᶜ`. -/
theorem blocker_eq_preimage {U : Set (Set β)} (hU : IsUpperSet U) :
    blocker U = compl ⁻¹' Uᶜ := by
  ext T; exact mem_blocker_iff hU T

/-- **Finiteness is needed** for the Edmonds–Fulkerson form: over `ℕ` with `U` the infinite sets,
`Min U = ∅`, so every set (`∅` included) is a transversal of `Min U`, but `∅` is not a transversal
of `U`. -/
theorem blocker_minimals_infinite :
    minimals {S : Set ℕ | S.Infinite} = ∅ ∧
      (∅ : Set ℕ) ∈ blocker (minimals {S : Set ℕ | S.Infinite}) ∧
      (∅ : Set ℕ) ∉ blocker {S : Set ℕ | S.Infinite} := by
  have h0 : minimals {S : Set ℕ | S.Infinite} = ∅ := by
    ext S
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hS, hmin⟩
    obtain ⟨x, hx⟩ := hS.nonempty
    have hS' : (S \ {x}).Infinite := hS.sdiff (Set.finite_singleton x)
    have := hmin hS' Set.sdiff_subset hx
    exact this.2 rfl
  refine ⟨h0, ?_, ?_⟩
  · rw [h0]; intro S hS; exact hS.elim
  · intro h
    obtain ⟨x, -, hx⟩ := h Set.univ Set.infinite_univ
    exact hx

end Blocker

end B012.AccessWitness
