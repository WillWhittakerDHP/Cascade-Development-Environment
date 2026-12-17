import Research.B012.WitnessBound

open Choice.Beyond (KWitnessed)


/-!
# B013 — the impossibility / identity duality for a down-closed issue

Research Lean (not adopted), commission B013, participant formalizer-2, Cascade 1.0.1
(build 1.0.1+lean4.36.0). Built on B004 (`Research/B004/Progress.lean`,
`Research/B004/OverlapResolution.lean`) and B012 (`Research/B012/UpperBoundary.lean`,
`Research/B012/WitnessBound.lean`) as published at c233e11b, with four proof-term repairs in
`WitnessBound.lean` (no statement changed).

`obstruction_certificates` instantiates both certificates on one down-closed issue `I` over a
finite situation set:

* the obstructions of `I` are the minimal non-members of `I` (B012);
* **one verdict** (impossibility): a state fails to resolve iff it contains an obstruction, and
  when `I` is k-witnessed that obstruction can be taken with at most `k` elements;
* **whole family** (identity): a set `D` of labelled states singles `I` out among down-closed
  issues iff `D` contains every obstruction and every maximal resolving state (B012).

Everything here is a corollary of B004/B012 theorems; nothing is reproved.
-/

namespace B013.ObstructionDuality

open Inquiry.Resolution B004.Progress B004.OverlapResolution B012.UpperBoundary
  B012.WitnessBound

variable {W : Type}

/-- Over finite `W` every issue is `|W|`-witnessed. -/
theorem kWitnessed_natCard [Finite W] (I : Issue W) : KWitnessed (Nat.card W) I := by
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set W).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = Nat.card W := Set.ncard_univ W

/-- **Both certificates on one issue.** For a down-closed issue `I` over finitely many situations
that is `k`-witnessed:
1. the obstructions of `I` are exactly the minimal non-members of `I`;
2. (one verdict) a state `Γ` fails to resolve iff it contains an obstruction with at most `k`
   elements;
3. (whole family) a set `D` of states determines `I` among down-closed issues iff `D` contains
   every obstruction of `I` and every maximal resolving state of `I`. -/
theorem obstruction_certificates [Finite W] {I : Issue W} (hI : IsLowerSet (I : Set (Set W)))
    {k : ℕ} (hk : KWitnessed k I) :
    (∀ S, IsObstruction I S ↔ S ∈ minimals (I : Set (Set W))ᶜ) ∧
    (∀ Γ : Set W, Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S ∧ S.ncard ≤ k) ∧
    (∀ D : Set (Set W),
      (∀ J : Issue W, IsLowerSet (J : Set (Set W)) → J ∩ D = I ∩ D → J = I) ↔
        {S | IsObstruction I S} ∪ {S | Maximal (· ∈ I) S} ⊆ D) := by
  refine ⟨isObstruction_iff_mem_minimals_compl I, fun Γ => ⟨fun hΓ => ?_, ?_⟩,
    determines_lowerIssue_iff hI⟩
  · obtain ⟨S, hSΓ, hS⟩ := exists_obstruction_of_not_mem (Set.toFinite Γ) hΓ
    exact ⟨S, hSΓ, hS, (kWitnessed_iff k I).1 hk S hS⟩
  · rintro ⟨S, hSΓ, hS, -⟩ hΓ
    exact hS.1 (hI hSΓ hΓ)

/-- The same with no witness hypothesis: the size bound is then `|W|`. -/
theorem obstruction_certificates_natCard [Finite W] {I : Issue W}
    (hI : IsLowerSet (I : Set (Set W))) :
    (∀ S, IsObstruction I S ↔ S ∈ minimals (I : Set (Set W))ᶜ) ∧
    (∀ Γ : Set W, Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S ∧ S.ncard ≤ Nat.card W) ∧
    (∀ D : Set (Set W),
      (∀ J : Issue W, IsLowerSet (J : Set (Set W)) → J ∩ D = I ∩ D → J = I) ↔
        {S | IsObstruction I S} ∪ {S | Maximal (· ∈ I) S} ⊆ D) :=
  obstruction_certificates hI (kWitnessed_natCard I)

/-- Small example: the triangle `mentionSome Tri` on three situations is 3-witnessed; the whole
family does not resolve, so it contains an obstruction with at most 3 elements. -/
example : ∃ S ⊆ (Set.univ : Set (Fin 3)), IsObstruction (mentionSome Tri) S ∧ S.ncard ≤ 3 := by
  have hk : KWitnessed 3 (mentionSome Tri) := by
    have := kWitnessed_natCard (W := Fin 3) (mentionSome Tri)
    simpa using this
  exact ((obstruction_certificates (isLowerSet_mentionSome Tri) hk).2.1 Set.univ).1
    Tri_univ_not_mem

/-- Boundary case: finiteness is needed for the one-verdict certificate. The finite subsets of `ℕ`
form a down-closed issue at which `univ` fails, yet `univ` contains no obstruction (B004). -/
theorem one_verdict_needs_finite :
    IsLowerSet ({s : Set ℕ | s.Finite} : Set (Set ℕ)) ∧
      ¬ ∀ Γ : Set ℕ, Γ ∉ ({s : Set ℕ | s.Finite} : Issue ℕ) ↔
        ∃ S ⊆ Γ, IsObstruction ({s : Set ℕ | s.Finite} : Issue ℕ) S := by
  obtain ⟨hdown, huniv, hno⟩ := finiteSets_no_obstruction
  refine ⟨fun a b hba ha => hdown a b hba ha, fun h => ?_⟩
  obtain ⟨S, -, hS⟩ := (h Set.univ).1 huniv
  exact hno ⟨S, hS⟩

end B013.ObstructionDuality
