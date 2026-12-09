import Research.B004.PartitionDecomposition

/-!
# B005 critic-1: probes on B004's PartitionDecomposition (partition decomposition, Gilmore)

Research Lean (not adopted), commission B005, participant critic-1.

* `partition_iff_pairwise_transitive_of_down_cover`: in the B004 decomposition, `IsIssue` can be
  weakened to downward closure + covering (`∅ ∈ I` follows from `PairwiseWitnessed`).
* `cover_needed`, `down_needed`: neither of those two can be dropped.
* `gilmore_needs_nonempty`: `Nonempty A` is needed in `pairwiseWitnessed_mentionSome_iff_gilmore`.
-/

namespace B005.CriticB004

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution B004.PartitionDecomposition

variable {W : Type}

/-- `∅ ∈ I` is implied by pairwise witnessing. -/
theorem empty_mem_of_pairwiseWitnessed {I : Issue W} (h : PairwiseWitnessed I) : (∅ : Set W) ∈ I :=
  h ∅ fun _ hx => hx.elim

/-- The B004 decomposition with `IsIssue` weakened to downward closure and covering. -/
theorem partition_iff_pairwise_transitive_of_down_cover (I : Issue W)
    (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (hcover : ∀ w, ({w} : Set W) ∈ I) :
    (∃ f : W → Set W, I = partIssue f) ↔ PairwiseWitnessed I ∧ PairTransitive I := by
  constructor
  · rintro ⟨f, rfl⟩
    exact pairwise_transitive_of_partIssue f
  · intro h
    exact (partition_iff_pairwise_transitive I ⟨empty_mem_of_pairwiseWitnessed h.1, hdown, hcover⟩).2 h

/-- Covering is needed: `{∅}` on `Unit` is downward closed, pairwise witnessed, with transitive pair
relation, but is no partition issue. -/
theorem cover_needed :
    let I : Issue Unit := {s | s = ∅}
    (∀ s t, t ⊆ s → s ∈ I → t ∈ I) ∧ PairwiseWitnessed I ∧ PairTransitive I ∧
      ¬ ∃ f : Unit → Set Unit, I = partIssue f := by
  intro I
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hts hs
    show t = ∅
    have : s = ∅ := hs
    subst this
    exact Set.subset_empty_iff.1 hts
  · intro Γ hΓ
    show Γ = ∅
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h : ({x, x} : Set Unit) = ∅ := hΓ x hx x hx
    have : x ∈ ({x, x} : Set Unit) := by simp
    rw [h] at this
    exact this
  · intro x y z hxy _
    have h : ({x, y} : Set Unit) = ∅ := hxy
    have : x ∈ ({x, y} : Set Unit) := by simp
    rw [h] at this
    exact this.elim
  · rintro ⟨f, hf⟩
    have h1 : ({()} : Set Unit) ∈ partIssue f := ⟨f (), fun w _ => rfl⟩
    rw [← hf] at h1
    have h2 : ({()} : Set Unit) = ∅ := h1
    have : () ∈ ({()} : Set Unit) := rfl
    rw [h2] at this
    exact this

/-- The non-downward-closed issue on `Fin 3`: subsingletons, and the whole set. -/
def SubPlusUniv : Issue (Fin 3) := {s | s.Subsingleton ∨ s = Set.univ}

/-- Downward closure is needed: `SubPlusUniv` contains `∅` and all singletons, is pairwise witnessed
with transitive pair relation, but is not downward closed and no partition issue. -/
theorem down_needed :
    (∅ : Set (Fin 3)) ∈ SubPlusUniv ∧ (∀ w, ({w} : Set (Fin 3)) ∈ SubPlusUniv) ∧
      PairwiseWitnessed SubPlusUniv ∧ PairTransitive SubPlusUniv ∧
      ¬ (∀ s t, t ⊆ s → s ∈ SubPlusUniv → t ∈ SubPlusUniv) ∧
      ¬ ∃ f : Fin 3 → Set (Fin 3), SubPlusUniv = partIssue f := by
  -- a pair of distinct points is neither a subsingleton nor everything
  have pair_not : ∀ x y : Fin 3, x ≠ y → ({x, y} : Set (Fin 3)) ∉ SubPlusUniv := by
    intro x y hxy h
    rcases h with h | h
    · exact hxy (h (by simp) (by simp))
    · have key : ∀ x y : Fin 3, ∃ z, z ≠ x ∧ z ≠ y := by decide
      obtain ⟨z, hzx, hzy⟩ := key x y
      have hz : z ∈ ({x, y} : Set (Fin 3)) := h ▸ Set.mem_univ z
      rcases hz with rfl | rfl
      · exact hzx rfl
      · exact hzy rfl
  have pairRel_iff : ∀ x y : Fin 3, PairRel SubPlusUniv x y ↔ x = y := by
    intro x y
    constructor
    · intro h
      by_contra hxy
      exact pair_not x y hxy h
    · rintro rfl
      show ({x, x} : Set (Fin 3)) ∈ SubPlusUniv
      exact Or.inl (by simp)
  refine ⟨Or.inl Set.subsingleton_empty, fun w => Or.inl Set.subsingleton_singleton, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    refine Or.inl fun x hx y hy => ?_
    exact (pairRel_iff x y).1 (hΓ x hx y hy)
  · intro x y z hxy hyz
    rw [pairRel_iff] at *
    exact hxy.trans hyz
  · intro h
    exact pair_not 0 1 (by decide) (h Set.univ {0, 1} (Set.subset_univ _) (Or.inr rfl))
  · rintro ⟨f, hf⟩
    have hu : (Set.univ : Set (Fin 3)) ∈ partIssue f := by rw [← hf]; exact Or.inr rfl
    obtain ⟨a, ha⟩ := hu
    have h01 : ({0, 1} : Set (Fin 3)) ∈ partIssue f := ⟨a, fun w _ => ha w (Set.mem_univ w)⟩
    rw [← hf] at h01
    exact pair_not 0 1 (by decide) h01

/-- `Nonempty A` is needed in `pairwiseWitnessed_mentionSome_iff_gilmore`: with no responses the
Gilmore condition is vacuous while `∅` does not resolve. -/
theorem gilmore_needs_nonempty :
    Gilmore (fun (_ : Unit) (_ : Empty) => True) ∧
      ¬ PairwiseWitnessed (mentionSome (fun (_ : Unit) (_ : Empty) => True)) := by
  refine ⟨fun a => a.elim, fun h => ?_⟩
  obtain ⟨b, -⟩ := empty_mem_of_pairwiseWitnessed h
  exact b.elim

end B005.CriticB004
