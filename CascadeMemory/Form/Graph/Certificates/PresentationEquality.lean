import CascadeMemory.Form.Graph.Certificates.CutsAndBundles

/-!
# When withdrawal separates two presentations

Two presentations by forbidden bundles have the same installations under every set of available sources inside `A`
exactly when, for each source of `A`, every bundle of one in the pool that the source supports contains a bundle of
the other that it supports (`models_eq_of_subset_iff`).  So presentations that agree at `A` are separated by some
withdrawal exactly when this fails at a source of `A`, and then keeping that source alone separates them
(`models_singleton_eq_iff`).  This compares installations, not their profiles, which
are not compared source by source (`Examples.SourcewiseProfiles`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

universe u v
variable {V : Type u} {Src : Type v} {U : Set (V × V)} {P P' : Set (Set (V × V) × Set Src)}

/-- Every bundle of `P` in the pool `U` that `s` supports contains a bundle of `P'` that `s` supports. -/
def Covered (U : Set (V × V)) (P P' : Set (Set (V × V) × Set Src)) (s : Src) : Prop :=
  ∀ B S, (B, S) ∈ P → B ⊆ U → s ∈ S → ∃ B' S', (B', S') ∈ P' ∧ s ∈ S' ∧ B' ⊆ B

theorem mem_models_iff {A : Set Src} {F : Set (V × V)} :
    F ∈ Models U P A ↔ F ⊆ U ∧ ∀ s ∈ A, ∀ B S, (B, S) ∈ P → s ∈ S → ¬ B ⊆ F :=
  and_congr_right fun _ => ⟨fun h s hs B S hP hS => h B ⟨S, hP, s, hS, hs⟩,
    fun h B ⟨S, hP, s, hS, hs⟩ => h s hs B S hP hS⟩

theorem models_singleton_subset_iff {s : Src} : Models U P' {s} ⊆ Models U P {s} ↔ Covered U P P' s := by
  have key {Q : Set (Set (V × V) × Set Src)} {F : Set (V × V)} :
      F ∈ Models U Q {s} ↔ F ⊆ U ∧ ∀ B S, (B, S) ∈ Q → s ∈ S → ¬ B ⊆ F := by simp [mem_models_iff]
  constructor
  · intro h B S hP hB hS
    by_contra! hc
    exact (key.1 (h (key.2 ⟨hB, hc⟩))).2 B S hP hS subset_rfl
  · intro h F hF
    obtain ⟨hF, hF'⟩ := key.1 hF
    refine key.2 ⟨hF, fun B S hP hS hB => ?_⟩
    obtain ⟨B', S', hP', hS', hB'⟩ := h B S hP (hB.trans hF) hS
    exact hF' B' S' hP' hS' (hB'.trans hB)

theorem models_singleton_eq_iff {s : Src} :
    Models U P {s} = Models U P' {s} ↔ Covered U P P' s ∧ Covered U P' P s := by
  rw [Set.Subset.antisymm_iff, models_singleton_subset_iff, models_singleton_subset_iff, and_comm]

theorem models_eq_of_subset_iff {A : Set Src} :
    (∀ A₀ ⊆ A, Models U P A₀ = Models U P' A₀) ↔ ∀ s ∈ A, Covered U P P' s ∧ Covered U P' P s := by
  simp only [← models_singleton_eq_iff]
  refine ⟨fun h s hs => h _ (Set.singleton_subset_iff.2 hs), fun h A₀ hA => Set.ext fun F => ?_⟩
  have key (Q : Set (Set (V × V) × Set Src)) : F ∈ Models U Q A₀ ↔ F ⊆ U ∧ ∀ s ∈ A₀, F ∈ Models U Q {s} := by
    simp only [mem_models_iff, Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h => ⟨h.1, fun s hs => ⟨h.1, h.2 s hs⟩⟩, fun h => ⟨h.1, fun s hs => (h.2 s hs).2⟩⟩
  rw [key, key]
  exact and_congr_right fun _ => forall₂_congr fun s hs => by rw [h s (hA hs)]

end Cascade.Form.Graph.Certificates.CutsAndBundles
