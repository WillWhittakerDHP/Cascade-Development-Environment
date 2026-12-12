import Mathlib

/-!
# Answers that rest on an exclusion

Histories `Ω`, record `T : Ω → τ`, target `q : Ω → α`. An inquiry admits `H ⊆ G`.
`DeterminedAt F t`: all histories of `F` with record `t` agree on `q`.
-/

namespace B042.Exclusion

variable {Ω τ α : Type*} (T : Ω → τ) (q : Ω → α)

def DeterminedAt (F : Set Ω) (t : τ) : Prop :=
  ∀ ω ∈ F, ∀ ω' ∈ F, T ω = t → T ω' = t → q ω = q ω'

/-- If the admitted family and the wider one have the same records, no record refutes the exclusion:
every history of `G` shares its record with an admitted one. -/
theorem never_refuted {H G : Set Ω} (himg : T '' H = T '' G) (ω : Ω) (hω : ω ∈ G) :
    ∃ η ∈ H, T η = T ω := by
  have : T ω ∈ T '' H := himg ▸ ⟨ω, hω, rfl⟩
  obtain ⟨η, hη, e⟩ := this
  exact ⟨η, hη, e⟩

/-- Reopening: at an admitted record `t`, if `q` is determined on `H` but not on `G`, some excluded
history has record `t` and a value of `q` different from the admitted answer. -/
theorem reopening_overturns {H G : Set Ω} (t : τ) (ht : ∃ η ∈ H, T η = t)
    (hH : DeterminedAt T q H t) (hG : ¬ DeterminedAt T q G t) :
    ∃ η ∈ H, ∃ g ∈ G, g ∉ H ∧ T η = t ∧ T g = t ∧ q η ≠ q g := by
  classical
  obtain ⟨η, hη, eη⟩ := ht
  unfold DeterminedAt at hG
  push_neg at hG
  obtain ⟨ω, hω, ω', hω', e, e', hne⟩ := hG
  by_cases hq : q η = q ω
  · -- then `ω'` differs from `η`; it is excluded, else `H` would not determine `q`
    have hne' : q η ≠ q ω' := hq ▸ hne
    refine ⟨η, hη, ω', hω', fun h2 => hne' (hH η hη ω' h2 eη e'), eη, e', hne'⟩
  · exact ⟨η, hη, ω, hω, fun h1 => hq (hH η hη ω h1 eη e), eη, e, hq⟩

/-- A diagnosis that keeps only `H` and the record cannot tell whether the answer depends on the
exclusion: the same `H` and `t` sit inside a wider family where `q` stays determined (`G = H`) and,
whenever some unadmitted history `g` has record `t` and a different value, inside one where it does
not — with the same records in both. -/
theorem dependence_not_visible_from_H {H : Set Ω} (t : τ) (η g : Ω) (hη : η ∈ H) (eη : T η = t)
    (eg : T g = t) (hq : q η ≠ q g) :
    DeterminedAt T q H t → (T '' H = T '' (insert g H) ∧ ¬ DeterminedAt T q (insert g H) t) := by
  intro _
  refine ⟨?_, ?_⟩
  · ext s; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, Set.mem_insert_of_mem _ hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rcases hw with rfl | hw
      · exact ⟨η, hη, eη.trans eg.symm⟩
      · exact ⟨w, hw, rfl⟩
  · intro hD
    exact hq (hD η (Set.mem_insert_of_mem _ hη) g (Set.mem_insert _ _) eη eg)

/-- The answer survives the doubt exactly when `q` is determined at `t` on the wider family:
a check that needs `G`, not only `H`. -/
theorem survives_iff {H G : Set Ω} (hHG : H ⊆ G) (t : τ) (η : Ω) (hη : η ∈ H) (eη : T η = t) :
    DeterminedAt T q G t ↔ ∀ g ∈ G, T g = t → q g = q η := by
  constructor
  · intro hD g hg eg; exact hD g hg η (hHG hη) eg eη
  · intro h ω hω ω' hω' e e'; rw [h ω hω e, h ω' hω' e']

end B042.Exclusion
