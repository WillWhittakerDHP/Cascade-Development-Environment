import CascadeMemory.Inquiry.Acceptance.Tests

/-!
# Revocation of a grant, and loss of the evidence for it

* Some pair disappears on revocation iff the pairs before are not included in those after
  (`disappears_iff_not_subset`).
* With a sufficient grant, revocation changes the pair set iff some open case is a breach
  (`revocation_changes_pairs_iff`), a weaker condition than "some reading establishes the breach", under which a pair
  disappears (`disappears_iff`).
* The reading in `disappears_iff` must be attained: if no case has a reading, every case with it is a breach, and yet no
  pair with it is there to disappear (`example_unreached_reading`).
* Add a grant coordinate (`Bool`, `true` = grant in force).  Losing the evidence of whether the grant is in force is
  the growth `J ×ˢ {true} ⊆ J ×ˢ univ` with duty fixed, and its pair set is `P1 ∪ P0` (`pairs_lost_grant_eq`).  It
  equals the after-revocation set `P0` iff no pair disappears on revocation (`revocation_as_growth_iff`).
* With two joints, one of them a breach, and one reading for both, revocation changes the pair set and yet no pair
  disappears (`example_revocation_visible_not_disappearing`).
* Authority conditioned on compliance, rather than on noncompliance, and evaluated throughout force has two consistent
  validity values when `¬ base` (`truth_teller`), where the condition of `exists_fixed_point_iff` has none.
* Authority conditioned on "correction owed", with the grant's own effect, is an instance of `comp` with `base := ¬ d`
  (`owed_conditioned_is_comp`).  So a grant that relieves the duty to correct defeats itself when its authority reads
  the duty it relieves (`relief_self_defeats`).
* With no correction of any reading, the limit grant `G2` covers the retained joint and the identifying grant `G1` does
  not (`identification_limit_separate_without_correction`).
-/

namespace Cascade.Inquiry.Acceptance.Revocation

open Acceptance
open Joint

section Pairs
variable {α ρ : Type*} (r : α → ρ) (J D K : Set α)

theorem disappears_iff_not_subset (A B : Set (ρ × Prop)) : Disappears A B ↔ ¬ A ⊆ B := by
  simp [Disappears, Set.subset_def]

theorem P0_eq_owed_empty : P0 r J D = pairs r J (owed D ∅) := by
  have : (fun c => c ∈ D) = owed D (∅ : Set α) := by
    funext c; simp [owed]
  simp only [P0, this]

theorem revocation_changes_pairs_iff (h : J ∩ D ⊆ K) :
    P1 r J D K ≠ P0 r J D ↔ (J ∩ D).Nonempty := by
  constructor
  · intro hne
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    apply hne
    have h0 : J ∩ D ⊆ (∅ : Set α) := hE.le
    rw [P1_eq r J D K h, P0_eq_owed_empty]
    have := P1_eq r J D ∅ h0
    simpa [P1] using this.symm
  · rintro ⟨c, hcJ, hcD⟩ heq
    have hmem : (r c, True) ∈ P0 r J D := ⟨c, hcJ, by simp [hcD]⟩
    rw [← heq, P1_eq r J D K h] at hmem
    have := hmem.2
    simp at this

/-- Grant coordinate: `g = true` means the grant `K` is in force. -/
def owedG (D K : Set α) (cg : α × Bool) : Prop := owed D (if cg.2 then K else ∅) cg.1

theorem pairs_in_force :
    pairs (fun cg : α × Bool => r cg.1) (J ×ˢ {true}) (owedG D K) = P1 r J D K := by
  ext p
  simp only [pairs, P1, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨c, g, ⟨hc, rfl⟩, he⟩
    exact ⟨c, hc, by simpa [owedG] using he⟩
  · rintro ⟨c, hc, he⟩
    exact ⟨c, true, ⟨hc, rfl⟩, by simpa [owedG] using he⟩

theorem pairs_lost_grant_eq :
    pairs (fun cg : α × Bool => r cg.1) (J ×ˢ Set.univ) (owedG D K)
      = P1 r J D K ∪ P0 r J D := by
  rw [P0_eq_owed_empty]
  ext p
  simp only [pairs, P1, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists,
    Set.mem_union]
  constructor
  · rintro ⟨c, g, hc, he⟩
    cases g
    · exact Or.inr ⟨c, hc, by simpa [owedG] using he⟩
    · exact Or.inl ⟨c, hc, by simpa [owedG] using he⟩
  · rintro (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
    · exact ⟨c, true, hc, by simpa [owedG] using he⟩
    · exact ⟨c, false, hc, by simpa [owedG] using he⟩

theorem revocation_as_growth_iff :
    pairs (fun cg : α × Bool => r cg.1) (J ×ˢ Set.univ) (owedG D K) = P0 r J D
      ↔ ¬ Disappears (P1 r J D K) (P0 r J D) := by
  rw [pairs_lost_grant_eq, disappears_iff_not_subset, not_not, Set.union_eq_right]

end Pairs

theorem example_revocation_visible_not_disappearing :
    P1 (fun _ : Joint => ()) Set.univ {new} Set.univ ≠ P0 (fun _ : Joint => ()) Set.univ {new} ∧
    ¬ Disappears (P1 (fun _ : Joint => ()) Set.univ {new} Set.univ)
        (P0 (fun _ : Joint => ()) Set.univ {new}) ∧
    pairs (fun _ : Joint × Bool => ()) (Set.univ ×ˢ Set.univ) (owedG {new} Set.univ)
      = P0 (fun _ : Joint => ()) Set.univ {new} := by
  have hK : (Set.univ : Set Joint) ∩ {new} ⊆ Set.univ := Set.subset_univ _
  have hND : ¬ Disappears (P1 (fun _ : Joint => ()) Set.univ {new} Set.univ)
      (P0 (fun _ : Joint => ()) Set.univ {new}) := by
    rw [disappears_const_iff (Set.univ : Set Joint) {new} Set.univ () ⟨new, trivial⟩ hK]
    intro h
    have := h (Set.mem_univ retained)
    simp at this
  refine ⟨?_, hND, ?_⟩
  · rw [revocation_changes_pairs_iff _ _ _ _ hK]
    exact ⟨new, trivial, rfl⟩
  · exact (revocation_as_growth_iff (fun _ : Joint => ()) Set.univ {new} Set.univ).mpr hND

theorem example_unreached_reading :
    (false, False) ∉ P1 (fun _ : Joint => true) Set.univ {new} Set.univ ∧
    (∀ c ∈ (Set.univ : Set Joint), (fun _ : Joint => true) c = false → c ∈ ({new} : Set Joint)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, he⟩
    simp at he
  · intro c _ h
    simp at h

/-! ## Authority that reads what the grant changes -/

theorem truth_teller (base : Prop) (hb : ¬ base) :
    (True ↔ comp base True) ∧ (False ↔ comp base False) := by
  simp [comp, hb]

theorem owed_conditioned_is_comp (d v : Prop) : (v ↔ (d ∧ ¬ v)) ↔ (v ↔ ¬ comp (¬ d) v) := by
  unfold comp
  by_cases hd : d <;> by_cases hv : v <;> simp [hd, hv]

theorem relief_self_defeats (d v : Prop) (hd : d) : ¬ (v ↔ (d ∧ ¬ v)) :=
  (validity_iff fun v => d ∧ ¬ v).2.1.2 (by simp [hd]) v

/-! ## Identification vs limit without correction -/

theorem identification_limit_separate_without_correction :
    ¬ G1 new retained ∧ G2 widthReported retained := by
  refine ⟨by simp [G1], by simp [G2, widthReported]⟩

end Cascade.Inquiry.Acceptance.Revocation
