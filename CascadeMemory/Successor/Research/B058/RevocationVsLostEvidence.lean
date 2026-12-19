import Research.B058.Acceptance

/-!
# B058 critic-1: revocation of relief versus loss of evidence of the grant

Checks on zpgt7b6f (B058.Acceptance at exp:7b9a469a).

* `disappears_iff_not_subset` : `Disappears P1 P0` is literally `¬ P1 ⊆ P0`, so `disappears_iff`
  characterises when the before- and after-pair sets are *not nested*.
* `revocation_changes_pairs_iff` : with a sufficient grant, revocation changes the pair set
  iff some open case is a possible breach (`(J ∩ D).Nonempty`), a weaker condition than
  "some reading establishes the breach".
* `pairs_lost_grant_eq` / `revocation_as_growth_iff` : add a grant coordinate (`Bool`, `true`
  = grant in force). Losing the evidence of whether the grant is in force is the growth
  `J ×ˢ {true} ⊆ J ×ˢ univ` with duty fixed, and its pair set is `P1 ∪ P0`. It equals the
  after-revocation set `P0` iff no pair disappears on revocation. So at the level of
  (reading, duty) pairs, revocation can be modelled as growth of evidence exactly when no
  reading establishes the breach.
* `example_revocation_visible_not_disappearing` : the two-joint case (`J = univ`,
  `D = {new}`, `K = univ`, constant reading): revocation changes the pair set but no pair
  disappears, and it coincides with lost evidence of the grant.
* `example_unreached_reading` : `false_not_mem_P0_iff` is vacuous at a reading outside `r '' J`.
* `truth_teller` : authority conditioned on *compliance* (rather than noncompliance), evaluated
  throughout force, has two consistent validity values when `¬ base`: underdetermination,
  the dual of `no_fixed_point`.
* `owed_conditioned_is_comp` : authority conditioned on "correction owed" with the grant's own
  effect is an instance of `comp` with `base := ¬ d`, so relief of remedy (case 1 of §6) is also
  self-defeating when authority reads the duty it relieves.
* `identification_limit_separate_without_correction` and
  `identification_limit_agree_downward` : G1 and G2 separate on the retained joint with no
  correction of any reading, and agree on the new joint under a downward correction.
-/

namespace B058.Acceptance.Critic1

open B058.Acceptance
open B058.Acceptance.Joint

section Pairs
variable {α ρ : Type*} (r : α → ρ) (J D K : Set α)

theorem disappears_iff_not_subset (A B : Set (ρ × Prop)) : Disappears A B ↔ ¬ A ⊆ B := by
  simp [Disappears, Set.subset_def]

theorem P0_eq_owed_empty : P0 r J D = pairs r J (owed D ∅) := by
  have : (fun c => c ∈ D) = owed D (∅ : Set α) := by
    funext c; simp [owed]
  simp only [P0, this]

/-- With a sufficient grant, revocation changes the pair set iff some open case is a breach. -/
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

/-- Losing the evidence of whether the grant is in force: pairs over `J ×ˢ univ`. -/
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

/-- The growth `J ×ˢ {true} ⊆ J ×ˢ univ` (evidence of the grant lost, duty fixed) yields
exactly the after-revocation pair set iff no pair disappears on revocation. -/
theorem revocation_as_growth_iff :
    pairs (fun cg : α × Bool => r cg.1) (J ×ˢ Set.univ) (owedG D K) = P0 r J D
      ↔ ¬ Disappears (P1 r J D K) (P0 r J D) := by
  rw [pairs_lost_grant_eq, disappears_iff_not_subset, not_not, Set.union_eq_right]

theorem growth_is_growth : J ×ˢ ({true} : Set Bool) ⊆ J ×ˢ Set.univ :=
  Set.prod_mono le_rfl (Set.subset_univ _)

end Pairs

/-- Two joints, coarse (constant) reading, sufficient grant univ, D = {new}. -/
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

/-- `false_not_mem_P0_iff` at a reading outside `r '' J`: the right side holds vacuously,
yet `(x, False)` was never in `P1`, so nothing is "removed" there. -/
theorem example_unreached_reading :
    (false, False) ∉ P1 (fun _ : Joint => true) Set.univ {new} Set.univ ∧
    (∀ c ∈ (Set.univ : Set Joint), (fun _ : Joint => true) c = false → c ∈ ({new} : Set Joint)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, he⟩
    simp at he
  · intro c _ h
    simp at h

/-! ## Self-reference: the dual (truth-teller) case -/

/-- Authority conditioned on compliance (`v ↔ comp base v`), evaluated throughout force:
when `¬ base`, both `True` and `False` are consistent validity values. -/
theorem truth_teller (base : Prop) (hb : ¬ base) :
    (True ↔ comp base True) ∧ (False ↔ comp base False) := by
  simp [comp, hb]

/-- Authority conditioned on "correction owed", with the grant's own effect
(`d ∧ ¬ v`), is `v ↔ ¬ comp (¬ d) v`: case 1 (relief of remedy) self-defeats when `d`. -/
theorem owed_conditioned_is_comp (d v : Prop) : (v ↔ (d ∧ ¬ v)) ↔ (v ↔ ¬ comp (¬ d) v) := by
  unfold comp
  by_cases hd : d <;> by_cases hv : v <;> simp [hd, hv]

theorem relief_self_defeats (d v : Prop) (hd : d) : ¬ (v ↔ (d ∧ ¬ v)) := by
  rw [owed_conditioned_is_comp]
  exact no_fixed_point (¬ d) v (fun h => h hd)

/-! ## Identification vs limit: separation without correction; agreement under a downward one -/

def widthDown : Joint → ℕ | retained => 3 | new => 2

theorem identification_limit_separate_without_correction :
    ¬ G1 new retained ∧ G2 widthReported retained := by
  refine ⟨by simp [G1], by simp [G2, widthReported]⟩

theorem identification_limit_agree_downward :
    G1 new new ∧ G2 widthReported new ∧ G2 widthDown new := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [G2, widthReported, widthDown]

end B058.Acceptance.Critic1
