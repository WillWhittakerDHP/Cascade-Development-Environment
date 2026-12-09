import Research.B006.ObstructionCatalogue

/-!
# B007 critic-1: per-presentation exactness of the hitting form fails

Research Lean, not adopted. Build 1.0.1+lean4.36.0.

`B006.Critic.obsComplete_of_forall_iff` shows `ObsComplete` is necessary for the hitting form of
mention-some resolution to hold for *every* (one-premise) presentation. For a *fixed* presentation
it is not necessary: `fixed_presentation_iff_not_complete` gives a base that is not
obstruction-complete, with a fixed one-premise presentation, on which "Γ_S resolves ↔ S hits every
obstruction" holds for every `S`. So "exactly when the base is obstruction-complete" is correct only
read uniformly in the premise presentation.
-/

namespace B007.ObstrReview

open Inquiry.Resolution Cascade.Support B004.OverlapResolution B005.RestrictionFutures

/-- `none` accepts nothing; `some n` accepts the upper bounds of `n`. -/
def Ro : Option ℕ → ℕ → Prop
  | none, _ => False
  | some n, k => n ≤ k

/-- One premise, true everywhere. -/
def premT : Unit → Option ℕ → Prop := fun _ _ => True

theorem none_obstruction : IsObstruction (mentionSome Ro) {none} := by
  refine ⟨fun ⟨a, ha⟩ => ha none rfl, fun T hT => ?_⟩
  have hTe : T = ∅ := by
    ext m
    refine ⟨fun hm => ?_, fun h => h.elim⟩
    have hmn : m = none := hT.subset hm
    subst hmn
    exact (Set.ssubset_iff_subset_ne.1 hT).2
      (Set.Subset.antisymm hT.subset (Set.singleton_subset_iff.2 hm))
  subst hTe
  exact ⟨0, fun _ h => h.elim⟩

theorem some_range_not_complete : ¬ ObsComplete (mentionSome Ro) Set.univ := by
  intro hc
  have hT : {m : Option ℕ | m ≠ none} ∉ mentionSome Ro := by
    rintro ⟨a, ha⟩
    have := ha (some (a + 1)) (by simp)
    simp [Ro] at this
  obtain ⟨O, hOT, hO⟩ := hc _ (Set.subset_univ _) hT
  rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact hO.1 ⟨0, fun _ h => h.elim⟩
  · obtain ⟨b, hb⟩ := hO.2 _ (Set.sdiff_singleton_ssubset.2 hx)
    obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 (hOT hx)
    apply hO.1
    refine ⟨max b n, fun m hm => ?_⟩
    by_cases hmx : m = some n
    · subst hmx; exact le_max_right _ _
    · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 (hOT hm)
      exact (show k ≤ b from hb (some k) ⟨hm, hmx⟩).trans (le_max_left _ _)

/-- **Per-presentation exactness fails.** For the fixed presentation `premT`, the hitting form holds
for every `S`, yet `univ` is not obstruction-complete. -/
theorem fixed_presentation_iff_not_complete :
    (∀ S : Set Unit, fam Set.univ premT S ∈ mentionSome Ro ↔
        ∀ O, O ⊆ Set.univ → IsObstruction (mentionSome Ro) O → ∃ m ∈ O, ∃ p ∈ S, ¬ premT p m) ∧
      ¬ ObsComplete (mentionSome Ro) Set.univ := by
  refine ⟨fun S => ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩, some_range_not_complete⟩
  · exact (ha none ⟨trivial, fun _ _ => trivial⟩).elim
  · obtain ⟨m, -, p, -, hp⟩ := h {none} (Set.subset_univ _) none_obstruction
    exact (hp trivial).elim

end B007.ObstrReview
