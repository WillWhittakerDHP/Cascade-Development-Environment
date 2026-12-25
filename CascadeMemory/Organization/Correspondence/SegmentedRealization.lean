import CascadeMemory.Excursion.WalkLifting.SegmentedWalks
import CascadeMemory.Organization.Correspondence.WalkRealization

/-!
# Segmented and realized label walks

A list of labels is `Excursion.WalkLifting.Segmented` when one walk of bearers can be cut into nonempty segments that
lie under the listed labels in order, and `RealizedWords.Realized` when segments of one bearer suffice.  A realized
list is segmented (`segmented_of_realized`), and nothing else is when no step joins two bearers of one label
(`segmented_iff_realized`); `Excursion.WalkLifting.one_place_not_enough` has a list that is only segmented.

If any two bearers of a label are joined by steps among its bearers, and each label has a bearer, every walk of
transported steps is segmented (`segmented_of_joined`).  Steps in one of the two directions between any two bearers of
a label do not suffice (`Limits.one_way_not_segmented`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Organization.Correspondence.WalkRealization
open _root_.Organization.Correspondence RealizedWords Relation Excursion.WalkLifting Excursion.Confinement

variable {X G : Type} {I : X → G → Prop} {R : X → X → Prop}

theorem segmented_of_realized {gs : List G} (h : Realized I R gs) : Segmented I R gs :=
  let ⟨ps, hp, hc⟩ := realized_iff_labelled.1 h
  (segmented_iff gs).2 ⟨ps, hp, hc.imp fun p _ r => ⟨p.1.1, .refl, r⟩⟩

theorem segmented_iff_realized (h : ∀ g a b, I a g → I b g → ¬ R a b) {gs : List G} :
    Segmented I R gs ↔ Realized I R gs := by
  refine ⟨fun hs => ?_, segmented_of_realized⟩
  obtain ⟨ps, hp, hc⟩ := (segmented_iff gs).1 hs
  refine realized_iff_labelled.2 ⟨ps, hp, hc.imp fun p q ⟨a, hw, r⟩ => ?_⟩
  obtain rfl | ⟨_, hz, -⟩ := hw.cases_head
  · exact r
  · exact (h _ _ _ hz.1 hz.2.1 hz.2.2).elim

theorem segmented_of_joined (hI : ∀ g, ∃ x, I x g)
    (h : ∀ g x y, I x g → I y g → ReflTransGen (Within {a | I a g} R) x y) {gs : List G}
    (hc : gs.IsChain (transR I R)) : Segmented I R gs := by
  refine all_segmented_iff.2 (walksLift_of_back_at_targets (fun g => ?_) fun _ a b c _ hab hbc => ?_) gs hc
  · obtain ⟨x, hx⟩ := hI g
    exact ⟨⟨(x, g), hx⟩, rfl⟩
  · obtain ⟨d, hd, r⟩ := hbc
    have hd' : I d b.1.2 := confined_mem (U := {x | I x b.1.2}) b.2 hd
    exact ⟨c, rfl, d, h _ _ _ a.2 (hab ▸ hd'), r⟩

end Cascade.Organization.Correspondence.WalkRealization
