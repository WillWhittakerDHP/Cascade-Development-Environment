import CascadeMemory.Support.Relevance.QuestionRelevance
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset

/-!
# When minimal determining sets survive a restriction, and when there is only one

A restriction `E ⊆ D` keeps the determining sets of `f` exactly when each pair of members of `D` with different answers
has below it a pair of members of `E` with different answers, agreeing wherever the first pair agrees.  Over finitely
many coordinates this is keeping the minimal determining sets.

Over finitely many coordinates every relevant coordinate is a single flip exactly when the flips determine `f`, and
exactly when there is one minimal determining set, which is then the set of flips.  Graft-closure (`graft_least`) is
sufficient for this and not necessary (`Limits.not_graftClosed`, `Limits.directlyJoined`): the condition concerns the
family and the question together.  It fails for the question `x a` on the family of all readings with `x a = x b`,
whatever the other coordinates (`equal_coordinates`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

variable {ι β γ : Type} {D E : Set (ι → β)} {f : (ι → β) → γ}

theorem exists_minDet_subset [Finite ι] {S : Set ι} (h : Determines D f S) : ∃ T ⊆ S, MinDet D f T := by
  obtain ⟨T, hT, hm⟩ := (Set.toFinite {T | Determines D f T}).exists_le_minimal h
  exact ⟨T, hT, hm.1, fun U hU hd => hU.2 (hm.2 hd hU.1)⟩

theorem determines_restrict_iff (hE : E ⊆ D) :
    (∀ J, Determines E f J ↔ Determines D f J) ↔
      ∀ x ∈ D, ∀ y ∈ D, f x ≠ f y → ∃ x' ∈ E, ∃ y' ∈ E, f x' ≠ f y' ∧ Agree x y ⊆ Agree x' y' := by
  constructor
  · intro h x hx y hy hne
    by_contra! hn
    exact hne ((h (Agree x y)).1 (fun x' hx' y' hy' ha => by_contra fun hne' => hn x' hx' y' hy' hne' ha)
      x hx y hy fun _ hi => hi)
  · refine fun h J => ⟨fun hJ x hx y hy ha => by_contra fun hne => ?_,
      fun hJ x hx y hy => hJ x (hE hx) y (hE hy)⟩
    obtain ⟨x', hx', y', hy', hne', hs⟩ := h x hx y hy hne
    exact hne' (hJ x' hx' y' hy' fun i hi => hs (ha i hi))

theorem minDet_iff_iff_determines_iff [Finite ι] :
    (∀ S, MinDet E f S ↔ MinDet D f S) ↔ ∀ J, Determines E f J ↔ Determines D f J := by
  refine ⟨fun h J => ⟨fun hJ => ?_, fun hJ => ?_⟩, fun h S => by simp only [MinDet, h]⟩
  · obtain ⟨T, hT, hm⟩ := exists_minDet_subset hJ
    exact ((h T).1 hm).1.mono hT
  · obtain ⟨T, hT, hm⟩ := exists_minDet_subset hJ
    exact ((h T).2 hm).1.mono hT

theorem unique_minDet_tfae [Finite ι] : List.TFAE [
    ∀ i, PRelevant D f i → Flip D f i,
    Determines D f {i | Flip D f i},
    ∃! S, MinDet D f S,
    ∀ S, MinDet D f S ↔ S = {i | Flip D f i}] := by
  simpa only [pEssential_iff_flip, pExcludes_iff, pSupport_iff] using
    Withdrawal.unique_support_tfae (base := Inquiry.RestrictionFutures.Delta f D) (prem := pairPrem)
      (q := fun _ => ()) (X := Set.univ) (Withdrawal.minComplete_of_finite _ (Set.toFinite Set.univ))
      ((pExcludes_iff _).2 determines_univ)

end Cascade.Support.Relevance
