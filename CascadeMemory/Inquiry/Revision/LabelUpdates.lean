import CascadeMemory.Inquiry.Revision.DerivationLimits

/-!
# Updating labels and nogoods when a justification is added

In de Kleer's sense, a node's label is the family of minimal environments that derive it, and a nogood is a minimal
environment whose family is empty.  Here sets of environments that suffice are updated, minimal or not.

After a justification `A` for `t` is added, the nodes in under `E` are those in before under `E`, with `t` asserted
too if all of `A` was in (`in_addJust`).  Let `ℓ s` hold environments such that `s` is in exactly under those that
include one of them, and let `K` do the same for a property `Q` of the set of nodes that are in.  Then one step gives
such a set for `Q` after the addition (`covers_addJust`).  For the label of `u` take `Q` to be that `u` is in, and for
the nogoods that no situation meets all the contents of the nodes that are in.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

variable {M Tok : Type}

/-- The inquiry with one more justification `A` for `t`. -/
def JInquiry.addJust (J : JInquiry M Tok) (t : Tok) (A : Set Tok) : JInquiry M Tok :=
  { J with just := fun u => {B | B ∈ J.just u ∨ u = t ∧ B = A} }

open Classical in
theorem in_addJust (J : JInquiry M Tok) (t : Tok) (A E : Set Tok) :
    {u | In (J.addJust t A) E u} = {u | In J (if ∀ s ∈ A, In J E s then insert t E else E) u} := by
  have up {F u} (h : In J F u) : In (J.addJust t A) F u := by
    induction h with
    | asserted h => exact .asserted h
    | derived hB _ ih => exact .derived (.inl hB) ih
  ext u
  constructor
  · intro h
    induction h with
    | asserted h => exact .asserted (by split_ifs; exacts [.inr h, h])
    | derived hB _ ih =>
      obtain hB | ⟨rfl, rfl⟩ := hB
      · exact .derived hB ih
      · split_ifs at ih ⊢ with hA
        exacts [.asserted (.inl rfl), (hA ih).elim]
  · intro h
    change In J _ u at h
    split_ifs at h with hA
    · induction h with
      | asserted h =>
        obtain rfl | h := h
        exacts [.derived (.inr ⟨rfl, rfl⟩) fun s hs => up (hA s hs), .asserted h]
      | derived hB _ ih => exact .derived (.inl hB) ih
    · exact up h

theorem covers_addJust (J : JInquiry M Tok) (t : Tok) (A : Set Tok) {ℓ : Tok → Set (Set Tok)}
    (hℓ : ∀ s E, In J E s ↔ ∃ L ∈ ℓ s, L ⊆ E) {Q : Set Tok → Prop} {K : Set (Set Tok)}
    (hK : ∀ E, Q {u | In J E u} ↔ ∃ L ∈ K, L ⊆ E) (E : Set Tok) :
    Q {u | In (J.addJust t A) E u} ↔
      ∃ L ∈ K ∪ {L | ∃ N ∈ K, ∃ g : Tok → Set Tok, (∀ s ∈ A, g s ∈ ℓ s) ∧ L = N \ {t} ∪ ⋃ s ∈ A, g s}, L ⊆ E := by
  rw [in_addJust, hK]
  split_ifs with hA
  · constructor
    · rintro ⟨N, hN, h⟩
      choose! g hg hgE using fun s hs => (hℓ s E).1 (hA s hs)
      exact ⟨_, .inr ⟨N, hN, g, hg, rfl⟩, Set.union_subset (Set.sdiff_singleton_subset_iff.2 h)
        (Set.iUnion₂_subset hgE)⟩
    · rintro ⟨_, hN | ⟨N, hN, g, -, rfl⟩, h⟩
      exacts [⟨_, hN, h.trans (Set.subset_insert _ _)⟩,
        ⟨N, hN, Set.sdiff_singleton_subset_iff.1 (Set.subset_union_left.trans h)⟩]
  · refine ⟨fun ⟨N, hN, h⟩ => ⟨N, .inl hN, h⟩, ?_⟩
    rintro ⟨_, hN | ⟨N, hN, g, hg, rfl⟩, h⟩
    exacts [⟨_, hN, h⟩, (hA fun s hs => (hℓ s E).2 ⟨g s, hg s hs,
      (Set.subset_biUnion_of_mem hs).trans (Set.subset_union_right.trans h)⟩).elim]

end Cascade.Inquiry.Revision.Justification
