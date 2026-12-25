import CascadeMemory.Inquiry.Menus.Preservation

/-!
# When a smaller comparison decides menu preservation

Beside every surrounding driven by the same control, a part keeps the whole's menus iff it is dominated at each
control value (`preserves_beside_iff`, where `κ p` and `l r` are the control values that the procedures set and `E k`
is what the surrounding answers at `k`); beside one given surrounding this is not necessary
(`Examples.FaultLog.preserves_beside_orig`).  Finite menus decide all menus for every C iff the menus D offers are
closed under directed unions (`preserves_of_finite_iff_directed_closed`).  Menus of at most two questions decide the
finite ones when D's procedures are linearly ordered and each question is answered on an interval of them
(`preserves_finite_of_encard_le_two`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

universe u v
variable {P R Q : Type*} {K : Type v} {SC : P → Set Q} {SD : R → Set Q}

theorem preserves_beside_iff {κ : P → K} {l : R → K} :
    (∀ (Q' : Type v) (E : K → Set Q'),
      Preserves Set.univ (fun p => Sum.inl '' SC p ∪ Sum.inr '' E (κ p))
        (fun r => Sum.inl '' SD r ∪ Sum.inr '' E (l r))) ↔
      ∀ p, ∃ r, l r = κ p ∧ SC p ⊆ SD r := by
  simp only [preserves_univ_iff]
  refine ⟨fun h p => ?_, fun h Q' E p => ?_⟩
  · obtain ⟨r, hr⟩ := h K (fun k => {k}) p
    refine ⟨r, ?_, fun q hq => ?_⟩
    · simpa [eq_comm] using hr (.inr ⟨κ p, rfl, rfl⟩)
    · simpa using hr (.inl ⟨q, hq, rfl⟩)
  · obtain ⟨r, hl, hr⟩ := h p
    exact ⟨r, by rw [hl]; gcongr⟩

theorem preserves_of_finite_iff_directed_closed :
    (∀ (P : Type u) (SC : P → Set Q), Preserves {M | M.Finite} SC SD → Preserves Set.univ SC SD) ↔
      ∀ 𝓕 : Set (Set Q), 𝓕.Nonempty → DirectedOn (· ⊆ ·) 𝓕 → (∀ M ∈ 𝓕, Offers SD M) → Offers SD (⋃₀ 𝓕) := by
  refine ⟨fun h 𝓕 hne hd ho => ?_, fun h P SC =>
    (preserves_univ_iff_finite_of_offers_directed_closed SC SD h).2⟩
  refine h PUnit (fun _ => ⋃₀ 𝓕) (fun F hF ⟨_, hs⟩ => ?_) _ trivial ⟨⟨⟩, subset_rfl⟩
  obtain ⟨M, hM, hFM⟩ := hd.exists_mem_subset_of_finite_of_subset_sUnion hne hF hs
  exact (ho M hM).imp fun _ => hFM.trans

theorem preserves_finite_of_encard_le_two [LinearOrder R] (hc : ∀ q, {r | q ∈ SD r}.OrdConnected)
    (h : Preserves {M | M.encard ≤ 2} SC SD) : Preserves {M | M.Finite} SC SD := by
  rintro M hM ⟨p, hp⟩
  obtain rfl | hne := M.eq_empty_or_nonempty
  · exact h ∅ (by simp) ⟨p, hp⟩
  have : Nonempty R := (h ∅ (by simp) ⟨p, Set.empty_subset _⟩).nonempty
  have key : ∀ q ∈ M, ∀ q' ∈ M, ∃ r, q ∈ SD r ∧ q' ∈ SD r := fun q hq q' hq' => by
    obtain ⟨r, hr⟩ := h {q, q'} ((Set.encard_insert_le _ _).trans (by simp [one_add_one_eq_two]))
      ⟨p, Set.pair_subset (hp hq) (hp hq')⟩
    exact ⟨r, hr (by simp), hr (by simp)⟩
  choose! r h₁ h₂ using key
  -- the least of `r q ·` for each `q`, and then the greatest of these
  choose! m hm hmin using fun q (_ : q ∈ M) => Set.exists_min_image M (r q) hM hne
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image M (fun q => r q (m q)) hM hne
  exact ⟨r x (m x), fun q hq =>
    (hc q).out (h₁ q hq _ (hm q hq)) (h₂ x hx q hq) ⟨hmax q hq, hmin x hx q hq⟩⟩

end Cascade.Inquiry.Menus.Preservation
