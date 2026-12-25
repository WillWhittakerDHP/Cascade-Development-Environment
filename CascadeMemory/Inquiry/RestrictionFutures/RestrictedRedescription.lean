import CascadeMemory.Inquiry.RestrictionFutures.Compression

/-!
# Restriction futures over a restricted repertoire, read from an image of the family

For a question `q` with some possible answer and restrictions from `Rep`, the image of a subfamily of `D` under `a`
determines whether `q` is resolved after every word exactly when, after every word, replacing the two members of
an unresolved pair by members of `D` with the same images leaves an unresolved pair.  The restrictions need not be
constant on the fibres of `a`: none matters where `q` is constant.  When the whole answer field is to be recovered they
must be (`Supply.RetainedImage.Serving.serves_iff_words`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures

open _root_.Inquiry.Resolution Compression

theorem image_determines_restricted_future_iff {W A B : Type} [Nonempty B] (q : W → B) (a : W → A) {D : Set W}
    (Rep : Set (Set W)) :
    (∀ Γ ⊆ D, ∀ Γ' ⊆ D, a '' Γ = a '' Γ' → RFutRep Rep (partIssue q) Γ Γ') ↔
      ∀ l : List (Set W), (∀ E ∈ l, E ∈ Rep) → ∀ p ∈ Delta q (restrictWord l D), ∀ x ∈ D, ∀ y ∈ D,
        a x = a p.1 → a y = a p.2 → (x, y) ∈ Delta q (restrictWord l D) := by
  simp only [RFutRep, restrictWord_eq]
  constructor
  · rintro h l hl ⟨m, n⟩ ⟨hm, hn, hne⟩ x hx y hy hxm hyn
    have := h {m, n} (Set.pair_subset hm.1 hn.1) {x, y} (Set.pair_subset hx hy)
      (by simp only [Set.image_pair, hxm, hyn]) l hl
    obtain ⟨u, ⟨hu, huE⟩, v, ⟨hv, hvE⟩, huv⟩ := (notMem_partIssue_iff_pair q _).1 (mt this.2
      ((notMem_partIssue_iff_pair q _).2 ⟨m, ⟨by simp, hm.2⟩, n, ⟨by simp, hn.2⟩, hne⟩))
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [absurd rfl huv, ⟨⟨hx, huE⟩, ⟨hy, hvE⟩, huv⟩, ⟨⟨hx, hvE⟩, ⟨hy, huE⟩, huv.symm⟩, absurd rfl huv]
  · intro h Γ hΓ Γ' hΓ' e l hl
    have key : ∀ Γ ⊆ D, ∀ Γ' ⊆ D, a '' Γ = a '' Γ' → Γ ∩ ⋂ E ∈ l, E ∉ partIssue q →
        Γ' ∩ ⋂ E ∈ l, E ∉ partIssue q := by
      intro Γ hΓ Γ' hΓ' e hu
      obtain ⟨m, hm, n, hn, hne⟩ := (notMem_partIssue_iff_pair q _).1 hu
      obtain ⟨x, hx, hxm⟩ := e.subset (Set.mem_image_of_mem a hm.1)
      obtain ⟨y, hy, hyn⟩ := e.subset (Set.mem_image_of_mem a hn.1)
      obtain ⟨h1, h2, h3⟩ := h l hl (m, n) ⟨⟨hΓ hm.1, hm.2⟩, ⟨hΓ hn.1, hn.2⟩, hne⟩ x (hΓ' hx) y (hΓ' hy) hxm hyn
      exact (notMem_partIssue_iff_pair q _).2 ⟨x, ⟨hx, h1.2⟩, y, ⟨hy, h2.2⟩, h3⟩
    exact not_iff_not.1 ⟨key Γ hΓ Γ' hΓ' e, key Γ' hΓ' Γ hΓ e.symm⟩

end Cascade.Inquiry.RestrictionFutures
