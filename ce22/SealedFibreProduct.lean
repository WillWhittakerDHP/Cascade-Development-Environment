import Form.OpenGlue

/-!
# CE-22: the sealed-cut fibre product is amalgamation over projection side sets

For any PreSurgery, amalgamation is equivalent to the image being the join of its *own* projections
(release-only restatement of the projection case of `Research.B002.image_eq_join_iff`).
Instantiated at `Form.Pres.Open.Cut.pre`, the release theorem `Cut.fibre_product` is equivalent to
`Cut.amalg`.
-/

namespace CE22
open Cascade.Assembly

theorem amalg_iff_image_eq_join_proj {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) :
    Amalg S ↔
      (fun m => (S.ins m, S.out m)) '' Γ =
        join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by
  constructor
  · intro hA
    ext ⟨x, y⟩
    simp only [Set.mem_image, join, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨m, hm, rfl, rfl⟩; exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', e1, e2⟩
  · intro h m hm m' hm' he
    have hp : (S.ins m, S.out m') ∈ join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) :=
      ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    rw [← h] at hp
    obtain ⟨m'', hm'', e⟩ := hp
    exact ⟨m'', hm'', congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- `Cut.fibre_product` is exactly `Cut.amalg` restated: the converse direction holds. -/
theorem cut_amalg_of_fibre_product {R} (C : Form.Pres.Open.Cut R) (nm : Nat → Form.Pres.Open.Side)
    (h : (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y)) :
    Amalg (C.pre nm) :=
  (amalg_iff_image_eq_join_proj (C.pre nm)).2 h

/-- The release's `Cut.fibre_product` re-derived from `Cut.amalg` by the general lemma. -/
theorem cut_fibre_product_via_general {R} (C : Form.Pres.Open.Cut R) (nm : Nat → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) :=
  (amalg_iff_image_eq_join_proj (C.pre nm)).1 (C.amalg nm)

end CE22
