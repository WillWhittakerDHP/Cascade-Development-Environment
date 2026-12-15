import Form.OpenGlue

/-!
# CE-22: the projection fibre product is amalgamation, for any PreSurgery

`image_eq_join_proj_iff`: for any `PreSurgery S` on Γ, the image of Γ under the halves equals the
compatible join of the family's **own** projections iff `Amalg S`.

Consequences checked below:
* `Form.Pres.Open.Cut.fibre_product` is recovered from `Form.Pres.Open.Cut.amalg` alone;
* conversely `fibre_product` gives back `Cut.amalg`, so the two release theorems are equivalent.

So `Cut.fibre_product` is the projection case (h2m89gmt item 4 / `irect_iff`), not a fibre product
over independently defined side sets as `Cascade.TreeFamily.Tree.cut_image` is.
-/

namespace CE22

open Cascade.Assembly

theorem image_eq_join_proj_iff {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) :
    (fun m => (S.ins m, S.out m)) '' Γ =
        join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    have hp : (S.ins m, S.out m') ∈ join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) :=
      ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    rw [← h] at hp
    obtain ⟨m'', hm'', e⟩ := hp
    simp only [Prod.mk.injEq] at e
    exact ⟨m'', hm'', e.1, e.2⟩
  · intro hA
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp [e1, e2]⟩

/-- `Cut.fibre_product`'s statement, from `Cut.amalg` and the generic lemma only. -/
theorem cut_fibre_product_of_amalg {R : Form.Pres} (C : Form.Pres.Open.Cut R)
    (nm : Nat → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) :=
  (image_eq_join_proj_iff (C.pre nm)).2 (C.amalg nm)

/-- Conversely, `Cut.fibre_product` gives `Cut.amalg`: the two release theorems are equivalent. -/
theorem cut_amalg_of_fibre_product {R : Form.Pres} (C : Form.Pres.Open.Cut R)
    (nm : Nat → Form.Pres.Open.Side) : Amalg (C.pre nm) :=
  (image_eq_join_proj_iff (C.pre nm)).1 (C.fibre_product nm)

end CE22
