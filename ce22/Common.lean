import Cascade.Assembly.JoinTree
import Form.OpenGlue

/-!
# CE-22: the common construction behind `Tree.cut_image` and `Cut.fibre_product`

Both release theorems state that the image of a family under the two readouts of a
`Cascade.Assembly.PreSurgery` is a `Cascade.Assembly.join` of two side sets over equality of
interface values. `FibreProduct S Γ₁ Γ₂` names that statement. What distinguishes the two
theorems is the choice of side sets:

* tree cut: side sets defined *without reference to the whole family* (the side trees' own families);
* sealed presentation cut: side sets are the *projections* of the family itself.

The projection form is equivalent to `Amalg` (`fibreProduct_proj_iff`), so `Cut.fibre_product`
carries exactly the content of `Cut.amalg`; the tree form implies `Amalg` and both
identifications of realized halves, and through them the projection form.
-/

namespace CE22

open Cascade.Assembly

variable {M X Y I : Type} {Γ : Set M}

/-- The image of the family under the two readouts. -/
def img (S : PreSurgery Γ X Y I) : Set (X × Y) := (fun m => (S.ins m, S.out m)) '' Γ

/-- **Fibre product at a cut over side sets `Γ₁`, `Γ₂`**: the image of the family is the join of
the side sets over equality of interface values. -/
def FibreProduct (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) : Prop :=
  img S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)

theorem mem_img {S : PreSurgery Γ X Y I} {m : M} (hm : m ∈ Γ) : (S.ins m, S.out m) ∈ img S :=
  ⟨m, hm, rfl⟩

/-- Any fibre product, over any side sets, gives amalgamation. -/
theorem amalg_of_fibreProduct {S : PreSurgery Γ X Y I} {Γ₁ : Set X} {Γ₂ : Set Y}
    (h : FibreProduct S Γ₁ Γ₂) : Amalg S := by
  intro m hm m' hm' he
  have h1 : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
    rw [← h]; exact mem_img hm
  have h2 : (S.ins m', S.out m') ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
    rw [← h]; exact mem_img hm'
  have h3 : (S.ins m, S.out m') ∈ img S := by
    rw [h]; exact ⟨h1.1, h2.2.1, he⟩
  obtain ⟨m'', hm'', e⟩ := h3
  simp only [Prod.mk.injEq] at e
  exact ⟨m'', hm'', e.1, e.2⟩

/-- Any fibre product gives the inside identification: realized inside halves are the
side-feasible inside halves that some side-feasible outside half admits. -/
theorem ins_image_of_fibreProduct {S : PreSurgery Γ X Y I} {Γ₁ : Set X} {Γ₂ : Set Y}
    (h : FibreProduct S Γ₁ Γ₂) :
    S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    have h1 : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
      rw [← h]; exact mem_img hm
    exact ⟨h1.1, S.out m, h1.2.1, h1.2.2⟩
  · rintro ⟨hx, y, hy, he⟩
    have h3 : (x, y) ∈ img S := by rw [h]; exact ⟨hx, hy, he⟩
    obtain ⟨m, hm, e⟩ := h3
    simp only [Prod.mk.injEq] at e
    exact ⟨m, hm, e.1⟩

/-- **The projection form is amalgamation.** With the side sets taken to be the projections of
the family, the fibre product holds iff `Amalg`. -/
theorem fibreProduct_proj_iff (S : PreSurgery Γ X Y I) :
    FibreProduct S (S.ins '' Γ) (S.out '' Γ) ↔ Amalg S := by
  refine ⟨amalg_of_fibreProduct, fun hA => ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, hm, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
  · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
    exact ⟨m'', hm'', Prod.ext e1 e2⟩

/-- A fibre product over any side sets implies the projection form. -/
theorem fibreProduct_proj_of {S : PreSurgery Γ X Y I} {Γ₁ : Set X} {Γ₂ : Set Y}
    (h : FibreProduct S Γ₁ Γ₂) : FibreProduct S (S.ins '' Γ) (S.out '' Γ) :=
  (fibreProduct_proj_iff S).2 (amalg_of_fibreProduct h)

/-! ## The two release theorems as instances -/

section Tree
open Cascade.TreeFamily

/-- `Tree.cut_image` is a fibre product over side sets defined independently of the family. -/
theorem tree_fibreProduct {α : Type} (vals : List α) (F G : Forest α) :
    FibreProduct (Tree.cut ⟨vals, F.append G⟩ F.len)
      {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} :=
  Tree.cut_image vals F G

/-- The adopted `Tree.amalg_cut` statement, from `cut_image` through the common construction. -/
theorem tree_amalg {α : Type} (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  amalg_of_fibreProduct (tree_fibreProduct vals F G)

/-- The tree fibre product, restated in the projection form of `Cut.fibre_product`. -/
theorem tree_fibreProduct_proj {α : Type} (vals : List α) (F G : Forest α) :
    FibreProduct (Tree.cut ⟨vals, F.append G⟩ F.len)
      ((Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s})
      ((Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s}) :=
  fibreProduct_proj_of (tree_fibreProduct vals F G)

/-- The inside identification at a root cut, from the common construction. -/
theorem tree_ins_ident {α : Type} (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | (⟨vals, F⟩ : Tree α).Fits x ∧ ∃ y, (⟨vals, G⟩ : Tree α).Fits y ∧ x.1 = y.1} := by
  rw [ins_image_of_fibreProduct (tree_fibreProduct vals F G)]
  rfl

end Tree

section Form
open Form Form.Pres.Open

/-- `Cut.fibre_product` is the projection form of the common construction. -/
theorem form_fibreProduct {R : Form.Pres} (C : Cut R) (nm : Nat → Side) :
    FibreProduct (C.pre nm) (C.ins '' C.fam nm) (C.out '' C.fam nm) :=
  Form.Pres.Open.Cut.fibre_product C nm

/-- `Cut.fibre_product` re-derived from `Cut.amalg` alone: its content is exactly amalgamation. -/
theorem form_fibreProduct_of_amalg {R : Form.Pres} (C : Cut R) (nm : Nat → Side) :
    FibreProduct (C.pre nm) (C.ins '' C.fam nm) (C.out '' C.fam nm) :=
  (fibreProduct_proj_iff (C.pre nm)).2 (C.amalg nm)

/-- And conversely `Cut.amalg` follows from `Cut.fibre_product`. -/
theorem form_amalg_of_fibreProduct {R : Form.Pres} (C : Cut R) (nm : Nat → Side) :
    Amalg (C.pre nm) :=
  amalg_of_fibreProduct (form_fibreProduct C nm)

end Form

end CE22
