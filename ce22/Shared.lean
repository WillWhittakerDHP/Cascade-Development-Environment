import Cascade.Assembly.JoinTree
import Form.OpenGlue

/-!
# CE-22: the common construction behind `Tree.cut_image` and `Cut.fibre_product`

Both release theorems state that the image of a family under the two readouts of a
`Cascade.Assembly.PreSurgery` is a `Cascade.Assembly.join` of two side sets over equality of
interface values. `FibreProduct S Γ₁ Γ₂` names that statement. `fibreProduct_iff` characterizes it
(amalgamation plus two identifications of realized halves); `fibreProduct_proj_iff` is the case
where the side sets are the projections of the image, which is equivalent to `Amalg S` alone.

* `Form.Pres.Open.Cut.fibre_product` is `FibreProduct (C.pre nm)` over the projections, so it says
  exactly `Amalg (C.pre nm)` (`sealed_fibre_iff_amalg`).
* `Cascade.TreeFamily.Tree.cut_image` is `FibreProduct (Tree.cut ..)` over the side trees' own
  families, which is strictly more: `Amalg` plus both identifications.
-/

namespace CE22

open Cascade.Assembly

universe u

variable {M X Y I : Type}

/-- The image of the family under the two readouts of `S` is the join of the side sets
`Γ₁`, `Γ₂` over equality of interface values. -/
def FibreProduct {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) : Prop :=
  (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)

/-- **The fibre product over arbitrary side sets** is amalgamation together with the inside
and outside identifications of realized halves. -/
theorem fibreProduct_iff {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    FibreProduct S Γ₁ Γ₂ ↔
      Amalg S ∧
      S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
      S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} := by
  unfold FibreProduct
  constructor
  · intro h
    have mem : ∀ x y, (x, y) ∈ (fun m => (S.ins m, S.out m)) '' Γ ↔
        (x ∈ Γ₁ ∧ y ∈ Γ₂ ∧ S.ι x = S.κ y) := by
      intro x y; rw [h]; exact Iff.rfl
    have self : ∀ m ∈ Γ, S.ins m ∈ Γ₁ ∧ S.out m ∈ Γ₂ ∧ S.ι (S.ins m) = S.κ (S.out m) :=
      fun m hm => (mem (S.ins m) (S.out m)).1 ⟨m, hm, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro m hm m' hm' he
      obtain ⟨m'', hm'', e⟩ := (mem (S.ins m) (S.out m')).2 ⟨(self m hm).1, (self m' hm').2.1, he⟩
      simp only [Prod.mk.injEq] at e
      exact ⟨m'', hm'', e.1, e.2⟩
    · ext x
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(self m hm).1, S.out m, (self m hm).2.1, (self m hm).2.2⟩
      · rintro ⟨hx, y, hy, he⟩
        obtain ⟨m, hm, e⟩ := (mem x y).2 ⟨hx, hy, he⟩
        simp only [Prod.mk.injEq] at e
        exact ⟨m, hm, e.1⟩
    · ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(self m hm).2.1, S.ins m, (self m hm).1, (self m hm).2.2⟩
      · rintro ⟨hy, x, hx, he⟩
        obtain ⟨m, hm, e⟩ := (mem x y).2 ⟨hx, hy, he⟩
        simp only [Prod.mk.injEq] at e
        exact ⟨m, hm, e.2⟩
  · rintro ⟨hA, hI, hO⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hx : S.ins m ∈ S.ins '' Γ := ⟨m, hm, rfl⟩
      have hy : S.out m ∈ S.out '' Γ := ⟨m, hm, rfl⟩
      rw [hI] at hx
      rw [hO] at hy
      exact ⟨hx.1, hy.1, S.compat m hm⟩
    · rintro ⟨hx, hy, he⟩
      have hx' : x ∈ S.ins '' Γ := by rw [hI]; exact ⟨hx, y, hy, he⟩
      have hy' : y ∈ S.out '' Γ := by rw [hO]; exact ⟨hy, x, hx, he⟩
      obtain ⟨m, hm, rfl⟩ := hx'
      obtain ⟨m', hm', rfl⟩ := hy'
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp only [e1, e2]⟩

/-- **Projection case.** Over the projections of the image, the fibre product says exactly
`Amalg S`: both identifications hold for every `S`. -/
theorem fibreProduct_proj_iff {Γ : Set M} (S : PreSurgery Γ X Y I) :
    FibreProduct S (S.ins '' Γ) (S.out '' Γ) ↔ Amalg S := by
  rw [fibreProduct_iff]
  constructor
  · exact fun h => h.1
  · intro hA
    refine ⟨hA, ?_, ?_⟩
    · ext x
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨m, hm, rfl⟩, S.compat m hm⟩
      · rintro ⟨hx, -⟩; exact hx
    · ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm, rfl⟩, S.ins m, ⟨m, hm, rfl⟩, S.compat m hm⟩
      · rintro ⟨hy, -⟩; exact hy

/-- A fibre product over any side sets implies the projection form (it carries `Amalg`). -/
theorem FibreProduct.proj {Γ : Set M} {S : PreSurgery Γ X Y I} {Γ₁ : Set X} {Γ₂ : Set Y}
    (h : FibreProduct S Γ₁ Γ₂) : FibreProduct S (S.ins '' Γ) (S.out '' Γ) :=
  (fibreProduct_proj_iff S).2 ((fibreProduct_iff S Γ₁ Γ₂).1 h).1

/-- The converse fails: the projection form does not give a fibre product over given side sets.
Empty family, one-point interface, side sets `univ`. -/
theorem proj_not_sufficient :
    ∃ (S : PreSurgery (∅ : Set Unit) Unit Unit Unit),
      FibreProduct S (S.ins '' ∅) (S.out '' ∅) ∧ ¬ FibreProduct S Set.univ Set.univ := by
  refine ⟨⟨id, id, id, id, fun _ h => absurd h (Set.notMem_empty _)⟩, ?_, ?_⟩
  · exact (fibreProduct_proj_iff _).2 (fun m hm => absurd hm (Set.notMem_empty _))
  · intro h
    have : ((), ()) ∈ (fun m => (id m, id m)) '' (∅ : Set Unit) := by
      unfold FibreProduct at h
      rw [h]
      exact ⟨Set.mem_univ _, Set.mem_univ _, rfl⟩
    obtain ⟨m, hm, -⟩ := this
    exact Set.notMem_empty _ hm

/-! ## The two release theorems as instances -/

section Sealed

open Form Form.Pres.Open

/-- `Form.Pres.Open.Cut.fibre_product`'s statement is `FibreProduct (C.pre nm)` over the
projections, hence equivalent to `Amalg (C.pre nm)`. -/
theorem sealed_fibre_iff_amalg {R : Form.Pres} (C : Form.Pres.Open.Cut R)
    (nm : Nat → Form.Pres.Open.Side) :
    ((fun G => (C.ins G, C.out G)) '' C.fam nm =
        Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm)
          (fun x y => C.face x = C.face y)) ↔
      Amalg (C.pre nm) :=
  fibreProduct_proj_iff (C.pre nm)

/-- The release's `fibre_product`, re-derived from the release's `amalg` through the general lemma. -/
example {R : Form.Pres} (C : Form.Pres.Open.Cut R) (nm : Nat → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm)
        (fun x y => C.face x = C.face y) :=
  (sealed_fibre_iff_amalg C nm).2 (C.amalg nm)

/-- And conversely: the release's `amalg` from the release's `fibre_product`. -/
example {R : Form.Pres} (C : Form.Pres.Open.Cut R) (nm : Nat → Form.Pres.Open.Side) :
    Amalg (C.pre nm) :=
  (sealed_fibre_iff_amalg C nm).1 (C.fibre_product nm)

end Sealed

section Tree

open Cascade.TreeFamily

variable {α : Type}

/-- `Tree.cut_image` is `FibreProduct (Tree.cut ..)` over the side trees' own families. -/
theorem tree_cut_fibre (vals : List α) (F G : Forest α) :
    FibreProduct (Tree.cut ⟨vals, F.append G⟩ F.len)
      {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} :=
  Tree.cut_image vals F G

/-- `Tree.amalg_cut` as a corollary of `Tree.cut_image` through the general lemma. -/
example (vals : List α) (F G : Forest α) : Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  ((fibreProduct_iff _ _ _).1 (tree_cut_fibre vals F G)).1

/-- The tree analogue of the sealed `fibre_product` (projection form), from `Tree.amalg_cut`. -/
theorem tree_cut_fibre_proj (vals : List α) (F G : Forest α) :
    FibreProduct (Tree.cut ⟨vals, F.append G⟩ F.len)
      ((Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s})
      ((Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s}) :=
  (fibreProduct_proj_iff _).2 (Tree.amalg_cut vals F G)

/-- The inside identification at a root cut, from `Tree.cut_image` alone: the realized inside
halves are the inside-feasible halves whose root value the outside admits. -/
theorem tree_ins_ident (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | (⟨vals, F⟩ : Tree α).Fits x ∧ ∃ y, (⟨vals, G⟩ : Tree α).Fits y ∧ x.1 = y.1} := by
  have h := ((fibreProduct_iff _ _ _).1 (tree_cut_fibre vals F G)).2.1
  rw [h]
  rfl

end Tree

end CE22
