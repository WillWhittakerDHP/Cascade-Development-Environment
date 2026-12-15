import Cascade.Assembly.JoinTree
import Form.OpenGlue

/-!
# CE-22 — the common construction behind `Tree.cut_image` and `Open.Cut.fibre_product`

Both release theorems have the form

    (ins, out) '' Γ = join Γ₁ Γ₂ (fun x y => ι x = κ y)

for a `Cascade.Assembly.PreSurgery S` on a family `Γ`.  They differ in the side sets:

* `Tree.cut_image`: `Γ₁, Γ₂` are the families of the two side trees, defined without reference
  to `Γ` (*independent sides*);
* `Open.Cut.fibre_product`: `Γ₁ = ins '' Γ`, `Γ₂ = out '' Γ` (*projected sides*).

Contents:
* `Recomb S` — a recombination operator on situations, valid on matched pairs; `Recomb.amalg`.
  `amalg_iff_recomb` (given `Nonempty M`): amalgamation is exactly the existence of one.
* `pairImg_eq_join_proj_iff`: the projected-side fibre product is equivalent to `Amalg S`.
* `pairImg_eq_join_iff`: the independent-side fibre product is `Amalg S` plus two
  identifications (a release-build restatement of B002's `image_eq_join_iff`).
* Tree instance `treeRecomb` (append of the split halves) and presentation instance
  `presRecomb` (`Cut.recomb`); `Open.Cut.fibre_product` re-derived and shown equivalent to
  `Open.Cut.amalg`; `Tree.cut_image` shown to give amalgamation and the two identifications,
  and the tree's projected-side fibre product derived.
-/

namespace CE22
open Cascade.Assembly

section Abstract
variable {M X Y I : Type} {Γ : Set M}

/-- The pair image of a family under the two readouts. -/
def pairImg (S : PreSurgery Γ X Y I) : Set (X × Y) := (fun m => (S.ins m, S.out m)) '' Γ

/-- **Recombination on matched pairs**: an operator taking the inside part of one situation and
the outside part of another with matching interface values to a situation of the family with
exactly those parts.  `ISurgery` is the special case `rec m m' = glue (ins m) (out m')` with the
readout laws holding unconditionally. -/
structure Recomb (S : PreSurgery Γ X Y I) where
  mix : M → M → M
  mem : ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → mix m m' ∈ Γ
  ins_rec : ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → S.ins (mix m m') = S.ins m
  out_rec : ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → S.out (mix m m') = S.out m'

theorem Recomb.amalg {S : PreSurgery Γ X Y I} (r : Recomb S) : Amalg S :=
  fun m hm m' hm' he => ⟨r.mix m m', r.mem m hm m' hm' he, r.ins_rec m hm m' hm' he,
    r.out_rec m hm m' hm' he⟩

/-- An `ISurgery` gives a recombination. -/
def ofISurgery (S : ISurgery Γ X Y I) : Recomb S.pre where
  mix m m' := S.glue (S.ins m) (S.out m')
  mem m hm m' hm' he := S.amalg m hm m' hm' he
  ins_rec _ _ _ _ _ := S.ins_glue _ _
  out_rec _ _ _ _ _ := S.out_glue _ _

/-- **Amalgamation is exactly the existence of a recombination** (on an inhabited carrier). -/
theorem amalg_iff_recomb [Nonempty M] (S : PreSurgery Γ X Y I) :
    Amalg S ↔ Nonempty (Recomb S) := by
  classical
  constructor
  · intro hA
    refine ⟨{ mix := fun m m' => Classical.epsilon
                (fun m'' => m'' ∈ Γ ∧ S.ins m'' = S.ins m ∧ S.out m'' = S.out m'),
              mem := ?_, ins_rec := ?_, out_rec := ?_ }⟩
    · intro m hm m' hm' he
      obtain ⟨m'', h⟩ := hA m hm m' hm' he
      exact (Classical.epsilon_spec (p := fun m'' => m'' ∈ Γ ∧ S.ins m'' = S.ins m ∧
        S.out m'' = S.out m') ⟨m'', h⟩).1
    · intro m hm m' hm' he
      obtain ⟨m'', h⟩ := hA m hm m' hm' he
      exact (Classical.epsilon_spec (p := fun m'' => m'' ∈ Γ ∧ S.ins m'' = S.ins m ∧
        S.out m'' = S.out m') ⟨m'', h⟩).2.1
    · intro m hm m' hm' he
      obtain ⟨m'', h⟩ := hA m hm m' hm' he
      exact (Classical.epsilon_spec (p := fun m'' => m'' ∈ Γ ∧ S.ins m'' = S.ins m ∧
        S.out m'' = S.out m') ⟨m'', h⟩).2.2
  · rintro ⟨r⟩; exact r.amalg

/-- **Projected sides: the fibre product is amalgamation.** -/
theorem pairImg_eq_join_proj_iff (S : PreSurgery Γ X Y I) :
    pairImg S = join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    have hmem : (S.ins m, S.out m') ∈ pairImg S := by
      rw [h]; exact ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    obtain ⟨m'', hm'', e⟩ := hmem
    simp only [Prod.mk.injEq] at e
    exact ⟨m'', hm'', e.1, e.2⟩
  · intro hA
    ext ⟨x, y⟩
    simp only [pairImg, Set.mem_image, join, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨m, hm, rfl, rfl⟩; exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', e1, e2⟩

/-- **Independent sides: the fibre product is amalgamation plus two identifications** of the
realized halves with the side-feasible halves the other side admits. -/
theorem pairImg_eq_join_iff (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    pairImg S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
        S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} := by
  have mem_img : ∀ m ∈ Γ, (S.ins m, S.out m) ∈ pairImg S := fun m hm => ⟨m, hm, rfl⟩
  constructor
  · intro h
    have side : ∀ m ∈ Γ, S.ins m ∈ Γ₁ ∧ S.out m ∈ Γ₂ := by
      intro m hm; have := mem_img m hm; rw [h] at this; exact ⟨this.1, this.2.1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro m hm m' hm' he
      have hj : (S.ins m, S.out m') ∈ pairImg S := by
        rw [h]; exact ⟨(side m hm).1, (side m' hm').2, he⟩
      obtain ⟨m'', hm'', e⟩ := hj
      simp only [Prod.mk.injEq] at e
      exact ⟨m'', hm'', e.1, e.2⟩
    · ext x; constructor
      · rintro ⟨m, hm, rfl⟩; exact ⟨(side m hm).1, S.out m, (side m hm).2, S.compat m hm⟩
      · rintro ⟨hx, y, hy, he⟩
        have hj : (x, y) ∈ pairImg S := by rw [h]; exact ⟨hx, hy, he⟩
        obtain ⟨m, hm, e⟩ := hj
        exact ⟨m, hm, (Prod.mk.injEq _ _ _ _ ▸ e).1⟩
    · ext y; constructor
      · rintro ⟨m, hm, rfl⟩; exact ⟨(side m hm).2, S.ins m, (side m hm).1, S.compat m hm⟩
      · rintro ⟨hy, x, hx, he⟩
        have hj : (x, y) ∈ pairImg S := by rw [h]; exact ⟨hx, hy, he⟩
        obtain ⟨m, hm, e⟩ := hj
        exact ⟨m, hm, (Prod.mk.injEq _ _ _ _ ▸ e).2⟩
  · rintro ⟨hA, hi, ho⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have h1 : S.ins m ∈ S.ins '' Γ := ⟨m, hm, rfl⟩
      have h2 : S.out m ∈ S.out '' Γ := ⟨m, hm, rfl⟩
      rw [hi] at h1; rw [ho] at h2
      exact ⟨h1.1, h2.1, S.compat m hm⟩
    · rintro ⟨hx, hy, he⟩
      have h1 : x ∈ S.ins '' Γ := by rw [hi]; exact ⟨hx, y, hy, he⟩
      have h2 : y ∈ S.out '' Γ := by rw [ho]; exact ⟨hy, x, hx, he⟩
      obtain ⟨m, hm, rfl⟩ := h1
      obtain ⟨m', hm', rfl⟩ := h2
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp only [e1, e2]⟩

/-- Independent sides imply projected sides (the converse needs the identifications). -/
theorem proj_of_indep (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : pairImg S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) :
    pairImg S = join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) :=
  (pairImg_eq_join_proj_iff S).2 ((pairImg_eq_join_iff S Γ₁ Γ₂).1 h).1

end Abstract

/-! ## Tree instance -/

section Tree
open Cascade.TreeFamily
variable {α : Type}

/-- The tree recombination: the first `n` subtree labels of `s`, the rest of `s'`. -/
def treeRec (n : ℕ) (s s' : α × Labels α) : α × Labels α :=
  (s.1, (s.2.splitAt n).1.append (s'.2.splitAt n).2)

/-- **Root cuts of tree families carry a recombination** (concatenation of split halves). -/
def treeRecomb (vals : List α) (F G : Forest α) : Recomb (Tree.cut ⟨vals, F.append G⟩ F.len) where
  mix := treeRec F.len
  mem := by
    rintro ⟨a, L⟩ ⟨ha, hL⟩ ⟨a', L'⟩ ⟨-, hL'⟩ he
    change a = a' at he
    subst he
    obtain ⟨h₁, -, -⟩ := Forest.fits_append_split hL
    obtain ⟨-, h₂', -⟩ := Forest.fits_append_split hL'
    exact ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨_, _, rfl, h₁, h₂'⟩⟩
  ins_rec := by
    rintro ⟨a, L⟩ ⟨ha, hL⟩ ⟨a', L'⟩ ⟨-, hL'⟩ he
    obtain ⟨l₁, l₂, rfl, h₁, -⟩ := (Forest.fits_append _ _ _ _).1 hL
    obtain ⟨l₁', l₂', rfl, h₁', -⟩ := (Forest.fits_append _ _ _ _).1 hL'
    have hlen := Forest.len_of_fits _ _ _ h₁
    have e : l₁'.len = l₁.len := (Forest.len_of_fits _ _ _ h₁').trans hlen.symm
    simp only [Tree.cut, treeRec]
    rw [← hlen, Labels.splitAt_append, ← e, Labels.splitAt_append, e, Labels.splitAt_append]
  out_rec := by
    rintro ⟨a, L⟩ ⟨ha, hL⟩ ⟨a', L'⟩ ⟨-, hL'⟩ he
    change a = a' at he
    subst he
    obtain ⟨l₁, l₂, rfl, h₁, -⟩ := (Forest.fits_append _ _ _ _).1 hL
    obtain ⟨l₁', l₂', rfl, h₁', -⟩ := (Forest.fits_append _ _ _ _).1 hL'
    have hlen := Forest.len_of_fits _ _ _ h₁
    have e : l₁'.len = l₁.len := (Forest.len_of_fits _ _ _ h₁').trans hlen.symm
    simp only [Tree.cut, treeRec]
    rw [← hlen, Labels.splitAt_append, ← e, Labels.splitAt_append, e, Labels.splitAt_append]

/-- `Tree.amalg_cut`, through the common construction. -/
theorem tree_amalg_via_recomb (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  (treeRecomb vals F G).amalg

/-- `Tree.cut_image` is the independent-side fibre product. -/
theorem tree_cut_image_pairImg (vals : List α) (F G : Forest α) :
    pairImg (Tree.cut ⟨vals, F.append G⟩ F.len) =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y}
        (fun x y => (Tree.cut ⟨vals, F.append G⟩ F.len).ι x = (Tree.cut ⟨vals, F.append G⟩ F.len).κ y) :=
  Tree.cut_image vals F G

/-- **What `Tree.cut_image` supplies beyond amalgamation**: the two identifications. -/
theorem tree_identifications (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) ∧
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | (⟨vals, F⟩ : Tree α).Fits x ∧ ∃ y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y}, x.1 = y.1} ∧
    (Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {y | (⟨vals, G⟩ : Tree α).Fits y ∧ ∃ x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x}, x.1 = y.1} :=
  (pairImg_eq_join_iff _ _ _).1 (tree_cut_image_pairImg vals F G)

/-- The tree's projected-side fibre product (the form `Open.Cut.fibre_product` has). -/
theorem tree_fibre_product_proj (vals : List α) (F G : Forest α) :
    pairImg (Tree.cut ⟨vals, F.append G⟩ F.len) =
      join ((Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s})
        ((Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s})
        (fun x y => x.1 = y.1) :=
  (pairImg_eq_join_proj_iff _).2 (Tree.amalg_cut vals F G)

end Tree

/-! ## Presentation instance -/

section Pres
open Form.Pres.Open
variable {R : Form.Pres} (C : Cut R)

/-- **Sealed cuts with a naming discipline carry a recombination** (`Cut.recomb`). -/
def presRecomb (nm : ℕ → Side) : Recomb (C.pre nm) where
  mix := C.recomb
  mem := by
    rintro G₁ ⟨hG₁, h₁⟩ G₂ ⟨hG₂, h₂⟩ he
    have hf : C.faceOf G₁ = C.faceOf G₂ := by
      have := he; simp only [Cut.pre, Cut.face_ins, Cut.face_out] at this; exact this
    exact ⟨C.recomb_completes hG₁ hG₂ h₁ h₂ hf, C.recomb_disc h₁ h₂⟩
  ins_rec := by
    rintro G₁ ⟨hG₁, h₁⟩ G₂ ⟨hG₂, h₂⟩ he
    have hf : C.faceOf G₁ = C.faceOf G₂ := by
      have := he; simp only [Cut.pre, Cut.face_ins, Cut.face_out] at this; exact this
    exact C.ins_recomb hG₁ hG₂ h₁ h₂ hf
  out_rec := by
    rintro G₁ ⟨hG₁, h₁⟩ G₂ ⟨hG₂, h₂⟩ he
    have hf : C.faceOf G₁ = C.faceOf G₂ := by
      have := he; simp only [Cut.pre, Cut.face_ins, Cut.face_out] at this; exact this
    exact C.out_recomb hG₁ hG₂ h₁ h₂ hf

/-- `Open.Cut.fibre_product`, re-derived through the common construction. -/
theorem pres_fibre_product_via_recomb (nm : ℕ → Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) :=
  (pairImg_eq_join_proj_iff (C.pre nm)).2 (presRecomb C nm).amalg

/-- **`Open.Cut.fibre_product` says exactly `Open.Cut.amalg`**: projected sides add nothing. -/
theorem pres_fibre_product_iff_amalg (nm : ℕ → Side) :
    ((fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y)) ↔
    Amalg (C.pre nm) :=
  pairImg_eq_join_proj_iff (C.pre nm)

/-- The release theorem and the re-derivation have the same statement. -/
example (nm : ℕ → Side) := (C.fibre_product nm).trans (pres_fibre_product_via_recomb C nm).symm

end Pres

end CE22
