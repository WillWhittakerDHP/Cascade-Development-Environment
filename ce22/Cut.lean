import Cascade.Assembly.JoinTree
import Form.OpenGlue

/-!
# CE-22 — joins at a cut: what each of three results says, and why P2 fails

* `image_eq_join_iff` — re-proof, against release 1.0.1, of the characterization recorded
  (experimentally) in memory card h2m89gmt: for any `PreSurgery` and any side sets,
  the image is the join over interface equality iff `Amalg` and two identifications.
* `image_eq_join_proj` — with the side sets taken to be the projections, `Amalg` alone suffices;
  `Form.Pres.Open.Cut.fibre_product` is this instance (`fibre_product_via`).
* `P2Statement`, `p2_false` — the proposal P2 as stated, and a counterexample.
* `tree_ins_ident`, `tree_out_ident`, `cut_image_via` — `Tree.cut_image` recovered from
  `Tree.amalg_cut` *plus* the two identifications, which are proved from `Forest.fits_append`,
  not from amalgamation.
* `edge_compat_not_eqRep` — an edge compatibility need not be an interface equality.
-/

namespace CE22
open Cascade.Assembly

section Abstract
variable {M X Y I : Type}

/-- **The image of a cut is the join of two side sets over interface equality iff the cut
amalgamates and the realized halves are exactly the side-feasible halves the other side admits.** -/
theorem image_eq_join_iff {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧
        S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y} := by
  constructor
  · intro h
    have mem : ∀ x y, (x, y) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
        ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y := by
      intro x y
      rw [← h]
      simp only [Set.mem_image, Prod.mk.injEq]
    have real : ∀ m ∈ Γ, S.ins m ∈ Γ₁ ∧ S.out m ∈ Γ₂ := by
      intro m hm
      have := (mem (S.ins m) (S.out m)).2 ⟨m, hm, rfl, rfl⟩
      exact ⟨this.1, this.2.1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro m hm m' hm' he
      exact (mem _ _).1 ⟨(real m hm).1, (real m' hm').2, he⟩
    · ext x
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(real m hm).1, S.out m, (real m hm).2, S.compat m hm⟩
      · rintro ⟨hx, y, hy, he⟩
        obtain ⟨m, hm, e1, -⟩ := (mem x y).1 ⟨hx, hy, he⟩
        exact ⟨m, hm, e1⟩
    · ext y
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(real m hm).2, S.ins m, (real m hm).1, S.compat m hm⟩
      · rintro ⟨hy, x, hx, he⟩
        obtain ⟨m, hm, -, e2⟩ := (mem x y).1 ⟨hx, hy, he⟩
        exact ⟨m, hm, e2⟩
  · rintro ⟨hA, hi, ho⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hx : S.ins m ∈ S.ins '' Γ := ⟨m, hm, rfl⟩
      have hy : S.out m ∈ S.out '' Γ := ⟨m, hm, rfl⟩
      rw [hi] at hx
      rw [ho] at hy
      exact ⟨hx.1, hy.1, S.compat m hm⟩
    · rintro ⟨hx, hy, he⟩
      have hx' : x ∈ S.ins '' Γ := by rw [hi]; exact ⟨hx, y, hy, he⟩
      have hy' : y ∈ S.out '' Γ := by rw [ho]; exact ⟨hy, x, hx, he⟩
      obtain ⟨m, hm, rfl⟩ := hx'
      obtain ⟨m', hm', rfl⟩ := hy'
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by show (S.ins m'', S.out m'') = _; rw [e1, e2]⟩

/-- **Projection side sets: amalgamation alone gives the fibre product.**  The two
identifications hold automatically when the side sets are the projections. -/
theorem image_eq_join_proj {Γ : Set M} (S : PreSurgery Γ X Y I) (hA : Amalg S) :
    (fun m => (S.ins m, S.out m)) '' Γ =
      join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by
  refine (image_eq_join_iff S _ _).2 ⟨hA, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨hx, -⟩; exact hx
  · ext y
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, S.ins m, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨hy, -⟩; exact hy

/-- **Proposal P2, as stated**: amalgamation, side sets containing the realized halves, and equal
interface values of the side sets would make the image the join of the side sets. -/
def P2Statement : Prop :=
  ∀ (M X Y I : Type) (Γ : Set M) (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y),
    Amalg S → S.ins '' Γ ⊆ Γ₁ → S.out '' Γ ⊆ Γ₂ → S.ι '' Γ₁ = S.κ '' Γ₂ →
      (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)

/-- The counterexample's cut: one situation `false`, inside readout the identity on `Bool`,
trivial outside and trivial interface. -/
def ceS : PreSurgery ({false} : Set Bool) Bool Unit Unit :=
  ⟨id, fun _ => (), fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem ceS_amalg : Amalg ceS := by
  intro m hm _ _ _
  exact ⟨m, hm, rfl, rfl⟩

/-- **P2 is false.**  With Γ = {false}, Γ₁ = all of `Bool`, Γ₂ = all of `Unit`, every hypothesis
holds, but `(true, ())` is in the join and is not realized. -/
theorem p2_false : ¬ P2Statement := by
  intro h
  have key := h Bool Bool Unit Unit {false} ceS Set.univ Set.univ ceS_amalg
    (Set.subset_univ _) (Set.subset_univ _)
    (by
      ext v
      constructor
      · rintro -; exact ⟨(), trivial, Subsingleton.elim _ _⟩
      · rintro -; exact ⟨true, trivial, Subsingleton.elim _ _⟩)
  have hm : ((true, ()) : Bool × Unit) ∈ join (Set.univ : Set Bool) (Set.univ : Set Unit)
      (fun x y => ceS.ι x = ceS.κ y) := ⟨trivial, trivial, rfl⟩
  rw [← key] at hm
  obtain ⟨m, hm, he⟩ := hm
  have hm' : m = false := hm
  subst hm'
  simp [ceS] at he

end Abstract

/-! ## The release's sealed-cut fibre product is the projection instance -/

/-- `Form.Pres.Open.Cut.fibre_product`, re-derived from `image_eq_join_proj` and the release's
`Form.Pres.Open.Cut.amalg`. -/
theorem fibre_product_via {R : Form.Pres} (C : Form.Pres.Open.Cut R) (nm : ℕ → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) :=
  image_eq_join_proj (C.pre nm) (C.amalg nm)

/-! ## Root cuts of tree families: the identifications are `fits_append` -/

section Tree
open Cascade.TreeFamily
variable {α : Type}

/-- **Inside identification at a root cut**: the realized inside halves are exactly the fits of the
first block that some fit of the second block matches at the root value. -/
theorem tree_ins_ident (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x} ∧
        ∃ y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y},
          (Tree.cut ⟨vals, F.append G⟩ F.len).ι x = (Tree.cut ⟨vals, F.append G⟩ F.len).κ y} := by
  ext ⟨a, l₁⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Tree.cut, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, rfl, rfl⟩
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₁⟩, (a', (L.splitAt F.len).2), ⟨ha, h₂⟩, rfl⟩
  · rintro ⟨⟨ha, h₁⟩, ⟨b, l₂⟩, ⟨-, h₂⟩, he⟩
    have he' : a = b := he
    subst he'
    refine ⟨(a, l₁.append l₂), ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, rfl, ?_⟩
    rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]

/-- **Outside identification at a root cut.** -/
theorem tree_out_ident (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {y | y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y} ∧
        ∃ x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x},
          (Tree.cut ⟨vals, F.append G⟩ F.len).ι x = (Tree.cut ⟨vals, F.append G⟩ F.len).κ y} := by
  ext ⟨b, l₂⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Tree.cut, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, rfl, rfl⟩
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₂⟩, (a', (L.splitAt F.len).1), ⟨ha, h₁⟩, rfl⟩
  · rintro ⟨⟨hb, h₂⟩, ⟨a, l₁⟩, ⟨-, h₁⟩, he⟩
    have he' : a = b := he
    subst he'
    refine ⟨(a, l₁.append l₂), ⟨hb, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, rfl, ?_⟩
    rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]

/-- **`Tree.cut_image`, recovered from `Tree.amalg_cut` and the two identifications** (through the
corrected transfer `image_eq_join_iff`).  The identifications carry the content of `fits_append`;
amalgamation alone does not give them. -/
theorem cut_image_via (vals : List α) (F G : Forest α) :
    (fun s => ((Tree.cut ⟨vals, F.append G⟩ F.len).ins s, (Tree.cut ⟨vals, F.append G⟩ F.len).out s)) ''
        {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y}
        (fun x y => (Tree.cut ⟨vals, F.append G⟩ F.len).ι x = (Tree.cut ⟨vals, F.append G⟩ F.len).κ y) :=
  (image_eq_join_iff _ _ _).2 ⟨Tree.amalg_cut vals F G, tree_ins_ident vals F G, tree_out_ident vals F G⟩

/-- The interface-equality form above is literally the release's `x.1 = y.1`. -/
example (vals : List α) (F G : Forest α) :
    (fun s => ((Tree.cut ⟨vals, F.append G⟩ F.len).ins s, (Tree.cut ⟨vals, F.append G⟩ F.len).out s)) ''
        {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} (fun x y => x.1 = y.1) :=
  cut_image_via vals F G

end Tree

/-! ## Edge cuts: a join over a relation, not over an interface value -/

/-- `≤` on `Bool` is not difunctional, so (by `eqRep_iff_difunctional`) no single-valued interface
readouts represent it.  As an edge compatibility `c` in `Tree.fits_edge_join`, it makes the edge
join a join over a relation that is not interface equality. -/
theorem edge_compat_not_eqRep : ¬ EqRep (fun x y : Bool => x ≤ y) := by
  rw [eqRep_iff_difunctional]
  intro h
  have := h true false true false (by decide) (by decide) (by decide)
  exact absurd this (by decide)

end CE22
