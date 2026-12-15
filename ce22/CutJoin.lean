import Cascade.Assembly
import Cascade.Assembly.JoinTree
import Form.OpenGlue

/-!
# CE-22 — what the three "family = join of its sides" statements share, and where they part

Written for CE-22 (participant investigator-33) against build 1.0.1+lean4.36.0.

* §1 `fibre_product_of_amalg`: for any `PreSurgery`, amalgamation makes the image the join of its
  *projected* halves over interface equality. `Form.Pres.Open.Cut.fibre_product` is exactly this
  instance (`fibre_product_via_general`). It is `irect_iff` read through `Amalg ↔ IRect (image)`.
* §2 P2 as proposed is false (`P2_fails`): a one-element family that amalgamates, side sets that
  contain the realized halves and have the same interface values, and the image is not the join.
* §3 The correct transfer (`image_eq_join_iff_matched`): under `Amalg`, `compat` and containment,
  image = join Γ₁ Γ₂ iff every interface-matched pair of side elements consists of realized halves.
  `image_eq_join_of_pairs`: realizing matched *pairs* gives the join without `Amalg` at all.
* §4 `cut_image` re-derived from §3's pair form plus `Forest.fits_append` — not from `amalg_cut`.
  `amalg_cut` alone is too weak (§2), and P2's "same interface values" hypothesis is false for tree
  cuts in general (`tree_iface_differ`), so P2 could not reach `cut_image` even if it were true.
* §5 The edge join of `fits_edge_join` is over a compatibility *relation*; a concrete Bool
  compatibility is not equality of any interface maps (`edge_rel_not_eq_iface`).
-/

namespace CE22
open Cascade.Assembly

variable {M X Y I : Type}

/-! ## §0 The bare schema is empty -/

/-- **Every family of pairs is the join of its projections over some compatibility** (membership
itself). So "the family is the join of its two sides" says nothing until the compatibility is
restricted (interface equality) or the sides are given independently. -/
theorem join_trivial {X Y : Type} (Γ : Set (X × Y)) :
    Γ = join (Prod.fst '' Γ) (Prod.snd '' Γ) (fun x y => (x, y) ∈ Γ) := by
  ext ⟨x, y⟩
  constructor
  · intro h; exact ⟨⟨_, h, rfl⟩, ⟨_, h, rfl⟩, h⟩
  · rintro ⟨-, -, h⟩; exact h

/-! ## §1 Projected halves -/

/-- The image of a family under the two readouts of a presurgery. -/
def img {Γ : Set M} (S : PreSurgery Γ X Y I) : Set (X × Y) := (fun m => (S.ins m, S.out m)) '' Γ

/-- **Amalgamation gives the fibre product of the projected halves.** -/
theorem fibre_product_of_amalg {Γ : Set M} (S : PreSurgery Γ X Y I) (h : Amalg S) :
    img S = join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by
  ext ⟨x, y⟩
  simp only [img, Set.mem_image, join, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨m, hm, rfl, rfl⟩; exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
  · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    obtain ⟨m'', hm'', e1, e2⟩ := h m hm m' hm' he
    exact ⟨m'', hm'', e1, e2⟩

/-- The converse: the projected-halves join forces amalgamation. -/
theorem amalg_of_fibre_product {Γ : Set M} (S : PreSurgery Γ X Y I)
    (h : img S = join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y)) : Amalg S := by
  intro m hm m' hm' he
  have : (S.ins m, S.out m') ∈ img S := by rw [h]; exact ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
  obtain ⟨m'', hm'', e⟩ := this
  simp only [Prod.mk.injEq] at e
  exact ⟨m'', hm'', e.1, e.2⟩

/-- The same fact as an instance of the release's `irect_iff`. -/
theorem fibre_product_of_amalg' {Γ : Set M} (S : PreSurgery Γ X Y I) (h : Amalg S) :
    img S = join (Prod.fst '' img S) (Prod.snd '' img S) (fun x y => S.ι x = S.κ y) := by
  refine (irect_iff S.ι S.κ (img S)).1 ⟨?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; exact S.compat m hm
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    obtain ⟨m'', hm'', e1, e2⟩ := h m hm m' hm' he
    exact ⟨m'', hm'', by simp [e1, e2]⟩

/-- **The release's sealed-cut fibre product is the general one at `C.pre nm`.** -/
theorem fibre_product_via_general {R : Form.Pres} (C : Form.Pres.Open.Cut R) (nm : ℕ → Form.Pres.Open.Side) :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y) :=
  fibre_product_of_amalg (C.pre nm) (C.amalg nm)

/-! ## §2 The transfer as proposed (P2) fails -/

/-- P2 as stated: amalgamation, side sets containing the realized halves, with the same interface
values, force the image to be the join of the side sets. -/
def P2 : Prop :=
  ∀ (M X Y I : Type) (Γ : Set M) (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y),
    Amalg S → S.ins '' Γ ⊆ Γ₁ → S.out '' Γ ⊆ Γ₂ → S.ι '' Γ₁ = S.κ '' Γ₂ →
      img S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)

/-- A one-point family: both halves `false`, a one-point interface. -/
def pt : PreSurgery (Set.univ : Set Unit) Bool Bool Unit :=
  ⟨fun _ => false, fun _ => false, fun _ => (), fun _ => (), fun _ _ => rfl⟩

theorem pt_amalg : Amalg pt := fun m _ _ _ _ => ⟨m, trivial, rfl, rfl⟩

/-- **P2 is false**, on a nonempty family. -/
theorem P2_fails : ¬ P2 := by
  intro h
  have e := h Unit Bool Bool Unit Set.univ pt Set.univ {false} pt_amalg
    (Set.subset_univ _) (by rintro _ ⟨_, _, rfl⟩; rfl)
    (by ext u; simp [pt])
  have hm : (true, false) ∈ join (Set.univ : Set Bool) ({false} : Set Bool) (fun x y => pt.ι x = pt.κ y) :=
    ⟨trivial, rfl, rfl⟩
  rw [← e] at hm
  obtain ⟨_, _, hx⟩ := hm
  simp [pt] at hx

/-- P2 under the other reading of "same interface values" (each side set has the interface values
of the realized halves) fails on the same witness. -/
theorem P2_fails' : ¬ ∀ (M X Y I : Type) (Γ : Set M) (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y),
    Amalg S → S.ins '' Γ ⊆ Γ₁ → S.out '' Γ ⊆ Γ₂ →
      S.ι '' Γ₁ = S.ι '' (S.ins '' Γ) → S.κ '' Γ₂ = S.κ '' (S.out '' Γ) →
      img S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
  intro h
  have e := h Unit Bool Bool Unit Set.univ pt Set.univ {false} pt_amalg
    (Set.subset_univ _) (by rintro _ ⟨_, _, rfl⟩; rfl)
    (by ext u; simp [pt]) (by ext u; simp [pt])
  have hm : (true, false) ∈ join (Set.univ : Set Bool) ({false} : Set Bool) (fun x y => pt.ι x = pt.κ y) :=
    ⟨trivial, rfl, rfl⟩
  rw [← e] at hm
  obtain ⟨_, _, hx⟩ := hm
  simp [pt] at hx

/-! ## §3 The correct transfer -/

/-- **Exact transfer to independently given sides.** Under amalgamation and containment, the image
is the join of the side sets iff every interface-matched pair of side elements consists of realized
halves. -/
theorem image_eq_join_iff_matched {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (hA : Amalg S) (h₁ : S.ins '' Γ ⊆ Γ₁) (h₂ : S.out '' Γ ⊆ Γ₂) :
    img S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, S.ι x = S.κ y → x ∈ S.ins '' Γ ∧ y ∈ S.out '' Γ := by
  constructor
  · intro h x hx y hy he
    have : (x, y) ∈ img S := by rw [h]; exact ⟨hx, hy, he⟩
    obtain ⟨m, hm, e⟩ := this
    simp only [Prod.mk.injEq] at e
    exact ⟨⟨m, hm, e.1⟩, ⟨m, hm, e.2⟩⟩
  · intro hr
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, e⟩
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨h₁ ⟨m, hm, rfl⟩, h₂ ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨hx, hy, he⟩
      obtain ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩⟩ := hr x hx y hy he
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp [e1, e2]⟩

/-- **Pair realization suffices, without amalgamation.** -/
theorem image_eq_join_of_pairs {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h₁ : S.ins '' Γ ⊆ Γ₁) (h₂ : S.out '' Γ ⊆ Γ₂)
    (hp : ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, S.ι x = S.κ y → ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y) :
    img S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, hm, e⟩
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨h₁ ⟨m, hm, rfl⟩, h₂ ⟨m, hm, rfl⟩, S.compat m hm⟩
  · rintro ⟨hx, hy, he⟩
    obtain ⟨m, hm, e1, e2⟩ := hp x hx y hy he
    exact ⟨m, hm, by simp [e1, e2]⟩

/-- And conversely the join forces pair realization and amalgamation (so pair realization +
containment is exactly the join). -/
theorem amalg_of_image_eq_join {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h₁ : S.ins '' Γ ⊆ Γ₁) (h₂ : S.out '' Γ ⊆ Γ₂)
    (h : img S = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) : Amalg S := by
  intro m hm m' hm' he
  have : (S.ins m, S.out m') ∈ img S := by
    rw [h]; exact ⟨h₁ ⟨m, hm, rfl⟩, h₂ ⟨m', hm', rfl⟩, he⟩
  obtain ⟨m'', hm'', e⟩ := this
  simp only [Prod.mk.injEq] at e
  exact ⟨m'', hm'', e.1, e.2⟩

end CE22

/-! ## §4 Tree cuts -/

namespace CE22.Tree
open Cascade.Assembly Cascade.TreeFamily

variable {α : Type}

/-- **`cut_image` from pair realization (`fits_append`), not from `amalg_cut`.** -/
theorem cut_image' (vals : List α) (F G : Forest α) :
    CE22.img (Tree.cut ⟨vals, F.append G⟩ F.len) =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} (fun x y => x.1 = y.1) := by
  apply CE22.image_eq_join_of_pairs
  · rintro _ ⟨⟨a, L⟩, ⟨ha, hL⟩, rfl⟩
    exact ⟨ha, (Forest.fits_append_split hL).1⟩
  · rintro _ ⟨⟨a, L⟩, ⟨ha, hL⟩, rfl⟩
    exact ⟨ha, (Forest.fits_append_split hL).2.1⟩
  · rintro ⟨a, l₁⟩ ⟨ha, h₁⟩ ⟨b, l₂⟩ ⟨-, h₂⟩ (he : a = b)
    subst he
    have hlen := Forest.len_of_fits _ _ _ h₁
    refine ⟨(a, l₁.append l₂), ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, ?_, ?_⟩
    · simp only [Tree.cut]; rw [← hlen, Labels.splitAt_append]
    · simp only [Tree.cut]; rw [← hlen, Labels.splitAt_append]

/-- The release's `cut_image` and this one are the same statement. -/
example (vals : List α) (F G : Forest α) :
    CE22.img (Tree.cut ⟨vals, F.append G⟩ F.len) =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} (fun x y => x.1 = y.1) :=
  Tree.cut_image vals F G

/-- **The edge join is a root node cut after moving the parent value inside.** The first-child edge
of `fits_edge_join` becomes the release's root cut at `n = 1` of the same tree, over equality of the
root value, once the inside side is the one-child tree `⟨vals, [c, t]⟩`; the compatibility `c` is
then inside that side family. -/
theorem edge_as_node_cut (vals : List α) (c : α → α → Bool) (t : Tree α) (rest : Forest α)
    (p a : α) (ka ra : Labels α) :
    (⟨vals, .cons c t.vals t.kids rest⟩ : Tree α).Fits (p, .cons a ka ra) ↔
      ((p, Labels.cons a ka .nil), (p, ra)) ∈
        join {x | (⟨vals, .cons c t.vals t.kids .nil⟩ : Tree α).Fits x} {y | (⟨vals, rest⟩ : Tree α).Fits y}
          (fun x y => x.1 = y.1) := by
  simp only [Tree.Fits, Forest.Fits, join, Set.mem_ofPred_eq]
  tauto

/-- A one-child tree whose child forces the root to be `true`. -/
def G1 : Forest Bool := .cons (fun p _ => p) [true] .nil .nil

/-- **P2's "same interface values" hypothesis fails at a tree cut where `cut_image` holds.**
Root values [false, true]; inside side no subtrees (root values {false, true}); outside side one
child forcing `true` (root values {true}). -/
theorem tree_iface_differ :
    (Prod.fst '' {x | (⟨[false, true], Forest.nil⟩ : Tree Bool).Fits x}) ≠
      (Prod.fst '' {y | (⟨[false, true], G1⟩ : Tree Bool).Fits y}) := by
  intro h
  have hf : false ∈ Prod.fst '' {x | (⟨[false, true], Forest.nil⟩ : Tree Bool).Fits x} :=
    ⟨(false, .nil), ⟨by simp, trivial⟩, rfl⟩
  rw [h] at hf
  obtain ⟨⟨a, L⟩, ⟨_, hL⟩, rfl⟩ := hf
  cases L with
  | nil => exact hL
  | cons b kb rb => exact absurd hL.2.1 (by simp)

end CE22.Tree

/-! ## §5 Edge joins are over relations -/

namespace CE22

/-- **The compatibility `c p a = !p || a` is not equality of any interface maps** (it is not
difunctional), so an edge join over it is not a fibre product over one interface value. -/
theorem edge_rel_not_eq_iface :
    ¬ ∃ (I : Type) (ι κ : Bool → I), ∀ p a : Bool, ((!p || a) = true ↔ κ p = ι a) := by
  rintro ⟨I, ι, κ, h⟩
  have h1 : κ false = ι true := (h false true).1 rfl
  have h2 : κ false = ι false := (h false false).1 rfl
  have h3 : κ true = ι true := (h true true).1 rfl
  have h4 : ¬ κ true = ι false := fun e => by simpa using (h true false).2 e
  exact h4 (h3.trans (h1.symm.trans h2))

end CE22
