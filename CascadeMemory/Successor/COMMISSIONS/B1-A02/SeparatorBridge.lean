import Cascade.Assembly.JoinTree

/-!
# B1-A02 — the §5.4 separator theorem and §10.3 field locality share one premise: `Tree.cut_image`

RR-14 recorded that Book I identifies the separator theorem of §5.4 (`Tree.separator`) with the
field locality of tree cuts (`Tree.fieldEq_cut`) only in prose.  critic-1 (B1-A02) showed the
separator cannot be routed through `Amalg`/`FieldEq` (they hold vacuously on the empty family and
do not identify the sides with the subtree families); what both rest on is the fibre-product
theorem `Tree.cut_image`.  This file makes that common source explicit.

* `iface_of_join`: for any family whose image under two readouts is a compatible join over an
  interface, the interface values the family realizes are exactly the values realized on both
  sides.  (The abstract separator.)
* `amalg_of_image_join`: the same premise gives amalgamation.
* `feasible_append_of_cut_image`: the feasible root values of a tree whose subtrees are `F ++ G`
  are the values feasible for `F` and feasible for `G`; the root projection of `Tree.cut_image`.
* `feasible_single`: one edge, by unfolding (`Tree.fits_edge_join`).
* `separator_via_cut`, `separator_via_cut_eq`: `Tree.separator` re-derived from `Tree.cut_image`,
  `Tree.fits_edge_join` and `Tree.mem_feasible`, peeling subtrees one at a time.
* `fieldEq_cut_via_image`: `Tree.fieldEq_cut` re-derived from `Tree.cut_image` through
  `amalg_of_image_join`; `separator_and_fieldEq_of_cut_image` puts the two consequences side by side.
-/

namespace B1A02.SeparatorBridge
open Cascade.TreeFamily Cascade.Assembly

variable {α : Type}

/-- **The abstract separator.**  If the family's image under the two readouts is the compatible join
of `Γ₁` and `Γ₂` over the interface, the interface values the family realizes are those realized on
both sides. -/
theorem iface_of_join {M X Y I : Type} {Γ : Set M} (ins : M → X) (out : M → Y) (ι : X → I)
    (κ : Y → I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ (fun x y => ι x = κ y)) (v : I) :
    v ∈ (fun m => ι (ins m)) '' Γ ↔ v ∈ ι '' Γ₁ ∧ v ∈ κ '' Γ₂ := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hj : (ins m, out m) ∈ join Γ₁ Γ₂ (fun x y => ι x = κ y) := h ▸ ⟨m, hm, rfl⟩
    exact ⟨⟨ins m, hj.1, rfl⟩, ⟨out m, hj.2.1, hj.2.2.symm⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hy'⟩⟩
    have hj : (x, y) ∈ join Γ₁ Γ₂ (fun x y => ι x = κ y) := ⟨hx, hy, hy'.symm⟩
    rw [← h] at hj
    obtain ⟨m, hm, he⟩ := hj
    refine ⟨m, hm, ?_⟩
    simp only [Prod.mk.injEq] at he
    simp only [he.1]

/-- **The same premise gives amalgamation**: if the image of the family under the two parts is a
compatible join over the interface, the parts amalgamate. -/
theorem amalg_of_image_join {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I)
    (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) :
    Amalg S := by
  intro m hm m' hm' he
  have h1 : (S.ins m, S.out m) ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := h ▸ ⟨m, hm, rfl⟩
  have h2 : (S.ins m', S.out m') ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := h ▸ ⟨m', hm', rfl⟩
  have h3 : (S.ins m, S.out m') ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := ⟨h1.1, h2.2.1, he⟩
  rw [← h] at h3
  obtain ⟨m'', hm'', he''⟩ := h3
  simp only [Prod.mk.injEq] at he''
  exact ⟨m'', hm'', he''.1, he''.2⟩

/-- **Root projection of the cut theorem.**  Feasible root values of `⟨vals, F ++ G⟩` are the values
feasible for `⟨vals, F⟩` and for `⟨vals, G⟩`.  Proved from `Tree.cut_image`. -/
theorem feasible_append_of_cut_image (vals : List α) (F G : Forest α) (a : α) :
    a ∈ (⟨vals, F.append G⟩ : Tree α).feasible ↔
      a ∈ (⟨vals, F⟩ : Tree α).feasible ∧ a ∈ (⟨vals, G⟩ : Tree α).feasible := by
  have hc := Tree.cut_image vals F G
  have key := iface_of_join (Γ := {s | (⟨vals, F.append G⟩ : Tree α).Fits s})
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins (Tree.cut ⟨vals, F.append G⟩ F.len).out
    Prod.fst Prod.fst _ _ hc a
  have e0 : ∀ (T : Tree α), a ∈ T.feasible ↔ a ∈ Prod.fst '' {s | T.Fits s} := by
    intro T
    rw [Tree.mem_feasible]
    constructor
    · rintro ⟨l, hl⟩; exact ⟨(a, l), hl, rfl⟩
    · rintro ⟨⟨a', l⟩, hl, rfl⟩; exact ⟨l, hl⟩
  rw [e0, e0, e0, ← key]
  rfl

/-- **One edge** (unfolding, via `Tree.fits_edge_join`): a root value is feasible for a root with a
single subtree iff it is a local value compatible with some feasible value of the subtree. -/
theorem feasible_single (vals : List α) (c : α → α → Bool) (v : List α) (k : Forest α) (a : α) :
    a ∈ (⟨vals, .cons c v k .nil⟩ : Tree α).feasible ↔
      a ∈ vals ∧ ∃ b ∈ (⟨v, k⟩ : Tree α).feasible, c a b = true := by
  rw [Tree.mem_feasible]
  constructor
  · rintro ⟨L, hL⟩
    cases L with
    | nil => exact hL.2.elim
    | cons b kb rb =>
      obtain ⟨h1, h2, h3⟩ := (Tree.fits_edge_join vals c ⟨v, k⟩ .nil a b kb rb).1 hL
      exact ⟨h2.1, b, (Tree.mem_feasible _ b).2 ⟨kb, h1⟩, h3⟩
  · rintro ⟨ha, b, hb, hcab⟩
    obtain ⟨kb, hkb⟩ := (Tree.mem_feasible _ b).1 hb
    exact ⟨.cons b kb .nil, (Tree.fits_edge_join vals c ⟨v, k⟩ .nil a b kb .nil).2
      ⟨hkb, ⟨ha, trivial⟩, hcab⟩⟩

/-- **The separator theorem, re-derived from the cut fibre product**: peel the root's subtrees one
at a time with `feasible_append_of_cut_image`, close each with `feasible_single`. -/
theorem separator_via_cut : ∀ (vals : List α) (F : Forest α) (a : α),
    a ∈ (⟨vals, F⟩ : Tree α).feasible ↔
      a ∈ vals ∧ ∀ e ∈ F.trees, ∃ b ∈ e.2.feasible, e.1 a b = true
  | vals, .nil, a => by
    rw [Tree.mem_feasible]
    constructor
    · rintro ⟨_, h, -⟩; exact ⟨h, by simp [Forest.trees]⟩
    · rintro ⟨h, -⟩; exact ⟨.nil, h, trivial⟩
  | vals, .cons c v k r, a => by
    have h := feasible_append_of_cut_image vals (.cons c v k .nil) r a
    rw [show (Forest.cons c v k Forest.nil).append r = Forest.cons c v k r from rfl] at h
    rw [h, feasible_single, separator_via_cut vals r a]
    simp only [Forest.trees, List.forall_mem_cons]
    tauto

/-- `separator_via_cut` in exactly the form of `Cascade.TreeFamily.Tree.separator`. -/
theorem separator_via_cut_eq (T : Tree α) (a : α) :
    a ∈ T.feasible ↔ a ∈ T.vals ∧ ∀ e ∈ T.kids.trees, ∃ b ∈ e.2.feasible, e.1 a b = true :=
  separator_via_cut T.vals T.kids a

/-- **Field locality at the root, re-derived from the cut fibre product** through
`amalg_of_image_join`. -/
theorem fieldEq_cut_via_image (vals : List α) (F G : Forest α) (i o : α × Labels α → Prop) :
    FieldEq (Tree.cut ⟨vals, F.append G⟩ F.len) i o :=
  (fieldEq_iff_amalg _).2 (amalg_of_image_join _ _ _ (Tree.cut_image vals F G)) i o

/-- **Both consequences of one premise.**  From `Tree.cut_image` at a root split: the root's
feasible values are the intersection of the two halves' (separator form), and the inside field
satisfies the field equation for every evidence (field locality form). -/
theorem separator_and_fieldEq_of_cut_image (vals : List α) (F G : Forest α) :
    (∀ a, a ∈ (⟨vals, F.append G⟩ : Tree α).feasible ↔
      a ∈ (⟨vals, F⟩ : Tree α).feasible ∧ a ∈ (⟨vals, G⟩ : Tree α).feasible) ∧
    (∀ i o, FieldEq (Tree.cut ⟨vals, F.append G⟩ F.len) i o) :=
  ⟨feasible_append_of_cut_image vals F G, fieldEq_cut_via_image vals F G⟩

end B1A02.SeparatorBridge
