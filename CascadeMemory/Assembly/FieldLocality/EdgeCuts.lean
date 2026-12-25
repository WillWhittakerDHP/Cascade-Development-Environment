import CascadeMemory.Assembly.FieldLocality.Reroot

/-!
# Cuts at an arbitrary edge

Any edge cuts the family of a tree into the part below it and the rest, seen from the upper node, and the family is
their join over the compatibility of the edge (`image_edge`).  If the compatibility is equality of an interface value,
the family amalgamates over that value (`amalg_edge`).  In a tree of relations every edge is of this kind: the
interface value is the restriction of the tuples to the shared coordinates (`RelTree.image_edge`), with or without
running intersection.
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.EdgeCuts
open Cascade.Assembly Cascade.TreeFamily Cascade.Assembly.Reroot

variable {α I : Type}

/-- The labelled subtree at the `i`-th child of the node at `q`, and the rest of the assignment seen from that node. -/
def edgeAsg (q : List ℕ) (i : ℕ) (s : α × Labels α) : Option (α × Labels α) × α × Labels α :=
  ((rerootAsg q s).2.nth i, (rerootAsg q s).1, (rerootAsg q s).2.erase i)

theorem image_edge (T : Tree α) {w u : Tree α} {q : List ℕ} {i : ℕ} {c : α → α → Bool} (hq : T.sub q = some w)
    (hi : w.kids.nth i = some (c, u)) :
    edgeAsg q i '' {s | T.Fits s} = assembleThen some id {x | u.Fits x}
      {y | (⟨w.vals, (T.reroot q).kids.erase i⟩ : Tree α).Fits y} (fun x y => c y.1 x.1 = true) := by
  have hR : (T.reroot q).kids.nth i = some (c, u) := by
    cases q with
    | nil => cases hq; exact hi
    | cons j p =>
      obtain ⟨c', t', h⟩ := Tree.reroot_kids _ T w (List.cons_ne_nil j p) hq
      rw [h, Forest.nth_append_lt _ _ _ (Forest.lt_len_of_nth _ _ hi), hi]
  rw [show edgeAsg q i = (fun s : α × Labels α => (s.2.nth i, s.1, s.2.erase i)) ∘ rerootAsg q from rfl,
    Set.image_comp, image_rerootAsg T (by simp [hq]), ← Tree.reroot_vals q T w hq]
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, l⟩, ⟨ha, hl⟩, rfl⟩
    obtain ⟨b, kb, hn, hc, hb, he⟩ := Forest.fits_nth _ i c u a l hR hl
    exact ⟨((b, kb), (a, l.erase i)), ⟨hb, ⟨ha, he⟩, hc⟩, Prod.ext hn.symm rfl⟩
  · rintro _ ⟨⟨⟨b, kb⟩, a, l⟩, ⟨hb, ⟨ha, hl⟩, hc⟩, rfl⟩
    obtain ⟨h, hn⟩ := Forest.fits_insert _ i c u a l b kb hR hl hc hb
    exact ⟨(a, l.insert i b kb), ⟨ha, h⟩, Prod.ext hn (Prod.ext rfl (labels_erase_insert l i b kb hn))⟩

/-- The cut at an edge whose compatibility is equality of an interface value. -/
def edgeSurgery (T : Tree α) {w u : Tree α} {q : List ℕ} {i : ℕ} {c : α → α → Bool} (hq : T.sub q = some w)
    (hi : w.kids.nth i = some (c, u)) (ι κ : α → I) (hc : ∀ a b, c a b = true ↔ ι b = κ a) :
    PreSurgery {s | T.Fits s} (Option (α × Labels α)) (α × Labels α) (Option I) where
  ins s := (edgeAsg q i s).1
  out s := (edgeAsg q i s).2
  ι x := x.map (ι ·.1)
  κ y := some (κ y.1)
  compat s hs := by
    obtain ⟨⟨x, y⟩, ⟨-, -, h⟩, e⟩ := (image_edge T hq hi).subset ⟨s, hs, rfl⟩
    rw [← e]
    exact congrArg some ((hc _ _).1 h)

theorem amalg_edge (T : Tree α) {w u : Tree α} {q : List ℕ} {i : ℕ} {c : α → α → Bool} (hq : T.sub q = some w)
    (hi : w.kids.nth i = some (c, u)) {ι κ : α → I} (hc : ∀ a b, c a b = true ↔ ι b = κ a) :
    Amalg (edgeSurgery T hq hi ι κ hc) := by
  intro s hs s' hs' he
  have h := image_edge T hq hi
  obtain ⟨⟨x, y⟩, ⟨hx, -, -⟩, e⟩ := h.subset ⟨s, hs, rfl⟩
  obtain ⟨⟨x', y'⟩, ⟨-, hy, -⟩, e'⟩ := h.subset ⟨s', hs', rfl⟩
  simp only [edgeSurgery, ← e, ← e'] at he ⊢
  obtain ⟨s'', h1, h2⟩ := h.superset ⟨(x, y'), ⟨hx, hy, (hc _ _).2 (Option.some.inj he)⟩, rfl⟩
  exact ⟨s'', h1, by rw [h2]; rfl, by rw [h2]; rfl⟩

open JoinTree in
theorem RelTree.image_edge {K V : Type} [DecidableEq K] [DecidableEq V] (T : RelTree K V) {W U : RelTree K V}
    {q : List ℕ} {i : ℕ} (hq : T.sub q = some W) (hi : W.kids.nth i = some U) :
    edgeAsg q i '' {s | T.toTree.Fits s} = assembleThen some id {x | U.toTree.Fits x}
      {y | (⟨W.R, (T.toTree.reroot q).kids.erase i⟩ : Tree (K → V)).Fits y}
      (fun x y => Set.domRestrict {k | k ∈ W.S ∧ k ∈ U.S} x.1 = Set.domRestrict {k | k ∈ W.S ∧ k ∈ U.S} y.1) := by
  have h := EdgeCuts.image_edge T.toTree (w := W.toTree) (by rw [RelTree.sub_toTree, hq]; rfl)
    (show (W.kids.toForest W.S).nth i = some (shared W.S U.S, U.toTree) by rw [RelForest.nth_toForest, hi]; rfl)
  refine h.trans (congrArg _ (funext₂ fun x y => propext ?_))
  rw [shared_iff, eq_comm]
  exact ⟨fun h => funext fun k => h k k.2.1 k.2.2, fun h k h1 h2 => congrFun h ⟨k, h1, h2⟩⟩

end Cascade.Assembly.FieldLocality.EdgeCuts
