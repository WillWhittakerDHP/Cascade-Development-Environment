import CascadeMemory.Assembly.FieldLocality.Reroot

/-!
# Cuts at a shared value, in the original orientation

Placing a copy of the value that the compatibility reads on the other side turns a join over any compatibility into a
join over equality of that value (`image_duplicate_join`).  For a tree, cutting at a node and leaving the node as a leaf
of the rest gives both sides in the tree's own orientation, and its family is their join over the value at the node
(`image_subtree_prune`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.PrunedTree
open Cascade.Assembly Cascade.TreeFamily Cascade.Assembly.Reroot

theorem image_duplicate_join {X Y I : Type} (Γ₁ : Set X) (Γ₂ : Set Y) (κ : Y → I) (K : X → I → Prop) :
    (fun z : X × Y => ((κ z.2, z.1), z.2)) '' join Γ₁ Γ₂ (fun x y => K x (κ y)) =
      join {p : I × X | p.2 ∈ Γ₁ ∧ K p.2 p.1} Γ₂ (fun p y => p.1 = κ y) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨hx, hy, hk⟩, rfl⟩
    exact ⟨⟨hx, hk⟩, hy, rfl⟩
  · rintro ⟨⟨_, x⟩, y⟩ ⟨⟨hx, hk⟩, hy, e⟩
    obtain rfl : _ = κ y := e
    exact ⟨(x, y), ⟨hx, hy, hk⟩, rfl⟩

variable {α : Type}

/-- The forest with the subtrees of the node at the path `i :: p` removed. -/
def pruneForest : Forest α → ℕ → List ℕ → Forest α
  | .nil, _, _ => .nil
  | .cons c v _ r, 0, [] => .cons c v .nil r
  | .cons c v k r, 0, j :: p => .cons c v (pruneForest k j p) r
  | .cons c v k r, i + 1, p => .cons c v k (pruneForest r i p)

/-- The tree with the subtrees of the node at a path removed, the node itself kept as a leaf. -/
def prune (T : Tree α) : List ℕ → Tree α
  | [] => ⟨T.vals, .nil⟩
  | i :: p => ⟨T.vals, pruneForest T.kids i p⟩

/-- The labels with those below the node at the path `i :: p` removed. -/
def pruneLabels : Labels α → ℕ → List ℕ → Labels α
  | .nil, _, _ => .nil
  | .cons a _ r, 0, [] => .cons a .nil r
  | .cons a k r, 0, j :: p => .cons a (pruneLabels k j p) r
  | .cons a k r, i + 1, p => .cons a k (pruneLabels r i p)

/-- The assignment with the values below the node at a path removed. -/
def pruneAsg (s : α × Labels α) : List ℕ → α × Labels α
  | [] => (s.1, .nil)
  | i :: p => (s.1, pruneLabels s.2 i p)

theorem fits_prune : ∀ (F : Forest α) (i : ℕ) (p : List ℕ) (v : List α) (u : Tree α) (a : α) (l : Labels α),
    (⟨v, F⟩ : Tree α).sub (i :: p) = some u → F.Fits a l →
      ∃ x, asgAt (a, l) (i :: p) = some x ∧ u.Fits x ∧ (pruneForest F i p).Fits a (pruneLabels l i p) ∧
        valAt (a, pruneLabels l i p) (i :: p) = some x.1
  | .nil, _, _, _, _, _, _, h, _ => by simp [Tree.sub, Forest.nth] at h
  | .cons _ _ _ _, _, _, _, _, _, .nil, _, hl => hl.elim
  | .cons c w k r, 0, [], v, u, a, .cons b kb lr, h, ⟨hb, hc, hk, hr⟩ => by
    obtain rfl : ⟨w, k⟩ = u := Option.some.inj h
    exact ⟨(b, kb), rfl, ⟨hb, hk⟩, ⟨hb, hc, trivial, hr⟩, rfl⟩
  | .cons c w k r, 0, j :: p, v, u, a, .cons b kb lr, h, ⟨hb, hc, hk, hr⟩ => by
    obtain ⟨x, h₁, h₂, h₃, h₄⟩ := fits_prune k j p w u b kb h hk
    exact ⟨x, h₁, h₂, ⟨hb, hc, h₃, hr⟩, h₄⟩
  | .cons c w k r, i + 1, p, v, u, a, .cons b kb lr, h, ⟨hb, hc, hk, hr⟩ => by
    obtain ⟨x, h₁, h₂, h₃, h₄⟩ := fits_prune r i p v u a lr h hr
    refine ⟨x, h₁, h₂, ?_, ?_⟩
    · cases p <;> exact ⟨hb, hc, hk, h₃⟩
    · cases p <;> exact h₄

theorem exists_fits_of_prune : ∀ (F : Forest α) (i : ℕ) (p : List ℕ) (v : List α) (u : Tree α) (a : α)
    (l : Labels α) (x : α × Labels α), (⟨v, F⟩ : Tree α).sub (i :: p) = some u → u.Fits x →
      (pruneForest F i p).Fits a l → valAt (a, l) (i :: p) = some x.1 →
      ∃ l', F.Fits a l' ∧ asgAt (a, l') (i :: p) = some x ∧ pruneLabels l' i p = l
  | .nil, _, _, _, _, _, _, _, h, _, _, _ => by simp [Tree.sub, Forest.nth] at h
  | .cons _ _ _ _, i, p, _, _, _, .nil, _, _, _, _, e => by simp [valAt, Labels.nth] at e
  | .cons c w k r, 0, [], v, u, a, .cons b kb lr, x, h, hx, ⟨hb, hc, hk, hr⟩, e => by
    obtain rfl : ⟨w, k⟩ = u := Option.some.inj h
    obtain rfl : b = x.1 := Option.some.inj e
    cases kb with
    | nil => exact ⟨.cons x.1 x.2 lr, ⟨hb, hc, hx.2, hr⟩, rfl, rfl⟩
    | cons _ _ _ => exact hk.elim
  | .cons c w k r, 0, j :: p, v, u, a, .cons b kb lr, x, h, hx, ⟨hb, hc, hk, hr⟩, e => by
    obtain ⟨l', h₁, h₂, h₃⟩ := exists_fits_of_prune k j p w u b kb x h hx hk e
    exact ⟨.cons b l' lr, ⟨hb, hc, h₁, hr⟩, h₂, by rw [pruneLabels, h₃]⟩
  | .cons c w k r, i + 1, p, v, u, a, .cons b kb lr, x, h, hx, hl, e => by
    have hl' : b ∈ w ∧ c a b = true ∧ k.Fits b kb ∧ (pruneForest r i p).Fits a lr := by cases p <;> exact hl
    obtain ⟨l', h₁, h₂, h₃⟩ := exists_fits_of_prune r i p v u a lr x h hx hl'.2.2.2 e
    exact ⟨.cons b kb l', ⟨hl'.1, hl'.2.1, hl'.2.2.1, h₁⟩, h₂, by cases p <;> simp [pruneLabels, h₃]⟩

theorem image_subtree_prune (T u : Tree α) {p : List ℕ} (h : T.sub p = some u) :
    (fun s => (asgAt s p, pruneAsg s p)) '' {s | T.Fits s} =
      assembleThen some id {x | u.Fits x} {y | (prune T p).Fits y} (fun x y => valAt y p = some x.1) := by
  cases p with
  | nil =>
    obtain rfl : T = u := Option.some.inj h
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(s, (s.1, .nil)), ⟨hs, ⟨hs.1, trivial⟩, rfl⟩, rfl⟩
    · rintro _ ⟨⟨x, b, l⟩, ⟨hx, hy, e⟩, rfl⟩
      obtain rfl : b = x.1 := Option.some.inj e
      cases l with
      | nil => exact ⟨x, hx, rfl⟩
      | cons _ _ _ => exact hy.2.elim
  | cons i p =>
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a, l⟩, hs, rfl⟩
      obtain ⟨x, h₁, h₂, h₃, h₄⟩ := fits_prune T.kids i p T.vals u a l h hs.2
      exact ⟨(x, (a, pruneLabels l i p)), ⟨h₂, ⟨hs.1, h₃⟩, h₄⟩, Prod.ext h₁.symm rfl⟩
    · rintro _ ⟨⟨x, a, l⟩, ⟨hx, hy, e⟩, rfl⟩
      obtain ⟨l', h₁, h₂, h₃⟩ := exists_fits_of_prune T.kids i p T.vals u a l x h hx hy.2 e
      exact ⟨(a, l'), ⟨hy.1, h₁⟩, Prod.ext h₂ (Prod.ext rfl h₃)⟩

end Cascade.Assembly.FieldLocality.PrunedTree
