import CascadeMemory.Assembly.FieldLocality.TreeCut
import Cascade.TreeFamily

/-!
# Rerooting assignments, and the cut at a node on a tree's own family

* `rerootAsg` relabels the admissible assignments of `T` as those of `T.reroot p`, bijectively (`rerootEquiv`,
  `image_rerootAsg`); its inverse is `Tree.unreroot`.  It carries the labelled subtree at the node to the inside half at
  the new root (`asgAt_rerootAsg`) and the value at the node to the new root value (`valAt_rerootAsg`).
* `node_cut_image`: at a non-root node, the family `{s | T.Fits s}` itself is the join, over the value at the node, of
  the family of the node's subtree and that of the rest of the tree seen from the node.  So it amalgamates there
  (`amalg_own`, and `amalg_own_plain` in terms of assignments of `T`).
* `edge_cut_iff_node_cut`: an edge cut, with the parent's value on both sides, is a node cut.
-/

namespace Cascade.Assembly.Reroot
open Cascade.Assembly Cascade.TreeFamily Assembly CutImage TreeCut

variable {α : Type}

/-! ## Labels: `insert` and `erase` are inverse at an occupied position -/

theorem labels_erase_insert : ∀ (l : Labels α) (i : ℕ) (b : α) (kb : Labels α),
    (l.insert i b kb).nth i = some (b, kb) → (l.insert i b kb).erase i = l
  | l, 0, b, kb, _ => by simp [Labels.insert, Labels.erase]
  | .nil, i + 1, b, kb, h => by simp [Labels.insert, Labels.nth] at h
  | .cons a k r, i + 1, b, kb, h => by
    simp only [Labels.insert, Labels.nth, Labels.erase] at h ⊢
    rw [labels_erase_insert r i b kb h]

theorem labels_insert_erase : ∀ (l : Labels α) (i : ℕ) (b : α) (kb : Labels α),
    l.nth i = some (b, kb) → (l.erase i).insert i b kb = l
  | .nil, _, _, _, h => by simp [Labels.nth] at h
  | .cons a k r, 0, b, kb, h => by
    simp only [Labels.nth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Labels.erase, Labels.insert]
  | .cons a k r, i + 1, b, kb, h => by
    simp only [Labels.nth] at h
    simp only [Labels.erase, Labels.insert]
    rw [labels_insert_erase r i b kb h]

/-! ## One rotation on assignments -/

/-- The relabelling for one rotation, inverse to `Tree.unrotate`: the `i`-th labelled subtree becomes the whole, the
old root with the other labelled subtrees becomes its last labelled subtree. -/
def rotAsg (i : ℕ) (s : α × Labels α) : α × Labels α :=
  match s.2.nth i with
  | some (b, kb) => (b, kb.append (.cons s.1 (s.2.erase i) .nil))
  | none => s

theorem rotAsg_eq {i : ℕ} {s : α × Labels α} {b : α} {kb : Labels α} (h : s.2.nth i = some (b, kb)) :
    rotAsg i s = (b, kb.append (.cons s.1 (s.2.erase i) .nil)) := by
  unfold rotAsg; rw [h]

theorem rotAsg_fits (T : Tree α) {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) {s : α × Labels α} (hs : T.Fits s) :
    (T.rotate i).Fits (rotAsg i s) := by
  obtain ⟨b, kb, hnth, hc, hb, he⟩ := Forest.fits_nth _ i c t s.1 s.2 hi hs.2
  rw [rotAsg_eq hnth, Tree.rotate_eq hi]
  refine ⟨hb.1, (Forest.fits_append _ _ _ _).2 ⟨kb, _, rfl, hb.2, hs.1, hc, he, trivial⟩⟩

theorem unrotate_rotAsg (T : Tree α) {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) {s : α × Labels α} (hs : T.Fits s) :
    T.unrotate i (rotAsg i s) = s := by
  obtain ⟨b, kb, hnth, -, hb, -⟩ := Forest.fits_nth _ i c t s.1 s.2 hi hs.2
  have hlen := Forest.len_of_fits _ _ _ hb.2
  rw [rotAsg_eq hnth]
  simp only [Tree.unrotate, hi, ← hlen, Labels.splitAt_append]
  rw [labels_insert_erase _ _ _ _ hnth]

theorem rotAsg_unrotate (T : Tree α) {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) (s : α × Labels α) (hs : (T.rotate i).Fits s) :
    rotAsg i (T.unrotate i s) = s := by
  obtain ⟨b, L⟩ := s
  rw [Tree.rotate_eq hi] at hs
  obtain ⟨hb, hL⟩ := hs
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := (Forest.fits_append _ _ _ _).1 hL
  cases l₂ with
  | nil => exact h₂.elim
  | cons a lr l₃ =>
    obtain ⟨ha, hc, hlr, h₃⟩ := h₂
    cases l₃ with
    | cons _ _ _ => exact h₃.elim
    | nil =>
      have hlen := Forest.len_of_fits _ _ _ h₁
      have hu : T.unrotate i (b, l₁.append (.cons a lr .nil)) = (a, lr.insert i b l₁) := by
        simp only [Tree.unrotate, hi, ← hlen, Labels.splitAt_append]
      rw [hu]
      obtain ⟨-, hnth⟩ := Forest.fits_insert _ i c t a lr b l₁ hi hlr hc ⟨hb, h₁⟩
      rw [rotAsg_eq hnth]
      simp only
      rw [labels_erase_insert _ _ _ _ hnth]

/-! ## Rerooting on assignments -/

/-- Rotate the assignment along the path. -/
def rerootAsg : List ℕ → α × Labels α → α × Labels α
  | [], s => s
  | i :: p, s => rerootAsg p (rotAsg i s)

theorem rerootAsg_fits : ∀ (p : List ℕ) (T : Tree α) (s : α × Labels α), (T.sub p).isSome →
    T.Fits s → (T.reroot p).Fits (rerootAsg p s)
  | [], _, _, _, hs => hs
  | i :: p, T, s, hp, hs => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    exact rerootAsg_fits p (T.rotate i) _ (Tree.sub_rotate_isSome hi ht) (rotAsg_fits T hi hs)

theorem unreroot_rerootAsg : ∀ (p : List ℕ) (T : Tree α) (s : α × Labels α), (T.sub p).isSome →
    T.Fits s → T.unreroot p (rerootAsg p s) = s
  | [], _, _, _, _ => rfl
  | i :: p, T, s, hp, hs => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    show T.unrotate i ((T.rotate i).unreroot p (rerootAsg p (rotAsg i s))) = s
    rw [unreroot_rerootAsg p (T.rotate i) _ (Tree.sub_rotate_isSome hi ht) (rotAsg_fits T hi hs),
      unrotate_rotAsg T hi hs]

theorem rerootAsg_unreroot : ∀ (p : List ℕ) (T : Tree α) (s : α × Labels α), (T.sub p).isSome →
    (T.reroot p).Fits s → rerootAsg p (T.unreroot p s) = s
  | [], _, _, _, _ => rfl
  | i :: p, T, s, hp, hs => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    have hp' := Tree.sub_rotate_isSome hi ht
    rw [Tree.reroot] at hs
    have h1 := (Tree.unreroot_fits p (T.rotate i) s hp' hs).1
    show rerootAsg p (rotAsg i (T.unrotate i ((T.rotate i).unreroot p s))) = s
    rw [rotAsg_unrotate T hi _ h1, rerootAsg_unreroot p (T.rotate i) s hp' hs]

/-- Rerooting at a node relabels the admissible assignments bijectively. -/
def rerootEquiv (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) :
    {s // T.Fits s} ≃ {s // (T.reroot p).Fits s} where
  toFun s := ⟨rerootAsg p s.1, rerootAsg_fits p T s.1 hp s.2⟩
  invFun s := ⟨T.unreroot p s.1, (Tree.unreroot_fits p T s.1 hp s.2).1⟩
  left_inv s := Subtype.ext (unreroot_rerootAsg p T s.1 hp s.2)
  right_inv s := Subtype.ext (rerootAsg_unreroot p T s.1 hp s.2)

theorem image_rerootAsg (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) :
    rerootAsg p '' {s | T.Fits s} = {s | (T.reroot p).Fits s} := by
  ext s'
  constructor
  · rintro ⟨s, hs, rfl⟩; exact rerootAsg_fits p T s hp hs
  · intro hs'
    exact ⟨T.unreroot p s', (Tree.unreroot_fits p T s' hp hs').1, rerootAsg_unreroot p T s' hp hs'⟩

/-! ## What the relabelling preserves -/

/-- The labelled subtree an assignment places at a path of child indices. -/
def asgAt (s : α × Labels α) : List ℕ → Option (α × Labels α)
  | [] => some s
  | i :: p => match s.2.nth i with
    | none => none
    | some s' => asgAt s' p

theorem valAt_eq_map_asgAt : ∀ (p : List ℕ) (s : α × Labels α), valAt s p = (asgAt s p).map Prod.fst
  | [], _ => rfl
  | i :: p, s => by
    simp only [valAt, asgAt]
    cases h : s.2.nth i with
    | none => rfl
    | some s' => exact valAt_eq_map_asgAt p s'

theorem asgAt_append (b : α) (kb m : Labels α) (j : ℕ) (q : List ℕ) (hj : j < kb.len) :
    asgAt (b, kb.append m) (j :: q) = asgAt (b, kb) (j :: q) := by
  simp only [asgAt]
  rw [Labels.nth_append_lt kb m j hj]

theorem asgAt_rerootAsg : ∀ (p : List ℕ) (T u : Tree α) (s : α × Labels α), p ≠ [] →
    T.sub p = some u → T.Fits s →
    asgAt s p = some (((T.reroot p).cut u.kids.len).ins (rerootAsg p s))
  | [], _, _, _, h, _, _ => absurd rfl h
  | i :: p, T, u, s, _, hu, hs => by
    obtain ⟨c, t, hi, htu⟩ := Tree.sub_cons_eq hu
    obtain ⟨b, kb, hnth, -, hb, -⟩ := Forest.fits_nth _ i c t s.1 s.2 hi hs.2
    have hrot := rotAsg_eq (i := i) (s := s) hnth
    cases p with
    | nil =>
      simp only [Tree.sub, Option.some.injEq] at htu; subst htu
      show asgAt s [i] = some ((rotAsg i s).1, ((rotAsg i s).2.splitAt t.kids.len).1)
      rw [hrot]
      simp only [asgAt, hnth]
      rw [← Forest.len_of_fits _ _ _ hb.2, Labels.splitAt_append]
    | cons j q =>
      have hs' : (t.sub (j :: q)).isSome := by rw [htu]; rfl
      have IH := asgAt_rerootAsg (j :: q) (T.rotate i) u (rotAsg i s) (List.cons_ne_nil _ _)
        (by rw [Tree.sub_rotate hi hs']; exact htu) (rotAsg_fits T hi hs)
      show asgAt s (i :: j :: q) = some (((T.rotate i).reroot (j :: q)).cut u.kids.len |>.ins
        (rerootAsg (j :: q) (rotAsg i s)))
      rw [← IH, hrot]
      have hj : j < kb.len := by
        obtain ⟨e, he, -⟩ := Tree.sub_cons_some hs'
        rw [Forest.len_of_fits _ _ _ hb.2]; exact Forest.lt_len_of_nth _ _ he
      rw [asgAt_append b kb _ j q hj]
      simp only [asgAt, hnth]

theorem valAt_rerootAsg (p : List ℕ) (T u : Tree α) (s : α × Labels α) (hu : T.sub p = some u)
    (hs : T.Fits s) : valAt s p = some (rerootAsg p s).1 := by
  cases p with
  | nil => rfl
  | cons i q =>
    rw [valAt_eq_map_asgAt, asgAt_rerootAsg _ T u s (List.cons_ne_nil _ _) hu hs]
    rfl

/-! ## The fibre product at a non-root node, on the tree's own family -/

theorem node_cut_image (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    ∃ (c' : α → α → Bool) (t' : Tree α),
      (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil) ∧
      (fun s => (((T.reroot p).cut u.kids.len).ins (rerootAsg p s),
          ((T.reroot p).cut u.kids.len).out (rerootAsg p s))) '' {s | T.Fits s} =
        join {x | u.Fits x} {y | (⟨u.vals, .cons c' t'.vals t'.kids .nil⟩ : Tree α).Fits y}
          (fun x y => x.1 = y.1) := by
  obtain ⟨c', t', hk, h⟩ := cut_image_at T hp hne
  refine ⟨c', t', hk, ?_⟩
  have hp' : (T.sub p).isSome := by rw [hp]; rfl
  have e : (fun s => (((T.reroot p).cut u.kids.len).ins (rerootAsg p s),
      ((T.reroot p).cut u.kids.len).out (rerootAsg p s))) =
      (fun s => (((T.reroot p).cut u.kids.len).ins s, ((T.reroot p).cut u.kids.len).out s)) ∘
        rerootAsg p := rfl
  rw [e, Set.image_comp, image_rerootAsg T hp', h]

/-- The node cut as a `PreSurgery` on `T`'s own family. -/
def nodeSurgery (T : Tree α) (p : List ℕ) (n : ℕ) :
    PreSurgery {s | T.Fits s} (α × Labels α) (α × Labels α) α :=
  ⟨fun s => ((T.reroot p).cut n).ins (rerootAsg p s), fun s => ((T.reroot p).cut n).out (rerootAsg p s),
    Prod.fst, Prod.fst, fun _ _ => rfl⟩

theorem amalg_own (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    Amalg (nodeSurgery T p u.kids.len) := by
  obtain ⟨c', t', -, h⟩ := node_cut_image T hp hne
  exact amalg_of_image_eq_join (nodeSurgery T p u.kids.len) _ _ h

theorem amalg_own_plain (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ [])
    (s s' : α × Labels α) (hs : T.Fits s) (hs' : T.Fits s') (he : valAt s p = valAt s' p) :
    ∃ s'', T.Fits s'' ∧ asgAt s'' p = asgAt s p ∧
      (nodeSurgery T p u.kids.len).out s'' = (nodeSurgery T p u.kids.len).out s' := by
  have hv : (rerootAsg p s).1 = (rerootAsg p s').1 := by
    rw [valAt_rerootAsg p T u s hp hs, valAt_rerootAsg p T u s' hp hs'] at he
    exact Option.some.inj he
  obtain ⟨s'', hs'', e1, e2⟩ := amalg_own T hp hne s hs s' hs' hv
  refine ⟨s'', hs'', ?_, e2⟩
  rw [asgAt_rerootAsg p T u s'' hne hp hs'', asgAt_rerootAsg p T u s hne hp hs]
  exact congrArg some e1

/-! ## An edge cut, with the parent's value on both sides, is a node cut -/

theorem edge_cut_iff_node_cut (vals : List α) (c : α → α → Bool) (t : Tree α) (rest : Forest α)
    (p a : α) (ka ra : Labels α) :
    ((a, ka), (p, ra)) ∈ join {x | t.Fits x} {y | (⟨vals, rest⟩ : Tree α).Fits y}
        (fun x y => c y.1 x.1 = true) ↔
      ((p, .cons a ka .nil), (p, ra)) ∈
        join {x | (⟨vals, .cons c t.vals t.kids .nil⟩ : Tree α).Fits x}
          {y | (⟨vals, rest⟩ : Tree α).Fits y} (fun x y => x.1 = y.1) := by
  simp only [join, Tree.Fits, Forest.Fits, Set.mem_ofPred_eq]
  tauto

theorem node_pair_is_cut (vals : List α) (c : α → α → Bool) (t : Tree α) (rest : Forest α)
    (p a : α) (ka ra : Labels α) :
    ((Tree.cut ⟨vals, (Forest.cons c t.vals t.kids .nil).append rest⟩ 1).ins (p, .cons a ka ra),
      (Tree.cut ⟨vals, (Forest.cons c t.vals t.kids .nil).append rest⟩ 1).out (p, .cons a ka ra)) =
      ((p, .cons a ka .nil), (p, ra)) := by
  simp [Tree.cut, Labels.splitAt]

end Cascade.Assembly.Reroot
