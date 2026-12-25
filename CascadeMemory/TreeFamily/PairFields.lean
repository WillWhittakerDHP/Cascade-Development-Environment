import CascadeMemory.Assembly.FieldLocality.Reroot

/-!
# The joint field of two nodes

The pairs of values that the root and another node take together are computed along the path between them (`Tree.pairs`,
`Tree.mem_pairs`): the subtrees off the path only filter the values at the nodes of the path, and what remains is
composed edge by edge.  Rerooting at one of two nodes, wherever they are, gives their joint field
(`Tree.mem_pairs_reroot`).
-/

set_option autoImplicit false

namespace Cascade.TreeFamily

open Assembly.Reroot

variable {α : Type}

/-- The joint field of the root and the node at a path.  Each step pairs the values at a node that its other subtrees
allow with the pairs already found below, across the edge between them. -/
def Tree.pairs (T : Tree α) : List ℕ → List (α × α)
  | [] => T.feasible.map fun a => (a, a)
  | i :: q => match T.kids.nth i with
    | none => []
    | some (c, u) => (⟨T.vals, T.kids.erase i⟩ : Tree α).feasible.flatMap fun a =>
        ((u.pairs q).filter fun x => c a x.1).map fun x => (a, x.2)

theorem Forest.nth_isSome_of_fits : ∀ (F : Forest α) (a : α) (l : Labels α) (i : ℕ), F.Fits a l →
    (l.nth i).isSome = (F.nth i).isSome
  | .nil, _, .nil, _, _ => rfl
  | .cons _ _ _ _, _, .cons _ _ _, 0, _ => rfl
  | .cons _ _ _ r, a, .cons _ _ lr, i + 1, h => Forest.nth_isSome_of_fits r a lr i h.2.2.2

theorem Tree.mem_pairs {a b : α} : ∀ (q : List ℕ) (T : Tree α),
    (a, b) ∈ T.pairs q ↔ ∃ l, T.Fits (a, l) ∧ valAt (a, l) q = some b
  | [], T => by
    simp only [Tree.pairs, List.mem_map, Tree.mem_feasible, valAt, Prod.mk.injEq, Option.some.injEq]
    exact ⟨fun ⟨_, ⟨l, h⟩, h₁, h₂⟩ => ⟨l, h₁ ▸ h, h₁ ▸ h₂⟩, fun ⟨l, h, e⟩ => ⟨a, ⟨l, h⟩, rfl, e⟩⟩
  | i :: q, T => by
    rw [Tree.pairs]
    cases hi : T.kids.nth i with
    | none =>
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro l hl
      have := Forest.nth_isSome_of_fits _ a l i hl.2
      rw [hi, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
      simp [valAt, this]
    | some e =>
      obtain ⟨c, u⟩ := e
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Tree.mem_feasible, Prod.mk.injEq, Prod.exists,
        Tree.mem_pairs q u]
      constructor
      · rintro ⟨_, ⟨l, ha, hl⟩, x, _, ⟨⟨lx, hx, hq⟩, hc⟩, rfl, rfl⟩
        obtain ⟨h, hn⟩ := Forest.fits_insert _ i c u _ l x lx hi hl hc hx
        exact ⟨l.insert i x lx, ⟨ha, h⟩, by simp only [valAt, hn, hq]⟩
      · rintro ⟨l, ⟨ha, hl⟩, h⟩
        obtain ⟨x, lx, hn, hc, hx, he⟩ := Forest.fits_nth _ i c u a l hi hl
        simp only [valAt, hn] at h
        exact ⟨a, ⟨l.erase i, ha, he⟩, x, b, ⟨⟨lx, hx, h⟩, hc⟩, rfl, rfl⟩

/-- The path, after rotating towards child `i`, of the node that was at a given path. -/
def Tree.rotatePath (T : Tree α) (i : ℕ) (r : List ℕ) : List ℕ :=
  let n := ((T.kids.nth i).map fun e => e.2.kids.len).getD 0
  match r with
  | [] => [n]
  | j :: r => if j = i then r else n :: (if j < i then j else j - 1) :: r

/-- The path, after rerooting at `p`, of the node that was at a given path. -/
def Tree.rerootPath : Tree α → List ℕ → List ℕ → List ℕ
  | _, [], r => r
  | T, i :: p, r => (T.rotate i).rerootPath p (T.rotatePath i r)

theorem Labels.nth_append_len (a : α) (k r : Labels α) : ∀ l : Labels α,
    (l.append (.cons a k r)).nth l.len = some (a, k)
  | .nil => rfl
  | .cons _ _ l => nth_append_len a k r l

theorem Labels.nth_erase : ∀ (l : Labels α) (i j : ℕ), j ≠ i → (l.erase i).nth (if j < i then j else j - 1) = l.nth j
  | .nil, _, _, _ => by simp [Labels.erase, Labels.nth]
  | .cons _ _ _, 0, j + 1, _ => by simp [Labels.erase, Labels.nth]
  | .cons _ _ _, i + 1, 0, _ => by simp [Labels.erase, Labels.nth]
  | .cons _ _ r, i + 1, j + 1, h => by
    have ih := nth_erase r i j (by omega)
    by_cases h' : j < i
    · rw [if_pos h'] at ih
      rwa [if_pos (by omega)]
    · obtain _ | m := j
      · omega
      rw [if_neg h'] at ih
      rwa [if_neg (by omega)]

theorem valAt_rotatePath (T : Tree α) {i : ℕ} {e : (α → α → Bool) × Tree α} (hi : T.kids.nth i = some e)
    {s : α × Labels α} (hs : T.Fits s) {r : List ℕ} (hr : (T.sub r).isSome) :
    valAt (rotAsg i s) (T.rotatePath i r) = valAt s r := by
  obtain ⟨c, t⟩ := e
  obtain ⟨b, kb, hn, -, hb, -⟩ := Forest.fits_nth _ i c t s.1 s.2 hi hs.2
  have hlen := Forest.len_of_fits _ _ _ hb.2
  rw [rotAsg_eq hn]
  simp only [Tree.rotatePath, hi, Option.map_some, Option.getD_some, ← hlen]
  obtain _ | ⟨j, r⟩ := r
  · simp [valAt, Labels.nth_append_len]
  by_cases h : j = i
  · subst h
    simp only [Tree.sub, hi] at hr
    simp only [if_true, valAt, hn]
    refine valAt_append b kb _ r ?_
    rintro j' r' rfl
    obtain ⟨e, he, -⟩ := Tree.sub_cons_some hr
    exact hlen ▸ Forest.lt_len_of_nth _ _ he
  · simp only [if_neg h, valAt, Labels.nth_append_len, Labels.nth_erase _ _ _ h]

theorem sub_isSome_of_valAt : ∀ (r : List ℕ) (T : Tree α) (s : α × Labels α), T.Fits s → (valAt s r).isSome →
    (T.sub r).isSome
  | [], _, _, _, _ => rfl
  | j :: r, T, s, hs, h => by
    cases hj : T.kids.nth j with
    | none =>
      have := Forest.nth_isSome_of_fits _ _ _ j hs.2
      rw [hj, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
      simp [valAt, this] at h
    | some e =>
      obtain ⟨b, kb, hn, -, hb, -⟩ := Forest.fits_nth _ j e.1 e.2 _ _ hj hs.2
      simp only [valAt, hn] at h
      simpa only [Tree.sub, hj] using sub_isSome_of_valAt r e.2 _ hb h

theorem valAt_rerootPath : ∀ (p : List ℕ) (T : Tree α) (s : α × Labels α) (r : List ℕ), (T.sub p).isSome → T.Fits s →
    (T.sub r).isSome → valAt (rerootAsg p s) (T.rerootPath p r) = valAt s r
  | [], _, _, _, _, _, _ => rfl
  | i :: p, T, s, r, hp, hs, hr => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    have h := valAt_rotatePath T hi hs hr
    have hs' := rotAsg_fits T hi hs
    refine (valAt_rerootPath p (T.rotate i) _ _ (Tree.sub_rotate_isSome hi ht) hs' ?_).trans h
    exact sub_isSome_of_valAt _ _ _ hs' (h ▸ valAt_isSome r T s hs hr)

theorem Tree.mem_pairs_reroot (T : Tree α) {p q : List ℕ} (hp : (T.sub p).isSome) (hq : (T.sub q).isSome) {a b : α} :
    (a, b) ∈ (T.reroot p).pairs (T.rerootPath p q) ↔ ∃ s, T.Fits s ∧ valAt s p = some a ∧ valAt s q = some b := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hp
  rw [Tree.mem_pairs]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨s, hs, e⟩ := (image_rerootAsg T hp).superset hl
    refine ⟨s, hs, by rw [valAt_rerootAsg p T u s hu hs, e], ?_⟩
    rw [← valAt_rerootPath p T s q hp hs hq, e, h]
  · rintro ⟨s, hs, h₁, h₂⟩
    rw [valAt_rerootAsg p T u s hu hs, Option.some.injEq] at h₁
    refine ⟨(rerootAsg p s).2, h₁ ▸ rerootAsg_fits p T s hp hs, ?_⟩
    rw [← h₁, ← h₂, ← valAt_rerootPath p T s q hp hs hq]

end Cascade.TreeFamily
