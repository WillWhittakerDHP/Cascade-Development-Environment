import Research.B002.CutTree

/-!
# B002 — the reroot correspondence, the node cut on a tree's own family, the separator bridge

* R1 `rerootAsg` (forward relabelling of assignments, the release has only the backward
  `Tree.unreroot`): a bijection between the admissible assignments of `T` and of `T.reroot p`
  (`unreroot_rerootAsg`, `rerootAsg_unreroot`, `rerootEquiv`, `image_rerootAsg`), carrying `u`'s
  labelled subtree in `T` to the inside half at the new root (`asgAt_rerootAsg`) and the value at `u`
  to the new root value (`valAt_rerootAsg`).
* R2 `node_cut_image`: the fibre product at a non-root node, about `{s | T.Fits s}` itself;
  `amalg_own`, `amalg_own_plain`.
* R3 `sep_fits_peel`, `separator_of_cut`: the statement of `Tree.separator` by peeling subtrees with
  `iface_of_ins_ident` + `ins_image_cut`; constant scan at the end.
* R4 `edge_cut_iff_node_cut`.
-/

namespace Research.B002.Reroot
open Cascade.Assembly Cascade.TreeFamily Research.B002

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

/-! ## R1. One rotation on assignments -/

/-- **Forward relabelling for one rotation** (the construction inside the release's proof of
`Tree.rotate_fits`): the `i`-th labelled subtree becomes the whole, the old root with the other
labelled subtrees becomes its last labelled subtree. -/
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

/-! ## R1. Rerooting on assignments -/

/-- **Forward relabelling for a reroot**: rotate the assignment along the path. -/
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

/-- **R1 (bijection).** Rerooting at a node relabels the admissible assignments bijectively. -/
def rerootEquiv (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) :
    {s // T.Fits s} ≃ {s // (T.reroot p).Fits s} where
  toFun s := ⟨rerootAsg p s.1, rerootAsg_fits p T s.1 hp s.2⟩
  invFun s := ⟨T.unreroot p s.1, (Tree.unreroot_fits p T s.1 hp s.2).1⟩
  left_inv s := Subtype.ext (unreroot_rerootAsg p T s.1 hp s.2)
  right_inv s := Subtype.ext (rerootAsg_unreroot p T s.1 hp s.2)

/-- The relabelling maps the family of `T` onto the family of `T.reroot p`. -/
theorem image_rerootAsg (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) :
    rerootAsg p '' {s | T.Fits s} = {s | (T.reroot p).Fits s} := by
  ext s'
  constructor
  · rintro ⟨s, hs, rfl⟩; exact rerootAsg_fits p T s hp hs
  · intro hs'
    exact ⟨T.unreroot p s', (Tree.unreroot_fits p T s' hp hs').1, rerootAsg_unreroot p T s' hp hs'⟩

/-! ## R1. What the relabelling preserves -/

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

/-- **R1 (subtree preserved).** For `p ≠ []`, the labelled subtree of `s` at `u` is exactly the inside
half, at the cut after `u`'s own subtrees, of the relabelled assignment. -/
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

/-- **R1 (value at `u` preserved).** The value at `u` is the new root value (every `p` naming a node). -/
theorem valAt_rerootAsg (p : List ℕ) (T u : Tree α) (s : α × Labels α) (hu : T.sub p = some u)
    (hs : T.Fits s) : valAt s p = some (rerootAsg p s).1 := by
  cases p with
  | nil => rfl
  | cons i q =>
    rw [valAt_eq_map_asgAt, asgAt_rerootAsg _ T u s (List.cons_ne_nil _ _) hu hs]
    rfl

/-! ## R2. The fibre product at a non-root node, on `T`'s own family -/

/-- **R2.** The image of `T`'s own family under "u's labelled subtree, the rest seen from u" is the
join, over u's value, of u's subtree family and the family of the rest of `T` with `u` as a leaf
(that rest is rooted at `u`: `u`'s values, one subtree). The inside coordinate is `T`'s own
restriction to `u`'s subtree (`asgAt_rerootAsg`). -/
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

/-- **R2 corollary: amalgamation at `u` for `T`'s own family.** -/
theorem amalg_own (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    Amalg (nodeSurgery T p u.kids.len) := by
  obtain ⟨c', t', -, h⟩ := node_cut_image T hp hne
  exact amalg_of_image_eq_join (nodeSurgery T p u.kids.len) _ _ h

/-- Amalgamation at `u`, plainly: two admissible assignments of `T` with the same value at `u` have a
third admissible assignment with the first one's labelled subtree at `u` (in `T`'s coordinates)
and the second one's rest. -/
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

/-! ## R3. The separator, by peeling subtrees through the interface-value form -/

/-- One-edge piece, from `Tree.fits_edge_join`: a root value extends through a one-subtree tree iff it
is a local value and some compatible child value extends through the subtree. -/
theorem one_edge (vals : List α) (c : α → α → Bool) (tv : List α) (tk : Forest α) (a : α) :
    (∃ x, (⟨vals, .cons c tv tk .nil⟩ : Tree α).Fits x ∧ x.1 = a) ↔
      a ∈ vals ∧ ∃ b, (∃ l, (⟨tv, tk⟩ : Tree α).Fits (b, l)) ∧ c a b = true := by
  constructor
  · rintro ⟨⟨a', L⟩, hx, rfl⟩
    cases L with
    | nil => exact hx.2.elim
    | cons b kb ra =>
      have := (Tree.fits_edge_join vals c ⟨tv, tk⟩ .nil a' b kb ra).1 hx
      exact ⟨this.2.1.1, b, ⟨kb, this.1⟩, this.2.2⟩
  · rintro ⟨ha, b, ⟨kb, hb⟩, hc⟩
    exact ⟨(a, .cons b kb .nil),
      (Tree.fits_edge_join vals c ⟨tv, tk⟩ .nil a b kb .nil).2 ⟨hb, ⟨ha, trivial⟩, hc⟩, rfl⟩

/-- Root values of a tree, read through the abstract interface-value form at the cut after the first
subtree (`iface_of_ins_ident` fed by `ins_image_cut`). -/
theorem peel_step (vals : List α) (c : α → α → Bool) (tv : List α) (tk rest : Forest α) (a : α) :
    (∃ l, (⟨vals, .cons c tv tk rest⟩ : Tree α).Fits (a, l)) ↔
      (∃ x, (⟨vals, .cons c tv tk .nil⟩ : Tree α).Fits x ∧ x.1 = a) ∧
        ∃ y, (⟨vals, rest⟩ : Tree α).Fits y ∧ y.1 = a := by
  have hcut := iface_of_ins_ident
    (Tree.cut ⟨vals, (Forest.cons c tv tk .nil).append rest⟩ (Forest.cons c tv tk .nil).len) _ _
    (ins_image_cut vals (.cons c tv tk .nil) rest)
  have h := Set.ext_iff.1 hcut a
  simp only [Set.mem_image, Set.mem_ofPred_eq] at h
  have e : (Forest.cons c tv tk .nil).append rest = .cons c tv tk rest := rfl
  rw [e] at h
  constructor
  · rintro ⟨l, hl⟩; exact h.1 ⟨_, ⟨(a, l), hl, rfl⟩, rfl⟩
  · intro hr
    obtain ⟨_, ⟨⟨a', l⟩, hs, rfl⟩, e⟩ := h.2 hr
    change a' = a at e
    subst e; exact ⟨l, hs⟩

/-- **R3 (assignment form), by peeling.** -/
theorem sep_fits_peel (vals : List α) : ∀ (F : Forest α) (a : α),
    (∃ l, (⟨vals, F⟩ : Tree α).Fits (a, l)) ↔
      a ∈ vals ∧ ∀ e ∈ F.trees, ∃ b, (∃ l, e.2.Fits (b, l)) ∧ e.1 a b = true
  | .nil, a => by
    constructor
    · rintro ⟨l, h, -⟩; exact ⟨h, fun e he => by simp [Forest.trees] at he⟩
    · rintro ⟨h, -⟩; exact ⟨.nil, h, trivial⟩
  | .cons c tv tk rest, a => by
    have hrest : (∃ y, (⟨vals, rest⟩ : Tree α).Fits y ∧ y.1 = a) ↔
        ∃ l, (⟨vals, rest⟩ : Tree α).Fits (a, l) :=
      ⟨fun ⟨⟨_, l⟩, h, e⟩ => ⟨l, e ▸ h⟩, fun ⟨l, h⟩ => ⟨(a, l), h, rfl⟩⟩
    rw [peel_step, one_edge, hrest, sep_fits_peel vals rest a]
    simp only [Forest.trees, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨ha, h1⟩, ⟨-, h2⟩⟩; exact ⟨ha, h1, h2⟩
    · rintro ⟨ha, h1, h2⟩; exact ⟨⟨ha, h1⟩, ha, h2⟩

/-- Message exactness, reproved (same statement as `Forest.admits_msgs_iff`, independent proof term) so
that the separator below reaches neither it nor `Tree.mem_feasible`. -/
theorem admits_iff : ∀ (F : Forest α) (p : α), admits F.msgs p = true ↔ ∃ l, F.Fits p l
  | .nil, p => by simp only [Forest.msgs, admits, List.all_nil, true_iff]; exact ⟨.nil, trivial⟩
  | .cons c vals kids rest, p => by
    simp only [Forest.msgs, admits, List.all_cons, Bool.and_eq_true, List.any_eq_true, List.mem_filter]
    have hk := admits_iff kids
    have hr := admits_iff rest p
    simp only [admits] at hk hr
    rw [hr]
    constructor
    · rintro ⟨⟨b, ⟨hb, hbk⟩, hpb⟩, ⟨lr, hlr⟩⟩
      obtain ⟨lk, hlk⟩ := (hk b).1 hbk
      exact ⟨.cons b lk lr, hb, hpb, hlk, hlr⟩
    · rintro ⟨l, hl⟩
      cases l with
      | nil => exact hl.elim
      | cons b lk lr =>
        obtain ⟨hb, hpb, hlk, hlr⟩ := hl
        exact ⟨⟨b, ⟨hb, (hk b).2 ⟨lk, hlk⟩⟩, hpb⟩, ⟨lr, hlr⟩⟩

theorem mem_feasible' (T : Tree α) (a : α) : a ∈ T.feasible ↔ ∃ l, T.Fits (a, l) := by
  simp only [Tree.feasible, List.mem_filter, admits_iff, Tree.Fits]
  constructor
  · rintro ⟨h, l, hl⟩; exact ⟨l, h, hl⟩
  · rintro ⟨l, h, hl⟩; exact ⟨h, l, hl⟩

/-- **R3. The exact statement of `Tree.separator`**, from the cut (no `Tree.separator`,
`Forest.msgs_eq_trees`, `Forest.admits_msgs_iff`, `Tree.mem_feasible`). -/
theorem separator_of_cut (T : Tree α) (a : α) :
    a ∈ T.feasible ↔ a ∈ T.vals ∧ ∀ e ∈ T.kids.trees, ∃ b ∈ e.2.feasible, e.1 a b = true := by
  obtain ⟨vals, kids⟩ := T
  rw [mem_feasible', sep_fits_peel]
  simp only [mem_feasible']

/-! ## R4. An edge cut, with the parent's value on both sides, is a node cut -/

/-- **R4.** The edge-cut pair `((a, ka), (p, ra))`, joined by the edge's compatibility, is in the edge
join iff the node-cut pair `((p, [a, ka]), (p, ra))` — the parent's value placed on both sides — is in
the join over equality of the parent's value. The node-cut pair is the release's root cut after the
first subtree (`node_pair_is_cut`). -/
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

end Research.B002.Reroot
