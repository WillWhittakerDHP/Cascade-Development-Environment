import Cascade.Listed
import Mathlib.Data.List.Basic

/-!
# Cascade.TreeFamily — tree-structured families of listed parts

Parts sit at the nodes of a finite tree; each part has a finite list of local values and each edge a
compatibility between the values at its two ends.  The **joint family** is the set of assignments of
one local value per node satisfying every edge compatibility (`Forest.Fits`, `Tree.Fits`), listed
explicitly by a reference enumeration (`Tree.joint`, `Tree.mem_joint`).  The tree is rooted and
given by children lists (`Forest`, `Tree`); a node is addressed by a path of child indices.

* **Upward messages** (`Forest.msgs`): each subtree's message is its exact set of feasible root
  values, computed bottom-up, each message once (`Forest.admits_msgs_iff`, `Forest.msgs_eq_trees`).
* **The separator theorem** at the root (`Tree.separator`, `Tree.separator_fits`): the exact
  feasible values at the root are its local values compatible, for each subtree, with that subtree's
  message; the subtrees interact only through the root's value (`Forest.exists_fits_iff`).
* **Every node is a root.**  Rerooting (`Tree.rotate`, `Tree.reroot`) preserves the family:
  the values a node takes over the admissible assignments are the feasible root values of the tree
  rerooted there (`Tree.reroot_fits`), whose subtrees are the node's own subtrees and the rest of the
  tree seen from the node (`Tree.reroot_kids`).  Hence the separator theorem at every node
  (`Tree.separator_at`, `Tree.mem_feasibleAt`) and **local fields** at every node: any question about
  one node has the verdict it has over that node's exact feasible values (`Tree.eval_local`,
  `Tree.eval_local_at`); the procedure `Tree.fieldAt` refuses exactly on paths naming no node.
* **Global consistency, constructively**: every surviving value extends to an admissible assignment
  by a top-down pass without backtracking (`Tree.extend_of_feasible`, `Tree.extendAt_of_feasibleAt`).
  Pairwise consistency on the edges is global consistency (`Tree.feasibleAt_of_consistent`); one
  direction of consistency is not enough (`downward_not_enough`).
* **Counted work**: the procedure carries a counter of the compatibility evaluations it actually
  performs (`Tree.feasibleCount`, `Tree.feasibleAtCount`); the counter is at most
  `Σ_{edges uv} |D_u|·|D_v|` (`Tree.feasibleCount_snd_le`, `Tree.feasibleAtCount_snd_le`; rerooting
  keeps the edges, `Tree.work_reroot`), and the bound is attained (`Star.bound_attained`).  The
  explicit joint family can be exponentially larger (`Star.large_family_small_messages`).
* **Reuse of stored messages** (`Forest.cache`): after the local values of one node change, refreshing
  only the messages on the path from that node to the root and reusing every other stored message
  gives exactly the messages of the changed family (`Forest.cache_updateIn`, `Tree.refreshFeasible_eq`);
  subtrees off that path are unchanged (`Tree.sub_update_of_not_prefix`); a stale message on the path
  gives a wrong answer (`Stale.stale_on_path`).
* Correlation: two nodes can be open separately and correlated jointly through a shared witness; the
  product of their exact local fields does not see it (`Witness.correlated`).

The coupled chains of `Cascade.Decomposition` are the paths of this theory: the chain seen from a
position is a tree with two subtrees (`Cascade.Decomposition.sepTree`), and the chain's separator
theorem is the tree's (`Cascade.Decomposition.mem_proj`).
-/

namespace Cascade.TreeFamily
open Cascade.Listed

variable {α : Type}

/-- A finite forest of parts.  `cons c vals kids rest` is a tree whose root part has the local
values `vals` and whose subtrees form the forest `kids`, attached to the enclosing node by the
compatibility `c` (read `c parent child`), followed by the remaining trees `rest`. -/
inductive Forest (α : Type) where
  | nil : Forest α
  | cons (c : α → α → Bool) (vals : List α) (kids : Forest α) (rest : Forest α) : Forest α

/-- A tree of parts: a root part with local values and the forest of its subtrees. -/
structure Tree (α : Type) where
  vals : List α
  kids : Forest α

/-- Values placed on the nodes of a forest, in the shape of the forest. -/
inductive Labels (α : Type) where
  | nil : Labels α
  | cons (a : α) (kids : Labels α) (rest : Labels α) : Labels α
  deriving DecidableEq, Repr

/-- **The joint family, declaratively.**  `F.Fits p l`: the labels `l` have the shape of `F`, every
node's value is one of its local values, and every edge's compatibility holds, the trees of `F`
hanging from a node with value `p`. -/
def Forest.Fits : Forest α → α → Labels α → Prop
  | .nil, _, .nil => True
  | .cons c vals kids rest, p, .cons a ka ra => a ∈ vals ∧ c p a = true ∧ kids.Fits a ka ∧ rest.Fits p ra
  | _, _, _ => False

/-- An admissible assignment of a tree: a root value among the root's local values and admissible
labels of its subtrees. -/
abbrev Tree.Fits (T : Tree α) (s : α × Labels α) : Prop := s.1 ∈ T.vals ∧ T.kids.Fits s.1 s.2

/-- `a` is compatible, for every message `(c, m)`, with some value of `m`. -/
def admits (ms : List ((α → α → Bool) × List α)) (a : α) : Bool := ms.all (fun m => m.2.any (m.1 a))

/-- **The bottom-up pass.**  For each tree of a forest, its attaching compatibility and its message:
the root values that extend through its subtrees, computed from its children's messages, each
message computed once. -/
def Forest.msgs : Forest α → List ((α → α → Bool) × List α)
  | .nil => []
  | .cons c vals kids rest => (c, vals.filter (admits kids.msgs)) :: rest.msgs

/-- The root's local values compatible with every message of its subtrees. -/
def Tree.feasible (T : Tree α) : List α := T.vals.filter (admits T.kids.msgs)

/-- **Upward messages are exact.**  A parent value admits every message of a forest iff it extends
to an admissible assignment of the forest. -/
theorem Forest.admits_msgs_iff : ∀ (F : Forest α) (p : α), admits F.msgs p = true ↔ ∃ l, F.Fits p l
  | .nil, p => by simp only [Forest.msgs, admits, List.all_nil, true_iff]; exact ⟨.nil, trivial⟩
  | .cons c vals kids rest, p => by
    simp only [Forest.msgs, admits, List.all_cons, Bool.and_eq_true, List.any_eq_true, List.mem_filter]
    have hk := Forest.admits_msgs_iff kids
    have hr := Forest.admits_msgs_iff rest p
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

/-- **The exact feasible values at the root**: the root values of admissible assignments. -/
theorem Tree.mem_feasible (T : Tree α) (a : α) : a ∈ T.feasible ↔ ∃ l, T.Fits (a, l) := by
  simp only [Tree.feasible, List.mem_filter, Forest.admits_msgs_iff, Tree.Fits]
  constructor
  · rintro ⟨h, l, hl⟩; exact ⟨l, h, hl⟩
  · rintro ⟨l, h, hl⟩; exact ⟨h, l, hl⟩


/-- The trees of a forest, each with the compatibility attaching it to the enclosing node. -/
def Forest.trees : Forest α → List ((α → α → Bool) × Tree α)
  | .nil => []
  | .cons c vals kids rest => (c, ⟨vals, kids⟩) :: rest.trees

/-- Each message is the exact feasible set at the root of its tree. -/
theorem Forest.msgs_eq_trees : ∀ F : Forest α, F.msgs = F.trees.map (fun e => (e.1, e.2.feasible))
  | .nil => rfl
  | .cons c vals kids rest => by
    simp only [Forest.msgs, Forest.trees, List.map_cons, Tree.feasible, Forest.msgs_eq_trees rest]

/-- **The subtrees interact only through the parent's value**: a forest has an admissible
assignment under a parent value iff each of its trees has one, independently. -/
theorem Forest.exists_fits_iff : ∀ (F : Forest α) (p : α),
    (∃ l, F.Fits p l) ↔ ∀ e ∈ F.trees, ∃ b, e.1 p b = true ∧ ∃ l, e.2.Fits (b, l)
  | .nil, p => by simp only [Forest.trees, List.not_mem_nil, false_implies, implies_true, iff_true]; exact ⟨.nil, trivial⟩
  | .cons c vals kids rest, p => by
    rw [Forest.trees, List.forall_mem_cons, ← Forest.exists_fits_iff rest p]
    constructor
    · rintro ⟨l, hl⟩
      cases l with
      | nil => exact hl.elim
      | cons b lk lr => exact ⟨⟨b, hl.2.1, lk, hl.1, hl.2.2.1⟩, lr, hl.2.2.2⟩
    · rintro ⟨⟨b, hpb, lk, hb, hlk⟩, lr, hlr⟩
      exact ⟨.cons b lk lr, hb, hpb, hlk, hlr⟩

/-- **The separator theorem at the root.**  The exact feasible values at the root are the local values
compatible, for each subtree, with that subtree's message — itself the subtree's exact feasible
root values. -/
theorem Tree.separator (T : Tree α) (a : α) :
    a ∈ T.feasible ↔ a ∈ T.vals ∧ ∀ e ∈ T.kids.trees, ∃ b ∈ e.2.feasible, e.1 a b = true := by
  rw [Tree.feasible, List.mem_filter, admits, Forest.msgs_eq_trees]
  simp only [List.all_eq_true, List.mem_map, List.any_eq_true]
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨h, fun e he => h2 _ ⟨e, he, rfl⟩⟩
  · rintro ⟨h, h2⟩
    refine ⟨h, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact h2 e he

/-- The separator theorem stated for assignments: an admissible assignment through a root value exists
iff each subtree has, independently, an admissible assignment through a compatible value. -/
theorem Tree.separator_fits (T : Tree α) (a : α) :
    (∃ l, T.Fits (a, l)) ↔ a ∈ T.vals ∧ ∀ e ∈ T.kids.trees, ∃ b, e.1 a b = true ∧ ∃ l, e.2.Fits (b, l) := by
  rw [← Forest.exists_fits_iff]
  constructor
  · rintro ⟨l, h, hl⟩; exact ⟨h, l, hl⟩
  · rintro ⟨h, l, hl⟩; exact ⟨l, h, hl⟩

/-! ## The explicit joint family -/

/-- All labellings of a forest with values drawn from the local lists (the product; reference). -/
def Forest.all : Forest α → List (Labels α)
  | .nil => [.nil]
  | .cons _ vals kids rest =>
      vals.flatMap (fun a => kids.all.flatMap (fun ka => rest.all.map (fun ra => .cons a ka ra)))

/-- Boolean check of every edge compatibility of a labelling. -/
def Forest.check : Forest α → α → Labels α → Bool
  | .nil, _, .nil => true
  | .cons c _ kids rest, p, .cons a ka ra => c p a && kids.check a ka && rest.check p ra
  | _, _, _ => false

/-- **The explicit joint family** of a forest: the product filtered by every edge constraint
(exponential reference enumeration). -/
def Forest.joint (F : Forest α) (p : α) : List (Labels α) := F.all.filter (F.check p)

/-- The explicit joint family of a tree. -/
def Tree.joint (T : Tree α) : List (α × Labels α) :=
  T.vals.flatMap (fun a => (T.kids.joint a).map (fun l => (a, l)))

/-- The explicit enumeration lists exactly the admissible assignments. -/
theorem Forest.mem_joint : ∀ (F : Forest α) (p : α) (l : Labels α), l ∈ F.joint p ↔ F.Fits p l
  | .nil, p, .nil => by simp [Forest.joint, Forest.all, Forest.check, Forest.Fits]
  | .nil, p, .cons _ _ _ => by simp [Forest.joint, Forest.all, Forest.Fits]
  | .cons c vals kids rest, p, .nil => by simp [Forest.joint, Forest.all, Forest.Fits]
  | .cons c vals kids rest, p, .cons a ka ra => by
    have hk := Forest.mem_joint kids a ka
    have hr := Forest.mem_joint rest p ra
    simp only [Forest.joint, List.mem_filter] at hk hr
    simp only [Forest.joint, Forest.all, Forest.check, Forest.Fits, List.mem_filter, List.mem_flatMap,
      List.mem_map, Labels.cons.injEq, Bool.and_eq_true, ← hk, ← hr]
    constructor
    · rintro ⟨⟨a', ha', ka', hka', ra', hra', rfl, rfl, rfl⟩, ⟨h1, h2⟩, h3⟩
      exact ⟨ha', h1, ⟨hka', h2⟩, ⟨hra', h3⟩⟩
    · rintro ⟨ha, h1, ⟨hka, h2⟩, ⟨hra, h3⟩⟩
      exact ⟨⟨a, ha, ka, hka, ra, hra, rfl, rfl, rfl⟩, ⟨h1, h2⟩, h3⟩

/-- The explicit enumeration of a tree lists exactly its admissible assignments. -/
theorem Tree.mem_joint (T : Tree α) (s : α × Labels α) : s ∈ T.joint ↔ T.Fits s := by
  obtain ⟨a, l⟩ := s
  simp only [Tree.joint, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Forest.mem_joint, Tree.Fits]
  constructor
  · rintro ⟨a', ha', l', hl', rfl, rfl⟩; exact ⟨ha', hl'⟩
  · rintro ⟨ha, hl⟩; exact ⟨a, ha, l, hl, rfl, rfl⟩

/-- The root values read from the explicit joint family are the computed feasible values. -/
theorem Tree.mem_map_joint (T : Tree α) (a : α) : a ∈ T.joint.map Prod.fst ↔ a ∈ T.feasible := by
  rw [Tree.mem_feasible]
  simp only [List.mem_map, Tree.mem_joint]
  constructor
  · rintro ⟨⟨a', l⟩, h, rfl⟩; exact ⟨l, h⟩
  · rintro ⟨l, h⟩; exact ⟨(a, l), h, rfl⟩

/-- **Local fields at the root.**  Any question about the root value has the verdict it has over the
root's exact feasible values. -/
theorem Tree.eval_local {A : Type} [DecidableEq A] (T : Tree α) (q : α → A) :
    Agree (eval T.joint (fun s => q s.1)) (eval T.feasible q) := by
  have := eval_map T.joint Prod.fst q
  rw [Function.comp_def] at this
  rw [← this]
  exact eval_agree_of_mem_iff (Tree.mem_map_joint T) q

/-! ## Global consistency -/

/-- **The top-down pass.**  Places at each subtree's root the first value of its message compatible
with the parent's value, then continues below; `none` if some message offers no such value. -/
def Forest.extend : Forest α → α → Option (Labels α)
  | .nil, _ => some .nil
  | .cons c vals kids rest, p =>
      match (vals.filter (admits kids.msgs)).find? (c p), rest.extend p with
      | some a, some ra => (kids.extend a).map (fun ka => .cons a ka ra)
      | _, _ => none

/-- Whatever the top-down pass returns is an admissible assignment. -/
theorem Forest.extend_sound : ∀ (F : Forest α) (p : α) (l : Labels α), F.extend p = some l → F.Fits p l
  | .nil, p, l, h => by cases h; trivial
  | .cons c vals kids rest, p, l, h => by
    simp only [Forest.extend] at h
    split at h
    · rename_i a ra ha hra
      obtain ⟨ka, hka, rfl⟩ := Option.map_eq_some_iff.mp h
      have ha' := List.mem_of_find?_eq_some ha
      have hca := List.find?_some ha
      rw [List.mem_filter] at ha'
      exact ⟨ha'.1, hca, Forest.extend_sound kids a ka hka, Forest.extend_sound rest p ra hra⟩
    · cases h

/-- **No backtracking.**  If a parent value admits every message, the top-down pass succeeds. -/
theorem Forest.extend_complete : ∀ (F : Forest α) (p : α), admits F.msgs p = true → ∃ l, F.extend p = some l
  | .nil, p, _ => ⟨.nil, rfl⟩
  | .cons c vals kids rest, p, h => by
    simp only [Forest.msgs, admits, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ra, hra⟩ := Forest.extend_complete rest p h2
    have hfind : ∃ a, (vals.filter (admits kids.msgs)).find? (c p) = some a := by
      cases hf : (vals.filter (admits kids.msgs)).find? (c p) with
      | some a => exact ⟨a, rfl⟩
      | none =>
        rw [List.find?_eq_none] at hf
        obtain ⟨b, hb, hpb⟩ := List.any_eq_true.mp h1
        exact absurd hpb (by simpa using hf b hb)
    obtain ⟨a, ha⟩ := hfind
    have ha' := List.mem_of_find?_eq_some ha
    rw [List.mem_filter] at ha'
    obtain ⟨ka, hka⟩ := Forest.extend_complete kids a ha'.2
    refine ⟨.cons a ka ra, ?_⟩
    simp only [Forest.extend, ha, hra, hka, Option.map_some]

/-- **Global consistency at the root, constructively**: every surviving root value extends, by the
top-down pass, to an admissible assignment. -/
theorem Tree.extend_of_feasible (T : Tree α) {a : α} (h : a ∈ T.feasible) :
    ∃ l, T.kids.extend a = some l ∧ T.Fits (a, l) := by
  simp only [Tree.feasible, List.mem_filter] at h
  obtain ⟨l, hl⟩ := Forest.extend_complete T.kids a h.2
  exact ⟨l, hl, h.1, Forest.extend_sound _ _ _ hl⟩


/-! ## Every node as a root -/

/-- Concatenation of forests. -/
def Forest.append : Forest α → Forest α → Forest α
  | .nil, G => G
  | .cons c v k r, G => .cons c v k (r.append G)

/-- Concatenation of labellings. -/
def Labels.append : Labels α → Labels α → Labels α
  | .nil, m => m
  | .cons a k r, m => .cons a k (r.append m)

/-- The number of trees of a forest. -/
def Forest.len : Forest α → ℕ
  | .nil => 0
  | .cons _ _ _ r => r.len + 1

/-- The number of trees of a labelling. -/
def Labels.len : Labels α → ℕ
  | .nil => 0
  | .cons _ _ r => r.len + 1

/-- The `i`-th tree of a forest with its attaching compatibility. -/
def Forest.nth : Forest α → ℕ → Option ((α → α → Bool) × Tree α)
  | .nil, _ => none
  | .cons c v k _, 0 => some (c, ⟨v, k⟩)
  | .cons _ _ _ r, i + 1 => r.nth i

/-- The `i`-th labelled tree of a labelling. -/
def Labels.nth : Labels α → ℕ → Option (α × Labels α)
  | .nil, _ => none
  | .cons a k _, 0 => some (a, k)
  | .cons _ _ r, i + 1 => r.nth i

/-- A forest without its `i`-th tree. -/
def Forest.erase : Forest α → ℕ → Forest α
  | .nil, _ => .nil
  | .cons _ _ _ r, 0 => r
  | .cons c v k r, i + 1 => .cons c v k (r.erase i)

/-- A labelling without its `i`-th tree. -/
def Labels.erase : Labels α → ℕ → Labels α
  | .nil, _ => .nil
  | .cons _ _ r, 0 => r
  | .cons a k r, i + 1 => .cons a k (r.erase i)

/-- Inserting a labelled tree at position `i`. -/
def Labels.insert (l : Labels α) (i : ℕ) (b : α) (kb : Labels α) : Labels α :=
  match i, l with
  | 0, l => .cons b kb l
  | _ + 1, .nil => .cons b kb .nil
  | i + 1, .cons a k r => .cons a k (r.insert i b kb)

/-- The assignments of a concatenated forest are the concatenated assignments. -/
theorem Forest.fits_append : ∀ (F G : Forest α) (p : α) (L : Labels α),
    (F.append G).Fits p L ↔ ∃ l₁ l₂, L = l₁.append l₂ ∧ F.Fits p l₁ ∧ G.Fits p l₂
  | .nil, G, p, L => by
    simp only [Forest.append]
    constructor
    · intro h; exact ⟨.nil, L, rfl, trivial, h⟩
    · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
      cases l₁ with
      | nil => exact h₂
      | cons _ _ _ => exact h₁.elim
  | .cons c v k r, G, p, .nil => by
    simp only [Forest.append, Forest.Fits, false_iff]
    rintro ⟨l₁, l₂, h, h₁, -⟩
    cases l₁ with
    | nil => exact h₁.elim
    | cons _ _ _ => simp [Labels.append] at h
  | .cons c v k r, G, p, .cons a ka ra => by
    simp only [Forest.append, Forest.Fits]
    rw [Forest.fits_append r G p ra]
    constructor
    · rintro ⟨ha, hc, hk, l₁, l₂, rfl, h₁, h₂⟩
      exact ⟨.cons a ka l₁, l₂, rfl, ⟨ha, hc, hk, h₁⟩, h₂⟩
    · rintro ⟨l₁, l₂, h, h₁, h₂⟩
      cases l₁ with
      | nil => exact h₁.elim
      | cons a' ka' r' =>
        simp only [Labels.append, Labels.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, r', l₂, rfl, h₁.2.2.2, h₂⟩

/-- Admissible labellings have the shape of the forest. -/
theorem Forest.len_of_fits : ∀ (F : Forest α) (p : α) (l : Labels α), F.Fits p l → l.len = F.len
  | .nil, _, .nil, _ => rfl
  | .cons _ _ _ r, p, .cons _ _ lr, h => by
    simp [Labels.len, Forest.len, Forest.len_of_fits r p lr h.2.2.2]
  | .nil, _, .cons _ _ _, h => h.elim
  | .cons _ _ _ _, _, .nil, h => h.elim

/-- Indexing into the first part of a concatenation. -/
theorem Labels.nth_append_lt : ∀ (l m : Labels α) (j : ℕ), j < l.len → (l.append m).nth j = l.nth j
  | .nil, _, j, h => by simp [Labels.len] at h
  | .cons _ _ _, _, 0, _ => rfl
  | .cons _ _ r, m, j + 1, h => by
    simp only [Labels.append, Labels.nth]
    exact Labels.nth_append_lt r m j (by simp [Labels.len] at h; omega)

/-- Indexing into the first part of a concatenation. -/
theorem Forest.nth_append_lt : ∀ (F G : Forest α) (j : ℕ), j < F.len → (F.append G).nth j = F.nth j
  | .nil, _, j, h => by simp [Forest.len] at h
  | .cons _ _ _ _, _, 0, _ => rfl
  | .cons _ _ _ r, G, j + 1, h => by
    simp only [Forest.append, Forest.nth]
    exact Forest.nth_append_lt r G j (by simp [Forest.len] at h; omega)

/-- An index that names a tree is in range. -/
theorem Forest.lt_len_of_nth : ∀ (F : Forest α) (j : ℕ) {e}, F.nth j = some e → j < F.len
  | .nil, _, _, h => by simp [Forest.nth] at h
  | .cons _ _ _ _, 0, _, _ => by simp [Forest.len]
  | .cons _ _ _ r, j + 1, _, h => by
    simp only [Forest.nth] at h
    have := Forest.lt_len_of_nth r j h
    simp [Forest.len]; omega

/-- Splitting an admissible assignment at the `i`-th tree. -/
theorem Forest.fits_nth : ∀ (F : Forest α) (i : ℕ) (c : α → α → Bool) (t : Tree α) (p : α) (l : Labels α),
    F.nth i = some (c, t) → F.Fits p l →
    ∃ b kb, l.nth i = some (b, kb) ∧ c p b = true ∧ t.Fits (b, kb) ∧ (F.erase i).Fits p (l.erase i)
  | .nil, _, _, _, _, _, h, _ => by simp [Forest.nth] at h
  | .cons _ _ _ _, _, _, _, _, .nil, _, hf => hf.elim
  | .cons c' v k r, 0, c, t, p, .cons b kb lr, h, hf => by
    simp only [Forest.nth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨b, kb, rfl, hf.2.1, ⟨hf.1, hf.2.2.1⟩, hf.2.2.2⟩
  | .cons c' v k r, i + 1, c, t, p, .cons a ka lr, h, hf => by
    simp only [Forest.nth] at h
    obtain ⟨b, kb, h1, h2, h3, h4⟩ := Forest.fits_nth r i c t p lr h hf.2.2.2
    exact ⟨b, kb, h1, h2, h3, hf.1, hf.2.1, hf.2.2.1, h4⟩

/-- Reassembling an admissible assignment from the `i`-th tree and the others. -/
theorem Forest.fits_insert : ∀ (F : Forest α) (i : ℕ) (c : α → α → Bool) (t : Tree α) (p : α)
    (lr : Labels α) (b : α) (kb : Labels α),
    F.nth i = some (c, t) → (F.erase i).Fits p lr → c p b = true → t.Fits (b, kb) →
    F.Fits p (lr.insert i b kb) ∧ (lr.insert i b kb).nth i = some (b, kb)
  | .nil, _, _, _, _, _, _, _, h, _, _, _ => by simp [Forest.nth] at h
  | .cons c' v k r, 0, c, t, p, lr, b, kb, h, hr, hc, ht => by
    simp only [Forest.nth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Labels.insert, Labels.nth, and_true]
    exact ⟨ht.1, hc, ht.2, hr⟩
  | .cons c' v k r, i + 1, c, t, p, .nil, b, kb, _, hr, _, _ => hr.elim
  | .cons c' v k r, i + 1, c, t, p, .cons a ka lr, b, kb, h, hr, hc, ht => by
    simp only [Forest.nth] at h
    obtain ⟨h1, h2⟩ := Forest.fits_insert r i c t p lr b kb h hr.2.2.2 hc ht
    simp only [Labels.insert, Labels.nth]
    exact ⟨⟨hr.1, hr.2.1, hr.2.2.1, h1⟩, h2⟩

/-- The subtree at a path of child indices. -/
def Tree.sub (T : Tree α) : List ℕ → Option (Tree α)
  | [] => some T
  | i :: p => match T.kids.nth i with
    | none => none
    | some e => e.2.sub p

/-- The value an assignment places at a path of child indices. -/
def valAt (s : α × Labels α) : List ℕ → Option α
  | [] => some s.1
  | i :: p => match s.2.nth i with
    | none => none
    | some s' => valAt s' p

/-- The converse compatibility. -/
def flipRel (c : α → α → Bool) : α → α → Bool := fun x y => c y x

/-- **Rerooting one step**: the tree seen from its `i`-th child — the child becomes the root, and
the old root, with its other subtrees, becomes the child's last subtree under the converse
compatibility. -/
def Tree.rotate (T : Tree α) (i : ℕ) : Tree α :=
  match T.kids.nth i with
  | none => T
  | some e => ⟨e.2.vals, e.2.kids.append (.cons (flipRel e.1) T.vals (T.kids.erase i) .nil)⟩

/-- **Rerooting at a node**: the tree seen from the node at a path of child indices. -/
def Tree.reroot : Tree α → List ℕ → Tree α
  | T, [] => T
  | T, i :: p => (T.rotate i).reroot p

/-- Reading a value inside the first part of a concatenated labelling. -/
theorem valAt_append (b : α) (kb m : Labels α) (p : List ℕ)
    (hp : ∀ j p', p = j :: p' → j < kb.len) : valAt (b, kb.append m) p = valAt (b, kb) p := by
  cases p with
  | nil => rfl
  | cons j p' =>
    simp only [valAt]
    rw [Labels.nth_append_lt kb m j (hp j p' rfl)]

/-- A path that names a node continues into a subtree. -/
theorem Tree.sub_cons_some {t : Tree α} {j : ℕ} {p : List ℕ} (h : (t.sub (j :: p)).isSome) :
    ∃ e, t.kids.nth j = some e ∧ (e.2.sub p).isSome := by
  simp only [Tree.sub] at h
  split at h
  · simp at h
  · rename_i e he; exact ⟨e, he, h⟩

/-- The rotated tree, when the child exists. -/
theorem Tree.rotate_eq {T : Tree α} {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) :
    T.rotate i = ⟨t.vals, t.kids.append (.cons (flipRel c) T.vals (T.kids.erase i) .nil)⟩ := by
  simp only [Tree.rotate, hi]

/-- Subtrees below the new root are unchanged by a rotation. -/
theorem Tree.sub_rotate {T : Tree α} {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) {j : ℕ} {p : List ℕ} (h : (t.sub (j :: p)).isSome) :
    (T.rotate i).sub (j :: p) = t.sub (j :: p) := by
  obtain ⟨e, he, -⟩ := Tree.sub_cons_some h
  have hj := Forest.lt_len_of_nth _ _ he
  rw [Tree.rotate_eq hi]
  simp only [Tree.sub]
  rw [Forest.nth_append_lt _ _ _ hj]

/-- Splitting a labelling after its first `n` trees. -/
def Labels.splitAt (l : Labels α) (n : ℕ) : Labels α × Labels α :=
  match n, l with
  | 0, l => (.nil, l)
  | _ + 1, .nil => (.nil, .nil)
  | n + 1, .cons a k r => let q := r.splitAt n; (.cons a k q.1, q.2)

/-- Splitting a concatenation at the length of its first part. -/
theorem Labels.splitAt_append : ∀ l₁ l₂ : Labels α, (l₁.append l₂).splitAt l₁.len = (l₁, l₂)
  | .nil, l₂ => by simp [Labels.append, Labels.len, Labels.splitAt]
  | .cons a k r, l₂ => by
    simp [Labels.append, Labels.len, Labels.splitAt, Labels.splitAt_append r l₂]

/-- The assignment of a tree read back from an assignment of the tree rotated towards child `i`. -/
def Tree.unrotate (T : Tree α) (i : ℕ) (s : α × Labels α) : α × Labels α :=
  match T.kids.nth i with
  | none => s
  | some e =>
    let q := s.2.splitAt e.2.kids.len
    match q.2 with
    | .cons a lr _ => (a, lr.insert i s.1 q.1)
    | .nil => s

/-- **Rotation is invertible on assignments**: an admissible assignment of the rotated tree reads
back to an admissible assignment of the tree, with the same value at every node below the new root. -/
theorem Tree.unrotate_fits (T : Tree α) {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) (s : α × Labels α) (hs : (T.rotate i).Fits s) :
    T.Fits (T.unrotate i s) ∧
      ∀ p : List ℕ, (t.sub p).isSome → valAt (T.unrotate i s) (i :: p) = valAt s p := by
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
      obtain ⟨hfit, hnth⟩ := Forest.fits_insert _ i c t a lr b l₁ hi hlr hc ⟨hb, h₁⟩
      refine ⟨⟨ha, hfit⟩, fun p hp => ?_⟩
      simp only [valAt, hnth]
      refine (valAt_append b l₁ _ p ?_).symm
      rintro j p' rfl
      obtain ⟨e, he, -⟩ := Tree.sub_cons_some hp
      rw [hlen]; exact Forest.lt_len_of_nth _ _ he

/-- **A rotation preserves the family**: the values a node below child `i` takes over the tree are
the values it takes over the rotated tree. -/
theorem Tree.rotate_fits (T : Tree α) {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) {p : List ℕ} (hp : (t.sub p).isSome) (x : α) :
    (∃ s, T.Fits s ∧ valAt s (i :: p) = some x) ↔ ∃ s, (T.rotate i).Fits s ∧ valAt s p = some x := by
  rw [Tree.rotate_eq hi]
  have hlen : ∀ (kb : Labels α) (b : α), t.kids.Fits b kb → ∀ j p', p = j :: p' → j < kb.len := by
    rintro kb b hkb j p' rfl
    obtain ⟨e, he, -⟩ := Tree.sub_cons_some hp
    rw [Forest.len_of_fits _ _ _ hkb]
    exact Forest.lt_len_of_nth _ _ he
  constructor
  · rintro ⟨⟨a, l⟩, ⟨ha, hl⟩, hx⟩
    obtain ⟨b, kb, hnth, hc, hb, he⟩ := Forest.fits_nth _ i c t a l hi hl
    simp only [valAt, hnth] at hx
    refine ⟨(b, kb.append (.cons a (l.erase i) .nil)), ⟨hb.1, ?_⟩, ?_⟩
    · rw [Forest.fits_append]
      exact ⟨kb, _, rfl, hb.2, ha, hc, he, trivial⟩
    · rw [valAt_append b kb _ p (hlen kb b hb.2)]; exact hx
  · rintro ⟨s, hs, hx⟩
    have hs' := hs
    rw [← Tree.rotate_eq hi] at hs'
    obtain ⟨hfit, hval⟩ := Tree.unrotate_fits T hi s hs'
    exact ⟨T.unrotate i s, hfit, by rw [hval p hp]; exact hx⟩

/-- A path below child `i` still names a node after the rotation. -/
theorem Tree.sub_rotate_isSome {T : Tree α} {i : ℕ} {c : α → α → Bool} {t : Tree α}
    (hi : T.kids.nth i = some (c, t)) {p : List ℕ} (hp : (t.sub p).isSome) :
    ((T.rotate i).sub p).isSome := by
  cases p with
  | nil => rfl
  | cons j p' => rw [Tree.sub_rotate hi hp]; exact hp

/-- **Rerooting preserves the family.**  The values a node takes over the admissible assignments
are the root values of the tree rerooted at that node. -/
theorem Tree.reroot_fits : ∀ (p : List ℕ) (T : Tree α), (T.sub p).isSome → ∀ x : α,
    ((∃ s, T.Fits s ∧ valAt s p = some x) ↔ ∃ l, (T.reroot p).Fits (x, l))
  | [], T, _, x => by
    simp only [valAt, Option.some.injEq, Tree.reroot]
    constructor
    · rintro ⟨⟨a, l⟩, h, rfl⟩; exact ⟨l, h⟩
    · rintro ⟨l, h⟩; exact ⟨(x, l), h, rfl⟩
  | i :: p, T, hp, x => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    rw [Tree.rotate_fits T hi ht x, Tree.reroot]
    exact Tree.reroot_fits p (T.rotate i) (Tree.sub_rotate_isSome hi ht) x

/-- **The exact feasible values at any node.** -/
def Tree.feasibleAt (T : Tree α) (p : List ℕ) : List α := (T.reroot p).feasible

/-- **The exact feasible values at the root**: the root values of admissible assignments. -/
theorem Tree.mem_feasibleAt (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) (x : α) :
    x ∈ T.feasibleAt p ↔ ∃ s, T.Fits s ∧ valAt s p = some x := by
  rw [Tree.feasibleAt, Tree.mem_feasible, Tree.reroot_fits p T hp x]


/-- The assignment of a tree read back from an assignment of the tree rerooted at a path. -/
def Tree.unreroot : Tree α → List ℕ → α × Labels α → α × Labels α
  | _, [], s => s
  | T, i :: p, s => T.unrotate i ((T.rotate i).unreroot p s)

/-- Reading back an assignment of the rerooted tree gives an admissible assignment of the tree with
the new root's value at the node. -/
theorem Tree.unreroot_fits : ∀ (p : List ℕ) (T : Tree α) (s : α × Labels α), (T.sub p).isSome →
    (T.reroot p).Fits s → T.Fits (T.unreroot p s) ∧ valAt (T.unreroot p s) p = some s.1
  | [], _, _, _, hs => ⟨hs, rfl⟩
  | i :: p, T, s, hp, hs => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    rw [Tree.reroot] at hs
    obtain ⟨h1, h2⟩ := Tree.unreroot_fits p (T.rotate i) s (Tree.sub_rotate_isSome hi ht) hs
    obtain ⟨h3, h4⟩ := Tree.unrotate_fits T hi _ h1
    exact ⟨h3, by rw [Tree.unreroot, h4 p ht, h2]⟩

/-- Extension of a value at the node at path `p` to an assignment of the whole tree: a top-down
pass in the tree rerooted at the node, read back. -/
def Tree.extendAt (T : Tree α) (p : List ℕ) (a : α) : Option (α × Labels α) :=
  ((T.reroot p).kids.extend a).map (fun l => T.unreroot p (a, l))

/-- **Global consistency at any node, constructively.**  Every value surviving at a node extends,
by the explicit procedure `extendAt` and without backtracking, to an admissible assignment of the
whole tree with that value at that node. -/
theorem Tree.extendAt_of_feasibleAt (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) {a : α}
    (h : a ∈ T.feasibleAt p) : ∃ s, T.extendAt p a = some s ∧ T.Fits s ∧ valAt s p = some a := by
  obtain ⟨l, hl, hfit⟩ := Tree.extend_of_feasible (T.reroot p) h
  obtain ⟨h1, h2⟩ := Tree.unreroot_fits p T (a, l) hp hfit
  exact ⟨_, by simp only [Tree.extendAt, hl, Option.map_some], h1, h2⟩

/-- The trees of a concatenation. -/
theorem Forest.trees_append : ∀ F G : Forest α, (F.append G).trees = F.trees ++ G.trees
  | .nil, _ => rfl
  | .cons _ _ _ r, G => by simp [Forest.append, Forest.trees, Forest.trees_append r G]

/-- A path that reaches a node continues into a subtree. -/
theorem Tree.sub_cons_eq {T u : Tree α} {i : ℕ} {p : List ℕ} (h : T.sub (i :: p) = some u) :
    ∃ c t, T.kids.nth i = some (c, t) ∧ t.sub p = some u := by
  have hs : (T.sub (i :: p)).isSome := by rw [h]; rfl
  obtain ⟨⟨c, t⟩, hi, -⟩ := Tree.sub_cons_some hs
  refine ⟨c, t, hi, ?_⟩
  simp only [Tree.sub, hi] at h; exact h

/-- Rerooted at a node, the root's local values are the node's. -/
theorem Tree.reroot_vals : ∀ (p : List ℕ) (T u : Tree α), T.sub p = some u → (T.reroot p).vals = u.vals
  | [], T, u, h => by simp only [Tree.sub, Option.some.injEq] at h; subst h; rfl
  | i :: p, T, u, h => by
    obtain ⟨c, t, hi, htu⟩ := Tree.sub_cons_eq h
    rw [Tree.reroot]
    cases p with
    | nil =>
      simp only [Tree.sub, Option.some.injEq] at htu; subst htu
      simp [Tree.reroot, Tree.rotate_eq hi]
    | cons j p' =>
      have hs : (t.sub (j :: p')).isSome := by rw [htu]; rfl
      exact Tree.reroot_vals (j :: p') (T.rotate i) u (by rw [Tree.sub_rotate hi hs]; exact htu)

/-- **The neighbourhood of a node.**  Rerooted at a node other than the root, the tree's subtrees
are the node's own subtrees followed by one more: the rest of the tree, seen from the node. -/
theorem Tree.reroot_kids : ∀ (p : List ℕ) (T u : Tree α), p ≠ [] → T.sub p = some u →
    ∃ (c' : α → α → Bool) (t' : Tree α), (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil)
  | [], _, _, h, _ => absurd rfl h
  | i :: p, T, u, _, h => by
    obtain ⟨c, t, hi, htu⟩ := Tree.sub_cons_eq h
    rw [Tree.reroot]
    cases p with
    | nil =>
      simp only [Tree.sub, Option.some.injEq] at htu; subst htu
      exact ⟨flipRel c, ⟨T.vals, T.kids.erase i⟩, by simp [Tree.reroot, Tree.rotate_eq hi]⟩
    | cons j p' =>
      have hs : (t.sub (j :: p')).isSome := by rw [htu]; rfl
      exact Tree.reroot_kids (j :: p') (T.rotate i) u (List.cons_ne_nil _ _)
        (by rw [Tree.sub_rotate hi hs]; exact htu)

/-- **The separator theorem at any node.**  The exact feasible values at the node `u` reached by
`p` are its local values compatible, for each neighbouring subtree, with that subtree's message. -/
theorem Tree.separator_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (x : α) :
    x ∈ T.feasibleAt p ↔
      x ∈ u.vals ∧ ∀ e ∈ (T.reroot p).kids.trees, ∃ b ∈ e.2.feasible, e.1 x b = true := by
  rw [Tree.feasibleAt, Tree.separator, Tree.reroot_vals p T u hp]

/-- An admissible assignment has a value at every node. -/
theorem valAt_isSome : ∀ (p : List ℕ) (T : Tree α) (s : α × Labels α), T.Fits s → (T.sub p).isSome →
    (valAt s p).isSome
  | [], _, _, _, _ => rfl
  | i :: p, T, s, hs, hp => by
    obtain ⟨⟨c, t⟩, hi, ht⟩ := Tree.sub_cons_some hp
    obtain ⟨b, kb, hnth, -, hb, -⟩ := Forest.fits_nth _ i c t s.1 s.2 hi hs.2
    simp only [valAt, hnth]
    exact valAt_isSome p t (b, kb) hb ht

/-- The values at a node read from the explicit joint family are the computed feasible values. -/
theorem Tree.mem_map_joint_at [Inhabited α] (T : Tree α) {p : List ℕ} (hp : (T.sub p).isSome) (x : α) :
    x ∈ T.joint.map (fun s => (valAt s p).getD default) ↔ x ∈ T.feasibleAt p := by
  rw [Tree.mem_feasibleAt T hp]
  simp only [List.mem_map, Tree.mem_joint]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (valAt_isSome p T s hs hp)
    exact ⟨s, hs, by rw [hy]; rfl⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, by rw [hx]; rfl⟩

/-- **Local fields at any node.**  Any question about the value at one node has the verdict it
has over that node's exact feasible values. -/
theorem Tree.eval_local_at [Inhabited α] {A : Type} [DecidableEq A] (T : Tree α) {p : List ℕ}
    (hp : (T.sub p).isSome) (q : α → A) :
    Agree (eval T.joint (fun s => q ((valAt s p).getD default))) (eval (T.feasibleAt p) q) := by
  have := eval_map T.joint (fun s => (valAt s p).getD default) q
  rw [Function.comp_def] at this
  rw [← this]
  exact eval_agree_of_mem_iff (Tree.mem_map_joint_at T hp) q


/-! ## The local field procedure -/

/-- **The local field of a node.**  Refuses (`none`) when the path names no node of the tree;
otherwise returns the verdict of the question over the node's exact feasible values
(`noAdmissible` when the family is empty — an answer, not a refusal). -/
def Tree.fieldAt {A : Type} [DecidableEq A] (T : Tree α) (p : List ℕ) (q : α → A) : Option (Verdict A) :=
  if (T.sub p).isSome then some (eval (T.feasibleAt p) q) else none

/-- The procedure refuses exactly on paths that name no node. -/
theorem Tree.fieldAt_refuses_iff {A : Type} [DecidableEq A] (T : Tree α) (p : List ℕ) (q : α → A) :
    T.fieldAt p q = none ↔ T.sub p = none := by
  unfold Tree.fieldAt
  cases h : T.sub p <;> simp

/-- **Correctness of the local field procedure** against the explicit joint family: the same kind of
verdict, the same determined answer, and the same possible answers up to their order. -/
theorem Tree.fieldAt_correct [Inhabited α] {A : Type} [DecidableEq A] (T : Tree α) {p : List ℕ}
    (q : α → A) {v : Verdict A} (h : T.fieldAt p q = some v) :
    Agree v (eval T.joint (fun s => q ((valAt s p).getD default))) := by
  unfold Tree.fieldAt at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst h
    exact (Tree.eval_local_at T hp q).symm
  · cases h

/-! ## Counted execution -/

/-- `xs.any f`, with the number of evaluations of `f` it performs (it stops at the first success). -/
def anyCount (f : α → Bool) : List α → Bool × ℕ
  | [] => (false, 0)
  | x :: xs => if f x then (true, 1) else let r := anyCount f xs; (r.1, r.2 + 1)

/-- `admits ms a`, with the number of compatibility evaluations it performs. -/
def admitsCount (ms : List ((α → α → Bool) × List α)) (a : α) : Bool × ℕ :=
  match ms with
  | [] => (true, 0)
  | m :: ms =>
    let r := anyCount (m.1 a) m.2
    if r.1 then let r' := admitsCount ms a; (r'.1, r.2 + r'.2) else (false, r.2)

/-- `xs.filter`, adding up the counts of the test. -/
def filterCount (f : α → Bool × ℕ) : List α → List α × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r := f x
    let r' := filterCount f xs
    (if r.1 then x :: r'.1 else r'.1, r.2 + r'.2)

/-- **The counted bottom-up pass**: the messages with the number of compatibility evaluations
performed. -/
def Forest.msgsCount : Forest α → List ((α → α → Bool) × List α) × ℕ
  | .nil => ([], 0)
  | .cons c vals kids rest =>
    let k := kids.msgsCount
    let f := filterCount (admitsCount k.1) vals
    let r := rest.msgsCount
    ((c, f.1) :: r.1, k.2 + f.2 + r.2)

/-- **The counted procedure** for the exact feasible values at the root. -/
def Tree.feasibleCount (T : Tree α) : List α × ℕ :=
  let k := T.kids.msgsCount
  let f := filterCount (admitsCount k.1) T.vals
  (f.1, k.2 + f.2)

/-- The counted search returns the uncounted result. -/
theorem anyCount_fst (f : α → Bool) : ∀ xs : List α, (anyCount f xs).1 = xs.any f
  | [] => rfl
  | x :: xs => by
    by_cases h : f x = true
    · simp [anyCount, h]
    · simp [anyCount, h, anyCount_fst f xs]

/-- The counted search evaluates at most once per element. -/
theorem anyCount_snd_le (f : α → Bool) : ∀ xs : List α, (anyCount f xs).2 ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    by_cases h : f x = true
    · simp [anyCount, h]
    · simp only [anyCount, h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := anyCount_snd_le f xs; omega

/-- The counted test returns the uncounted result. -/
theorem admitsCount_fst : ∀ (ms : List ((α → α → Bool) × List α)) (a : α), (admitsCount ms a).1 = admits ms a
  | [], _ => rfl
  | m :: ms, a => by
    simp only [admitsCount, admits, List.all_cons, anyCount_fst]
    by_cases h : m.2.any (m.1 a) = true
    · simp only [h, ↓reduceIte, Bool.true_and]; rw [admitsCount_fst ms a]; rfl
    · simp [h]

/-- The counted test evaluates at most once per value of each message. -/
theorem admitsCount_snd_le : ∀ (ms : List ((α → α → Bool) × List α)) (a : α),
    (admitsCount ms a).2 ≤ (ms.map (fun m => m.2.length)).sum
  | [], _ => Nat.le_refl _
  | m :: ms, a => by
    have h1 := anyCount_snd_le (m.1 a) m.2
    have h2 := admitsCount_snd_le ms a
    simp only [admitsCount, List.map_cons, List.sum_cons]
    split <;> simp only <;> omega

/-- The counted filter returns the uncounted result. -/
theorem filterCount_fst (f : α → Bool × ℕ) : ∀ xs : List α, (filterCount f xs).1 = xs.filter (fun x => (f x).1)
  | [] => rfl
  | x :: xs => by
    simp only [filterCount, List.filter_cons, filterCount_fst f xs]

/-- The counted filter's count is at most the list length times a bound on each test's count. -/
theorem filterCount_snd_le (f : α → Bool × ℕ) (B : ℕ) : ∀ xs : List α, (∀ x ∈ xs, (f x).2 ≤ B) →
    (filterCount f xs).2 ≤ xs.length * B
  | [], _ => by simp [filterCount]
  | x :: xs, h => by
    simp only [filterCount, List.length_cons, Nat.succ_mul]
    have h1 := h x List.mem_cons_self
    have h2 := filterCount_snd_le f B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- The counted pass computes the messages. -/
theorem Forest.msgsCount_fst : ∀ F : Forest α, F.msgsCount.1 = F.msgs
  | .nil => rfl
  | .cons c vals kids rest => by
    simp only [Forest.msgsCount, Forest.msgs, filterCount_fst, admitsCount_fst,
      Forest.msgsCount_fst kids, Forest.msgsCount_fst rest]

/-- The counted procedure computes the exact feasible values. -/
theorem Tree.feasibleCount_fst (T : Tree α) : T.feasibleCount.1 = T.feasible := by
  simp only [Tree.feasibleCount, Tree.feasible, filterCount_fst, admitsCount_fst, Forest.msgsCount_fst]

/-- The number of local values at the roots of a forest's trees. -/
def Forest.rootSize : Forest α → ℕ
  | .nil => 0
  | .cons _ v _ r => v.length + r.rootSize

/-- `Σ |values at the two ends|` over the edges of a forest hanging from a node with values `pv`. -/
def Forest.work (pv : List α) : Forest α → ℕ
  | .nil => 0
  | .cons _ v k r => pv.length * v.length + k.work v + r.work pv

/-- `Σ_{edges uv} |D_u|·|D_v|` over the edges of a tree. -/
def Tree.work (T : Tree α) : ℕ := T.kids.work T.vals

/-- Separating the edges at the top of a forest from the edges inside its trees. -/
theorem Forest.work_eq (pv : List α) : ∀ F : Forest α, F.work pv = pv.length * F.rootSize + F.work []
  | .nil => by simp [Forest.work, Forest.rootSize]
  | .cons _ v k r => by
    simp only [Forest.work, Forest.rootSize, List.length_nil, Nat.zero_mul, Nat.zero_add]
    rw [Forest.work_eq pv r, Nat.mul_add]; omega

/-- Messages are never longer than the local lists they filter. -/
theorem Forest.msgs_size_le : ∀ F : Forest α, (F.msgs.map (fun m => m.2.length)).sum ≤ F.rootSize
  | .nil => Nat.le_refl _
  | .cons c v k r => by
    simp only [Forest.msgs, List.map_cons, List.sum_cons, Forest.rootSize]
    have := List.length_filter_le (admits k.msgs) v
    have := Forest.msgs_size_le r
    omega

/-- The counted pass over a forest stays within the edge products inside its trees. -/
theorem Forest.msgsCount_snd_le : ∀ F : Forest α, F.msgsCount.2 ≤ F.work []
  | .nil => Nat.le_refl _
  | .cons c v k r => by
    simp only [Forest.msgsCount, Forest.work, List.length_nil, Nat.zero_mul, Nat.zero_add]
    have hk := Forest.msgsCount_snd_le k
    have hr := Forest.msgsCount_snd_le r
    have hf := filterCount_snd_le (admitsCount k.msgsCount.1) k.rootSize v (fun x _ => by
      rw [Forest.msgsCount_fst]
      exact Nat.le_trans (admitsCount_snd_le _ x) (Forest.msgs_size_le k))
    rw [Forest.work_eq v k]
    omega

/-- **Counted cost of the pass.**  Computing the exact feasible values at the root evaluates the
edge compatibilities at most `Σ_{edges uv} |D_u|·|D_v|` times. -/
theorem Tree.feasibleCount_snd_le (T : Tree α) : T.feasibleCount.2 ≤ T.work := by
  simp only [Tree.feasibleCount, Tree.work]
  have hk := Forest.msgsCount_snd_le T.kids
  have hf := filterCount_snd_le (admitsCount T.kids.msgsCount.1) T.kids.rootSize T.vals (fun x _ => by
    rw [Forest.msgsCount_fst]
    exact Nat.le_trans (admitsCount_snd_le _ x) (Forest.msgs_size_le T.kids))
  rw [Forest.work_eq]
  omega

/-- The edge products of a concatenation add up. -/
theorem Forest.work_append (pv : List α) : ∀ F G : Forest α, (F.append G).work pv = F.work pv + G.work pv
  | .nil, _ => by simp [Forest.append, Forest.work]
  | .cons _ _ _ r, G => by
    simp only [Forest.append, Forest.work, Forest.work_append pv r G]; omega

/-- The edge products of a forest, separating the `i`-th tree. -/
theorem Forest.work_nth (pv : List α) : ∀ (F : Forest α) (i : ℕ) (c : α → α → Bool) (t : Tree α),
    F.nth i = some (c, t) → F.work pv = pv.length * t.vals.length + t.kids.work t.vals + (F.erase i).work pv
  | .nil, _, _, _, h => by simp [Forest.nth] at h
  | .cons c' v k r, 0, c, t, h => by
    simp only [Forest.nth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Forest.work, Forest.erase]
  | .cons c' v k r, i + 1, c, t, h => by
    simp only [Forest.nth] at h
    simp only [Forest.work, Forest.erase, Forest.work_nth pv r i c t h]; omega

/-- A rotation keeps the edges, reversing one: the edge products are unchanged. -/
theorem Tree.work_rotate (T : Tree α) (i : ℕ) : (T.rotate i).work = T.work := by
  cases hi : T.kids.nth i with
  | none => simp [Tree.rotate, hi]
  | some e =>
    obtain ⟨c, t⟩ := e
    rw [Tree.rotate_eq hi]
    simp only [Tree.work, Forest.work_append, Forest.work, Forest.work_nth T.vals T.kids i c t hi,
      Nat.mul_comm t.vals.length T.vals.length]
    omega

/-- Rerooting keeps the edge products. -/
theorem Tree.work_reroot : ∀ (p : List ℕ) (T : Tree α), (T.reroot p).work = T.work
  | [], _ => rfl
  | i :: p, T => by rw [Tree.reroot, Tree.work_reroot p, Tree.work_rotate]

/-- The counted procedure for the exact feasible values at any node. -/
def Tree.feasibleAtCount (T : Tree α) (p : List ℕ) : List α × ℕ := (T.reroot p).feasibleCount

/-- The counted procedure at a node computes the exact feasible values at the node. -/
theorem Tree.feasibleAtCount_fst (T : Tree α) (p : List ℕ) : (T.feasibleAtCount p).1 = T.feasibleAt p :=
  Tree.feasibleCount_fst _

/-- **Counted cost at any node**: at most `Σ_{edges uv} |D_u|·|D_v|` compatibility evaluations. -/
theorem Tree.feasibleAtCount_snd_le (T : Tree α) (p : List ℕ) : (T.feasibleAtCount p).2 ≤ T.work := by
  rw [← Tree.work_reroot p T]; exact Tree.feasibleCount_snd_le _


/-! ## Stored messages and changed evidence -/

/-- A forest whose trees carry their stored messages. -/
inductive Cache (α : Type) where
  | nil : Cache α
  | cons (c : α → α → Bool) (vals : List α) (msg : List α) (kids : Cache α) (rest : Cache α) : Cache α

/-- The stored messages of the trees of a cached forest (read, not recomputed). -/
def Cache.msgs : Cache α → List ((α → α → Bool) × List α)
  | .nil => []
  | .cons c _ m _ r => (c, m) :: r.msgs

/-- The bottom-up pass, storing every message. -/
def Forest.cache : Forest α → Cache α
  | .nil => .nil
  | .cons c vals kids rest =>
    let k := kids.cache
    .cons c vals (vals.filter (admits k.msgs)) k rest.cache

/-- The stored messages are the messages. -/
theorem Forest.cache_msgs : ∀ F : Forest α, F.cache.msgs = F.msgs
  | .nil => rfl
  | .cons c vals kids rest => by
    simp only [Forest.cache, Cache.msgs, Forest.msgs, Forest.cache_msgs kids, Forest.cache_msgs rest]

/-- Changing the local values of the node reached, inside a forest, by tree `i` and then the path
`w` within that tree. -/
def Forest.updateIn : Forest α → ℕ → List ℕ → (List α → List α) → Forest α
  | .nil, _, _, _ => .nil
  | .cons c v k r, 0, [], f => .cons c (f v) k r
  | .cons c v k r, 0, j :: w, f => .cons c v (k.updateIn j w f) r
  | .cons c v k r, i + 1, w, f => .cons c v k (r.updateIn i w f)

/-- Changing the local values of the node of a tree at a path (new evidence at that node). -/
def Tree.update (T : Tree α) : List ℕ → (List α → List α) → Tree α
  | [], f => ⟨f T.vals, T.kids⟩
  | i :: w, f => ⟨T.vals, T.kids.updateIn i w f⟩

/-- **Refreshing stored messages after a change at one node**: the messages of the trees on the
path from the changed node up are recomputed from their children's stored messages; every other
stored message is reused as it is. -/
def Cache.updateIn : Cache α → ℕ → List ℕ → (List α → List α) → Cache α
  | .nil, _, _, _ => .nil
  | .cons c v _ k r, 0, [], f => .cons c (f v) ((f v).filter (admits k.msgs)) k r
  | .cons c v _ k r, 0, j :: w, f =>
    let k' := k.updateIn j w f
    .cons c v (v.filter (admits k'.msgs)) k' r
  | .cons c v m k r, i + 1, w, f => .cons c v m k (r.updateIn i w f)

/-- **Reuse is exact off the path.**  Refreshing only the messages on the path from the changed
node to the root, and reusing every other stored message, gives exactly the stored messages of
the changed family. -/
theorem Forest.cache_updateIn : ∀ (F : Forest α) (i : ℕ) (w : List ℕ) (f : List α → List α),
    F.cache.updateIn i w f = (F.updateIn i w f).cache
  | .nil, _, _, _ => rfl
  | .cons c v k r, 0, [], f => by simp [Forest.cache, Cache.updateIn, Forest.updateIn]
  | .cons c v k r, 0, j :: w, f => by
    simp only [Forest.cache, Cache.updateIn, Forest.updateIn, Forest.cache_updateIn k j w f]
  | .cons c v k r, i + 1, w, f => by
    simp only [Forest.cache, Cache.updateIn, Forest.updateIn, Forest.cache_updateIn r i w f]

/-- The answer at the root after a change at the node at path `w`, from refreshed stored messages. -/
def Tree.refreshFeasible (T : Tree α) (C : Cache α) : List ℕ → (List α → List α) → List α
  | [], f => (f T.vals).filter (admits C.msgs)
  | i :: w, f => T.vals.filter (admits (C.updateIn i w f).msgs)

/-- **Reuse after a change at one node**: the answer at the root from refreshed stored messages is
the exact feasible set of the changed family. -/
theorem Tree.refreshFeasible_eq (T : Tree α) (w : List ℕ) (f : List α → List α) :
    T.refreshFeasible T.kids.cache w f = (T.update w f).feasible := by
  cases w with
  | nil => simp [Tree.refreshFeasible, Tree.update, Tree.feasible, Forest.cache_msgs]
  | cons i w =>
    simp [Tree.refreshFeasible, Tree.update, Tree.feasible, Forest.cache_updateIn, Forest.cache_msgs]

/-- A change inside tree `i` leaves the other trees. -/
theorem Forest.nth_updateIn_ne : ∀ (F : Forest α) (i j : ℕ) (w : List ℕ) (f : List α → List α), i ≠ j →
    (F.updateIn i w f).nth j = F.nth j
  | .nil, _, _, _, _, _ => rfl
  | .cons c v k r, 0, 0, _, _, h => absurd rfl h
  | .cons c v k r, 0, j + 1, [], _, _ => rfl
  | .cons c v k r, 0, j + 1, _ :: _, _, _ => rfl
  | .cons c v k r, i + 1, 0, _, _, _ => rfl
  | .cons c v k r, i + 1, j + 1, w, f, h => by
    simp only [Forest.updateIn, Forest.nth]
    exact Forest.nth_updateIn_ne r i j w f (fun e => h (by rw [e]))

/-- A change inside tree `i` changes that tree. -/
theorem Forest.nth_updateIn_self : ∀ (F : Forest α) (i : ℕ) (w : List ℕ) (f : List α → List α),
    (F.updateIn i w f).nth i = (F.nth i).map (fun e => (e.1, e.2.update w f))
  | .nil, _, _, _ => rfl
  | .cons c v k r, 0, [], f => rfl
  | .cons c v k r, 0, j :: w, f => rfl
  | .cons c v k r, i + 1, w, f => by
    simp only [Forest.updateIn, Forest.nth]
    exact Forest.nth_updateIn_self r i w f

/-- **Only the subtrees containing the changed node change.**  The subtree at a path `q` that is
not a prefix of the changed node's path `w` — a subtree off the path from that node to the root —
is the same before and after the change, and so is its message. -/
theorem Tree.sub_update_of_not_prefix : ∀ (q : List ℕ) (T : Tree α) (w : List ℕ) (f : List α → List α),
    ¬ q <+: w → (T.update w f).sub q = T.sub q
  | [], _, w, _, h => absurd (List.nil_prefix (l := w)) h
  | j :: q, T, [], f, _ => by
    simp only [Tree.update, Tree.sub]
  | j :: q, T, i :: w, f, h => by
    simp only [Tree.update, Tree.sub]
    by_cases hij : i = j
    · subst hij
      rw [Forest.nth_updateIn_self]
      cases hn : T.kids.nth i with
      | none => rfl
      | some e =>
        simp only [Option.map_some]
        exact Tree.sub_update_of_not_prefix q e.2 w f (fun h' => h (List.cons_prefix_cons.mpr ⟨rfl, h'⟩))
    · rw [Forest.nth_updateIn_ne _ _ _ _ _ hij]

/-- Messages off the path from the changed node are unchanged. -/
theorem Tree.feasible_sub_update_of_not_prefix (T : Tree α) {q w : List ℕ} (f : List α → List α)
    (h : ¬ q <+: w) : ((T.update w f).sub q).map Tree.feasible = (T.sub q).map Tree.feasible := by
  rw [Tree.sub_update_of_not_prefix q T w f h]


/-! ## Paths and concatenated forests -/

/-- A path `g₀ — g₁ — …` hanging from a node, every edge with the compatibility `c`. -/
def Forest.path (c : α → α → Bool) : List (List α) → Forest α
  | [] => .nil
  | g :: gs => .cons c g (Forest.path c gs) .nil

/-- Values along a path. -/
def Labels.path : List α → Labels α
  | [] => .nil
  | a :: as => .cons a (Labels.path as) .nil

/-- The messages of a concatenation. -/
theorem Forest.msgs_append : ∀ F G : Forest α, (F.append G).msgs = F.msgs ++ G.msgs
  | .nil, _ => rfl
  | .cons _ _ _ r, G => by simp [Forest.append, Forest.msgs, Forest.msgs_append r G]

/-- Admitting concatenated messages. -/
theorem admits_append (ms ms' : List ((α → α → Bool) × List α)) (a : α) :
    admits (ms ++ ms') a = (admits ms a && admits ms' a) := by
  simp [admits, List.all_append]

/-- No message admits every value. -/
theorem admits_nil : admits ([] : List ((α → α → Bool) × List α)) = fun _ => true := rfl

/-- One message. -/
theorem admits_single (c : α → α → Bool) (m : List α) : admits [(c, m)] = fun a => m.any (c a) := by
  funext a; simp [admits]

/-- The message of a path is the feasible set at its first node. -/
theorem Forest.msgs_path (c : α → α → Bool) (g : List α) (gs : List (List α)) :
    (Forest.path c (g :: gs)).msgs = [(c, (⟨g, Forest.path c gs⟩ : Tree α).feasible)] := rfl


/-! ## Pairwise consistency on the edges -/

/-- **Edge consistency** of a forest hanging from a node with values `pv`: across every edge, every
parent value has a compatible child value and every child value a compatible parent value. -/
def Forest.Consistent (pv : List α) : Forest α → Prop
  | .nil => True
  | .cons c v k r =>
    (∀ a ∈ pv, ∃ b ∈ v, c a b = true) ∧ (∀ b ∈ v, ∃ a ∈ pv, c a b = true) ∧
      k.Consistent v ∧ r.Consistent pv

/-- Edge consistency of a tree. -/
def Tree.Consistent (T : Tree α) : Prop := T.kids.Consistent T.vals

/-- Downward consistency alone already lets every parent value extend through the forest. -/
theorem Forest.exists_fits_of_consistent : ∀ (F : Forest α) (pv : List α), F.Consistent pv →
    ∀ a ∈ pv, ∃ l, F.Fits a l
  | .nil, _, _, _, _ => ⟨.nil, trivial⟩
  | .cons c v k r, pv, ⟨hd, _, hk, hr⟩, a, ha => by
    obtain ⟨b, hb, hab⟩ := hd a ha
    obtain ⟨lk, hlk⟩ := Forest.exists_fits_of_consistent k v hk b hb
    obtain ⟨lr, hlr⟩ := Forest.exists_fits_of_consistent r pv hr a ha
    exact ⟨.cons b lk lr, hb, hab, hlk, hlr⟩

/-- Under edge consistency every root value is feasible. -/
theorem Tree.feasible_of_consistent (T : Tree α) (h : T.Consistent) {a : α} (ha : a ∈ T.vals) :
    a ∈ T.feasible := by
  rw [Tree.mem_feasible]
  obtain ⟨l, hl⟩ := Forest.exists_fits_of_consistent T.kids T.vals h a ha
  exact ⟨l, ha, hl⟩

/-- Edge consistency of a concatenation. -/
theorem Forest.consistent_append (pv : List α) : ∀ F G : Forest α,
    F.Consistent pv → G.Consistent pv → (F.append G).Consistent pv
  | .nil, _, _, hG => hG
  | .cons _ _ _ r, G, ⟨h1, h2, h3, h4⟩, hG => ⟨h1, h2, h3, Forest.consistent_append pv r G h4 hG⟩

/-- Edge consistency, separating the `i`-th tree. -/
theorem Forest.consistent_nth (pv : List α) : ∀ (F : Forest α) (i : ℕ) (c : α → α → Bool) (t : Tree α),
    F.nth i = some (c, t) → F.Consistent pv →
    (∀ a ∈ pv, ∃ b ∈ t.vals, c a b = true) ∧ (∀ b ∈ t.vals, ∃ a ∈ pv, c a b = true) ∧
      t.Consistent ∧ (F.erase i).Consistent pv
  | .nil, _, _, _, h, _ => by simp [Forest.nth] at h
  | .cons c' v k r, 0, c, t, h, ⟨h1, h2, h3, h4⟩ => by
    simp only [Forest.nth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h1, h2, h3, h4⟩
  | .cons c' v k r, i + 1, c, t, h, ⟨h1, h2, h3, h4⟩ => by
    simp only [Forest.nth] at h
    obtain ⟨g1, g2, g3, g4⟩ := Forest.consistent_nth pv r i c t h h4
    exact ⟨g1, g2, g3, h1, h2, h3, g4⟩

/-- A rotation keeps edge consistency (each edge is consistent in both directions). -/
theorem Tree.consistent_rotate (T : Tree α) (i : ℕ) (h : T.Consistent) : (T.rotate i).Consistent := by
  cases hi : T.kids.nth i with
  | none => simp only [Tree.rotate, hi]; exact h
  | some e =>
    obtain ⟨c, t⟩ := e
    obtain ⟨g1, g2, g3, g4⟩ := Forest.consistent_nth T.vals T.kids i c t hi h
    rw [Tree.rotate_eq hi]
    exact Forest.consistent_append _ _ _ g3 ⟨fun b hb => g2 b hb, fun a ha => g1 a ha, g4, trivial⟩

/-- Rerooting keeps edge consistency. -/
theorem Tree.consistent_reroot : ∀ (p : List ℕ) (T : Tree α), T.Consistent → (T.reroot p).Consistent
  | [], _, h => h
  | i :: p, T, h => Tree.consistent_reroot p (T.rotate i) (Tree.consistent_rotate T i h)

/-- **Pairwise consistency on the edges of a tree is global consistency** (the tree case of
Freuder's theorem): if every edge is consistent in both directions, every local value of every
node is the value of that node in some admissible assignment of the whole tree. -/
theorem Tree.feasibleAt_of_consistent (T : Tree α) (h : T.Consistent) {p : List ℕ} {u : Tree α}
    (hp : T.sub p = some u) {a : α} (ha : a ∈ u.vals) : a ∈ T.feasibleAt p := by
  rw [Tree.feasibleAt]
  apply Tree.feasible_of_consistent _ (Tree.consistent_reroot p T h)
  rw [Tree.reroot_vals p T u hp]; exact ha

/-- One direction is not enough away from the root: the root `{0}` and the leaf `{0, 1}` under
equality are consistent downwards, yet the leaf value `1` extends to no assignment. -/
theorem downward_not_enough :
    (⟨[0], .cons (fun a b : ℕ => a == b) [0, 1] .nil .nil⟩ : Tree ℕ).feasible = [0] ∧
      (⟨[0], .cons (fun a b : ℕ => a == b) [0, 1] .nil .nil⟩ : Tree ℕ).feasibleAt [0] = [0] := by
  decide

/-! ## Worked instances -/

namespace Star

/-- `b ≤ a`: a leaf value never exceeds the root value. -/
def below (a b : ℕ) : Bool := decide (b ≤ a)

/-- `n` leaves with values `{0, 1}`, each below the root. -/
def leaves : ℕ → Forest ℕ
  | 0 => .nil
  | n + 1 => .cons below [0, 1] .nil (leaves n)

/-- A root with values `{0, 1}` and `n` leaves below it. -/
def tree (n : ℕ) : Tree ℕ := ⟨[0, 1], leaves n⟩

/-- **A large family with small messages.**  With six leaves the family has 65 admissible
assignments among 128 candidates, while every message has two values; the counted pass performs 12
compatibility evaluations for the root and 13 for a leaf, against the bound
`Σ |D_u|·|D_v| = 24`. -/
theorem large_family_small_messages :
    (tree 6).joint.length = 65 ∧ (tree 6).vals.length * (tree 6).kids.all.length = 128 ∧
      (tree 6).kids.msgs.all (fun m => m.2.length == 2) = true ∧
      (tree 6).feasibleCount = ([0, 1], 12) ∧ (tree 6).work = 24 ∧
      (tree 6).feasibleAtCount [2] = ([0, 1], 13) := by decide

/-- Evidence at the root (`0`) determines every leaf; without it a leaf is open. -/
theorem evidence_at_root :
    eval (tree 3).joint (fun s => (valAt s [2]).getD 0) = .underdetermined [0, 1] ∧
      ((tree 6).update [] (fun _ => [0])).feasibleAt [3] = [0] := by decide

end Star

/-- **The counted bound is attained**: under a compatibility that always fails, every pair is
evaluated (`2·2 = 4`) and nothing is admissible. -/
theorem Star.bound_attained :
    (⟨[0, 1], .cons (fun _ _ => false) [0, 1] .nil .nil⟩ : Tree ℕ).feasibleCount = ([], 4) ∧
      (⟨[0, 1], .cons (fun _ _ => false) [0, 1] .nil .nil⟩ : Tree ℕ).work = 4 := by decide

namespace Witness

/-- Equality of neighbouring values. -/
def same (a b : ℕ) : Bool := a == b

/-- A root carrying a shared witness `{0, 1, 2}` and two leaves that must equal it. -/
def tree : Tree ℕ := ⟨[0, 1, 2], .cons same [0, 1, 2] .nil (.cons same [0, 1, 2] .nil .nil)⟩

/-- **Correlated nodes.**  Each leaf alone is open over `{0, 1, 2}`; over the family the two leaves
are always equal, which the product of the two exact local fields cannot see; evidence at the
witness determines both. -/
theorem correlated :
    tree.feasibleAt [0] = [0, 1, 2] ∧ tree.feasibleAt [1] = [0, 1, 2] ∧
      eval tree.joint (fun s => valAt s [0] == valAt s [1]) = .determined true ∧
      eval ((tree.feasibleAt [0]).flatMap (fun x => (tree.feasibleAt [1]).map (fun y => (x, y))))
        (fun q => q.1 == q.2) = .underdetermined [false, true] ∧
      (tree.update [] (fun _ => [2])).feasibleAt [0] = [2] ∧
      (tree.update [] (fun _ => [2])).feasibleAt [1] = [2] := by decide

/-- Nonempty local values, no admissible assignment: the pass reports `noAdmissible`. -/
theorem empty_detected :
    eval (⟨[0], .cons same [1] .nil .nil⟩ : Tree ℕ).feasible id = .noAdmissible ∧
      eval ([0] : List ℕ) id = .determined 0 ∧ eval ([1] : List ℕ) id = .determined 1 := by decide

end Witness

namespace Stale

/-- A path root — middle — leaf with values `{0, 1}` and equal neighbours. -/
def tree : Tree ℕ := ⟨[0, 1], .cons Witness.same [0, 1] (.cons Witness.same [0, 1] .nil .nil) .nil⟩

/-- **A stale message on the path gives a wrong answer.**  Evidence restricts the leaf to `{1}`.
Reusing the stored messages unchanged leaves the root open; refreshing the messages on the path
from the leaf to the root determines it, as the changed family does. -/
theorem stale_on_path :
    eval (tree.vals.filter (admits tree.kids.cache.msgs)) id = .underdetermined [0, 1] ∧
      tree.refreshFeasible tree.kids.cache [0, 0] (fun _ => [1]) = [1] ∧
      eval (tree.update [0, 0] (fun _ => [1])).joint (fun s => s.1) = .determined 1 := by decide

end Stale

end Cascade.TreeFamily
