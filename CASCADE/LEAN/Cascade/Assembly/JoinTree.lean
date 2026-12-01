import Cascade.Assembly
import Cascade.TreeFamily

/-!
# Cascade.Assembly.JoinTree — tree families as assemblies; join trees of relations

**Tree families amalgamate at every node.**  Cutting the family of a tree at a node, with the node's
value as interface value, the parts on either side of the node amalgamate (`Tree.amalg_cut`,
`Tree.amalg_at`): the family is the fibre product of the two halves over the node's value
(`Tree.cut_image`), so the field equation of `Cascade.Assembly.fieldEq_iff_amalg` holds for every
inside and outside evidence (`Tree.fieldEq_cut`).  An edge cuts the family into two halves that share
no node and are joined by the edge's compatibility (`Tree.fits_edge_join`); a single interface value
at an edge would require that compatibility to be difunctional (`Cascade.Assembly.eqRep_iff_difunctional`).

**Join trees of relations.**  Relations (lists of tuples `K → V` over named coordinates, with a
schema) are placed at the nodes of a tree (`RelTree`); neighbours must agree on their shared
coordinates (`RelTree.toTree`, a tree family).  The **full join** is the set of global tuples whose
restriction to each schema is a tuple of that relation (`RelTree.FullJoin`).  **Running
intersection** is stated at each node for its subtrees (`RelTree.RunningIntersection`).

* Every tuple of the full join comes from an admissible assignment of the tree family, without
  running intersection (`RelTree.fits_of_fullJoin`); under running intersection every admissible
  assignment glues into a tuple of the full join (`RelTree.fullJoin_of_fits`).
* Hence the reduced relation at any node — the node's exact feasible tuples, computed by the tree
  passes — is the projection of the full join (`RelTree.project_fullJoin`); under pairwise
  consistency on the tree edges every tuple of every relation extends to the full join, and the
  projection of the full join onto any relation is that relation (`RelTree.extends_of_consistent`,
  `RelTree.projection_eq`).
* **Without running intersection** these fail: three relations on a path, one coordinate, one tuple
  each, consistent on every edge, with an empty full join (`Gap.consistent_without_join`); the cycle
  of three inequalities on a path, likewise (`Triangle.path_consistent_without_join`, Vorob'ev's cyclic
  marginals `Cascade.Assembly.CyclicMarginals.cyclic`), and no tree whose three nodes carry the
  schemas `{0, 1}`, `{1, 2}`, `{2, 0}` has running intersection, for every shape, rooting and order
  of children (`Triangle.no_join_tree`, with `Triangle.shape3`).
-/

namespace Cascade.TreeFamily
open Cascade.Assembly

variable {α : Type}

/-! ## Amalgamation at a node -/

/-- An admissible assignment of a concatenated forest, split at the first forest's length. -/
theorem Forest.fits_append_split {F G : Forest α} {p : α} {L : Labels α} (h : (F.append G).Fits p L) :
    F.Fits p (L.splitAt F.len).1 ∧ G.Fits p (L.splitAt F.len).2 ∧
      L = (L.splitAt F.len).1.append (L.splitAt F.len).2 := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := (Forest.fits_append _ _ _ _).1 h
  rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]
  exact ⟨h₁, h₂, rfl⟩

/-- Cutting the family of a tree at its root: the inside part is the root value with the values of
the first `n` subtrees, the outside part the root value with the values of the others, and the
interface value of both is the root value. -/
def Tree.cut (T : Tree α) (n : ℕ) : PreSurgery {s | T.Fits s} (α × Labels α) (α × Labels α) α :=
  ⟨fun s => (s.1, (s.2.splitAt n).1), fun s => (s.1, (s.2.splitAt n).2), Prod.fst, Prod.fst,
    fun _ _ => rfl⟩

/-- **A tree family amalgamates at its root**, for every division of the root's subtrees into two
groups: an inside part and an outside part with the same root value occur together. -/
theorem Tree.amalg_cut (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) := by
  rintro ⟨a, L⟩ ⟨ha, hL⟩ ⟨a', L'⟩ ⟨-, hL'⟩ he
  change a = a' at he
  subst he
  obtain ⟨l₁, l₂, rfl, h₁, -⟩ := (Forest.fits_append _ _ _ _).1 hL
  obtain ⟨l₁', l₂', rfl, h₁', h₂'⟩ := (Forest.fits_append _ _ _ _).1 hL'
  have hlen := Forest.len_of_fits _ _ _ h₁
  have e : l₁'.len = l₁.len := (Forest.len_of_fits _ _ _ h₁').trans hlen.symm
  refine ⟨(a, l₁.append l₂'), ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂', rfl, h₁, h₂'⟩⟩, ?_, ?_⟩
  · simp only [Tree.cut]
    rw [← hlen, Labels.splitAt_append, Labels.splitAt_append]
  · simp only [Tree.cut]
    rw [← hlen, Labels.splitAt_append, ← e, Labels.splitAt_append]

/-- **The family of a tree is the fibre product of its two halves over the root value.** -/
theorem Tree.cut_image (vals : List α) (F G : Forest α) :
    (fun s => ((Tree.cut ⟨vals, F.append G⟩ F.len).ins s, (Tree.cut ⟨vals, F.append G⟩ F.len).out s)) ''
        {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      join {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y} (fun x y => x.1 = y.1) := by
  ext ⟨⟨a, l₁⟩, ⟨b, l₂⟩⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, join, Tree.cut, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₁⟩, ⟨ha, h₂⟩, rfl⟩
  · rintro ⟨⟨ha, h₁⟩, ⟨-, h₂⟩, rfl⟩
    have hlen := Forest.len_of_fits _ _ _ h₁
    refine ⟨(a, l₁.append l₂), ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, ?_⟩
    rw [← hlen, Labels.splitAt_append]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Field locality at the root, for every evidence**: the inside field under inside and outside
evidence is the union, over the root values the outside evidence leaves possible, of the inside
field at that value (Book I §10.3, `fieldEq_iff_amalg`). -/
theorem Tree.fieldEq_cut (vals : List α) (F G : Forest α) (i o : α × Labels α → Prop) :
    FieldEq (Tree.cut ⟨vals, F.append G⟩ F.len) i o :=
  (fieldEq_iff_amalg _).2 (Tree.amalg_cut vals F G) i o

/-- **Amalgamation at every node.**  Rerooted at a node other than the root, the family amalgamates
over the node's value between the node's own subtrees and the rest of the tree. -/
theorem Tree.amalg_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    Amalg ((T.reroot p).cut u.kids.len) := by
  obtain ⟨c', t', h⟩ := Tree.reroot_kids p T u hne hp
  generalize T.reroot p = R at h ⊢
  obtain ⟨vals, kids⟩ := R
  simp only at h
  subst h
  exact Tree.amalg_cut vals u.kids _

/-- **An edge cuts the family into two halves joined by the edge's compatibility**: the subtree
below the edge (with the child's value) and the rest (with the parent's value) interact only
through the compatibility of the two values. -/
theorem Tree.fits_edge_join (vals : List α) (c : α → α → Bool) (t : Tree α) (rest : Forest α)
    (p a : α) (ka ra : Labels α) :
    (⟨vals, .cons c t.vals t.kids rest⟩ : Tree α).Fits (p, .cons a ka ra) ↔
      ((a, ka), (p, ra)) ∈ join {x | t.Fits x} {y | (⟨vals, rest⟩ : Tree α).Fits y}
        (fun x y => c y.1 x.1 = true) := by
  simp only [Tree.Fits, Forest.Fits, join, Set.mem_ofPred_eq]
  tauto

end Cascade.TreeFamily

/-! # Join trees of relations -/

namespace Cascade.JoinTree
open Cascade.TreeFamily

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- A forest of relations: each node carries a schema (the coordinates it constrains) and a relation
(a list of tuples). -/
inductive RelForest (K V : Type) where
  | nil : RelForest K V
  | cons (S : List K) (R : List (K → V)) (kids : RelForest K V) (rest : RelForest K V) : RelForest K V

/-- A tree of relations. -/
structure RelTree (K V : Type) where
  S : List K
  R : List (K → V)
  kids : RelForest K V

/-- Two tuples agree on the coordinates shared by the schemas `P` and `S`. -/
def shared (P S : List K) (t t' : K → V) : Bool := P.all (fun k => !(S.contains k) || t k == t' k)

/-- A coordinate a list does not contain is not a member. -/
theorem not_mem_of_contains_false {l : List K} {k : K} (h : l.contains k = false) : k ∉ l := by
  intro hk; rw [List.contains_iff_mem.mpr hk] at h; cases h

/-- Agreement on shared coordinates, as a proposition. -/
theorem shared_iff {P S : List K} {t t' : K → V} : shared P S t t' = true ↔ ∀ k ∈ P, k ∈ S → t k = t' k := by
  simp [shared, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro h k hk hs; rcases h k hk with h | h
    · exact absurd hs h
    · exact h
  · intro h k hk; by_cases hs : k ∈ S
    · exact Or.inr (h k hk hs)
    · exact Or.inl hs

/-- The tree family of a tree of relations: one tuple per relation, neighbouring tuples agreeing on
their shared coordinates. -/
def RelForest.toForest (P : List K) : RelForest K V → Forest (K → V)
  | .nil => .nil
  | .cons S R kids rest => .cons (shared P S) R (kids.toForest S) (rest.toForest P)

/-- The tree family of a tree of relations. -/
def RelTree.toTree (T : RelTree K V) : Tree (K → V) := ⟨T.R, T.kids.toForest T.S⟩

/-- The coordinates of a forest of relations. -/
def RelForest.vars : RelForest K V → List K
  | .nil => []
  | .cons S _ kids rest => S ++ kids.vars ++ rest.vars

/-- `u` restricts, on every schema of the forest, to a tuple of that relation. -/
def RelForest.Sat (u : K → V) : RelForest K V → Prop
  | .nil => True
  | .cons S R kids rest => (∃ t ∈ R, ∀ k ∈ S, t k = u k) ∧ kids.Sat u ∧ rest.Sat u

/-- `u` restricts, on every schema of the tree, to a tuple of that relation. -/
def RelTree.Sat (T : RelTree K V) (u : K → V) : Prop := (∃ t ∈ T.R, ∀ k ∈ T.S, t k = u k) ∧ T.kids.Sat u

/-- **The full join**: the global tuples whose restriction to every schema is a tuple of that
relation. -/
def RelTree.FullJoin (T : RelTree K V) : Set (K → V) := {u | T.Sat u}

/-- **Running intersection**, stated at each node `P` for its subtrees: a coordinate of a subtree
that the node also has belongs to the subtree's root (`vars c ∩ P ⊆ S_c`), and a coordinate shared
by two subtrees belongs to the node (`vars c ∩ vars c' ⊆ P`). -/
def RelForest.rip (P : List K) : RelForest K V → Bool
  | .nil => true
  | .cons S _ kids rest =>
    (S ++ kids.vars).all (fun k => !(P.contains k) || S.contains k) &&
      (S ++ kids.vars).all (fun k => !(rest.vars.contains k) || P.contains k) &&
      kids.rip S && rest.rip P

/-- Running intersection of a tree of relations, checked at every node. -/
abbrev RelTree.RunningIntersection (T : RelTree K V) : Prop := T.kids.rip T.S = true

/-- The schemas of the nodes of a forest, in preorder. -/
def RelForest.schemas : RelForest K V → List (List K)
  | .nil => []
  | .cons S _ kids rest => S :: (kids.schemas ++ rest.schemas)

/-- The schemas of the nodes of a tree, in preorder. -/
def RelTree.schemas (T : RelTree K V) : List (List K) := T.S :: T.kids.schemas

/-- The forest with every relation emptied: same shape, same schemas. -/
def RelForest.blank {W : Type} : RelForest K V → RelForest K W
  | .nil => .nil
  | .cons S _ kids rest => .cons S [] kids.blank rest.blank

omit [DecidableEq K] [DecidableEq V] in
theorem RelForest.vars_blank {W : Type} : ∀ F : RelForest K V, (F.blank : RelForest K W).vars = F.vars
  | .nil => rfl
  | .cons S _ kids rest => by
    simp only [RelForest.blank, RelForest.vars, RelForest.vars_blank kids, RelForest.vars_blank rest]

omit [DecidableEq V] in
/-- **Running intersection reads only the schemas.** -/
theorem RelForest.rip_blank {W : Type} [DecidableEq W] :
    ∀ (P : List K) (F : RelForest K V), (F.blank : RelForest K W).rip P = F.rip P
  | _, .nil => rfl
  | P, .cons S _ kids rest => by
    simp only [RelForest.blank, RelForest.rip, RelForest.vars_blank, RelForest.rip_blank S kids,
      RelForest.rip_blank P rest]

/-- Every tuple of an assignment agrees with `u` on its relation's schema. -/
def RelForest.Agrees (u : K → V) : RelForest K V → Labels (K → V) → Prop
  | .nil, .nil => True
  | .cons S _ kids rest, .cons t kt rt => (∀ k ∈ S, t k = u k) ∧ kids.Agrees u kt ∧ rest.Agrees u rt
  | _, _ => False

/-- The root tuple and every tuple below agree with `u` on their schemas. -/
def RelTree.Agrees (T : RelTree K V) (u : K → V) (s : (K → V) × Labels (K → V)) : Prop :=
  (∀ k ∈ T.S, s.1 k = u k) ∧ T.kids.Agrees u s.2

omit [DecidableEq V] in
/-- **Two relations always have running intersection**: a failure of running intersection needs at
least three relations. -/
theorem RelTree.runningIntersection_two (S S' : List K) (R R' : List (K → V)) :
    (⟨S, R, .cons S' R' .nil .nil⟩ : RelTree K V).RunningIntersection := by
  simp only [RelTree.RunningIntersection, RelForest.rip, RelForest.vars]
  simp [List.all_eq_true]
  exact fun x hx => Or.inr hx

/-- Gluing an assignment into one global tuple: on a coordinate of a subtree, the value glued in
the first subtree mentioning it (its root's tuple on the root's schema); `d` elsewhere. -/
def RelForest.glue (d : K → V) : RelForest K V → Labels (K → V) → K → V
  | .cons S _ kids rest, .cons t kt rt => fun k =>
    if k ∈ S ++ kids.vars then (if k ∈ S then t k else kids.glue d kt k) else rest.glue d rt k
  | _, _ => d

/-- Gluing an assignment of a tree of relations into one global tuple. -/
def RelTree.glue (d : K → V) (T : RelTree K V) (s : (K → V) × Labels (K → V)) : K → V :=
  fun k => if k ∈ T.S then s.1 k else T.kids.glue d s.2 k

/-- **The gluing lemma.**  Under running intersection, a tuple that matches the parent's tuple on
the parent's schema and the forest's glued tuple elsewhere agrees with every tuple of an admissible
assignment of the forest. -/
theorem RelForest.agrees_glue (d : K → V) : ∀ (F : RelForest K V) (P : List K) (tp : K → V)
    (l : Labels (K → V)) (u : K → V), F.rip P = true → (F.toForest P).Fits tp l →
    (∀ k ∈ F.vars, k ∉ P → u k = F.glue d l k) → (∀ k ∈ F.vars, k ∈ P → u k = tp k) → F.Agrees u l
  | .nil, _, _, .nil, _, _, _, _, _ => trivial
  | .nil, _, _, .cons _ _ _, _, _, h, _, _ => h.elim
  | .cons _ _ _ _, _, _, .nil, _, _, h, _, _ => h.elim
  | .cons S R kids rest, P, tp, .cons t kt rt, u, hrip, hfit, hu₁, hu₂ => by
    simp only [RelForest.rip, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.contains_iff_mem] at hrip
    obtain ⟨⟨⟨hi, hii⟩, hk⟩, hr⟩ := hrip
    obtain ⟨-, hsh, hfk, hfr⟩ := hfit
    rw [shared_iff] at hsh
    have hvars : ∀ k, k ∈ S ++ kids.vars → k ∈ (RelForest.cons S R kids rest).vars := by
      intro k hk; simp only [RelForest.vars, List.mem_append] at hk ⊢; tauto
    have hvars' : ∀ k, k ∈ rest.vars → k ∈ (RelForest.cons S R kids rest).vars := by
      intro k hk; simp only [RelForest.vars, List.mem_append]; tauto
    have hroot : ∀ k ∈ S, t k = u k := by
      intro k hkS
      have hk' : k ∈ S ++ kids.vars := List.mem_append_left _ hkS
      by_cases hP : k ∈ P
      · rw [hu₂ k (hvars k hk') hP]; exact (hsh k hP hkS).symm
      · rw [hu₁ k (hvars k hk') hP]; simp [RelForest.glue, hk', hkS]
    refine ⟨hroot, ?_, ?_⟩
    · refine RelForest.agrees_glue d kids S t kt u hk hfk (fun k hkv hkS => ?_) (fun k _ hkS => (hroot k hkS).symm)
      have hk' : k ∈ S ++ kids.vars := List.mem_append_right _ hkv
      have hP : k ∉ P := by
        intro hP
        rcases hi k hk' with h | h
        · exact not_mem_of_contains_false h hP
        · exact hkS h
      rw [hu₁ k (hvars k hk') hP]; simp [RelForest.glue, hk', hkS]
    · refine RelForest.agrees_glue d rest P tp rt u hr hfr (fun k hkv hkP => ?_)
        (fun k hkv hkP => hu₂ k (hvars' k hkv) hkP)
      have hk' : k ∉ S ++ kids.vars := by
        intro hk'
        rcases hii k hk' with h | h
        · exact not_mem_of_contains_false h hkv
        · exact hkP h
      rw [hu₁ k (hvars' k hkv) hkP]; simp [RelForest.glue, hk']

/-- Chosen tuples of an admissible assignment that agree with `u` witness that `u` satisfies every
relation. -/
theorem RelForest.sat_of_agrees : ∀ (F : RelForest K V) (P : List K) (tp : K → V) (l : Labels (K → V))
    (u : K → V), (F.toForest P).Fits tp l → F.Agrees u l → F.Sat u
  | .nil, _, _, _, _, _, _ => trivial
  | .cons _ _ _ _, _, _, .nil, _, h, _ => h.elim
  | .cons S _ kids rest, P, tp, .cons t kt rt, u, ⟨ht, _, hk, hr⟩, ⟨ha, hak, har⟩ =>
    ⟨⟨t, ht, ha⟩, RelForest.sat_of_agrees kids S t kt u hk hak,
      RelForest.sat_of_agrees rest P tp rt u hr har⟩

/-- **Gluing under running intersection.**  Every admissible assignment of a join tree (one tuple
per relation, neighbours agreeing on shared coordinates) glues into a tuple of the full join that
agrees with every chosen tuple on its schema. -/
theorem RelTree.fullJoin_of_fits (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection)
    (s : (K → V) × Labels (K → V)) (hs : T.toTree.Fits s) :
    T.glue d s ∈ T.FullJoin ∧ T.Agrees (T.glue d s) s := by
  obtain ⟨hs₁, hs₂⟩ := hs
  have hroot : ∀ k ∈ T.S, s.1 k = T.glue d s k := by
    intro k hk; simp [RelTree.glue, hk]
  have hag : T.kids.Agrees (T.glue d s) s.2 :=
    RelForest.agrees_glue d T.kids T.S s.1 s.2 _ hT hs₂
      (fun k _ hk => by simp [RelTree.glue, hk]) (fun k _ hk => (hroot k hk).symm)
  exact ⟨⟨⟨s.1, hs₁, hroot⟩, RelForest.sat_of_agrees _ _ _ _ _ hs₂ hag⟩, hroot, hag⟩

/-- A tuple satisfying every relation chooses an admissible assignment agreeing with it. -/
theorem RelForest.fits_of_sat : ∀ (F : RelForest K V) (P : List K) (tp u : K → V),
    (∀ k ∈ P, tp k = u k) → F.Sat u → ∃ l, (F.toForest P).Fits tp l ∧ F.Agrees u l
  | .nil, _, _, _, _, _ => ⟨.nil, trivial, trivial⟩
  | .cons S R kids rest, P, tp, u, hP, ⟨⟨t, ht, htu⟩, hk, hr⟩ => by
    obtain ⟨kt, hkt, hak⟩ := RelForest.fits_of_sat kids S t u htu hk
    obtain ⟨rt, hrt, har⟩ := RelForest.fits_of_sat rest P tp u hP hr
    refine ⟨.cons t kt rt, ⟨ht, ?_, hkt, hrt⟩, htu, hak, har⟩
    rw [shared_iff]
    intro k hk hkS; rw [hP k hk, htu k hkS]

/-- Every tuple of the full join comes from an admissible assignment agreeing with it (no running
intersection needed). -/
theorem RelTree.fits_of_fullJoin (T : RelTree K V) {u : K → V} (hu : u ∈ T.FullJoin) :
    ∃ s, T.toTree.Fits s ∧ T.Agrees u s := by
  obtain ⟨⟨t, ht, htu⟩, hk⟩ := hu
  obtain ⟨l, hl, hal⟩ := RelForest.fits_of_sat T.kids T.S t u htu hk
  exact ⟨(t, l), ⟨ht, hl⟩, htu, hal⟩

/-! ## Relations at a path -/

/-- The `i`-th tree of a forest of relations. -/
def RelForest.nth : RelForest K V → ℕ → Option (RelTree K V)
  | .nil, _ => none
  | .cons S R kids _, 0 => some ⟨S, R, kids⟩
  | .cons _ _ _ rest, i + 1 => rest.nth i

/-- The subtree of relations at a path of child indices. -/
def RelTree.sub (T : RelTree K V) : List ℕ → Option (RelTree K V)
  | [] => some T
  | i :: p => match T.kids.nth i with
    | none => none
    | some U => U.sub p

/-- Translation commutes with indexing. -/
theorem RelForest.nth_toForest : ∀ (F : RelForest K V) (P : List K) (i : ℕ),
    (F.toForest P).nth i = (F.nth i).map (fun U => (shared P U.S, U.toTree))
  | .nil, _, _ => rfl
  | .cons _ _ _ _, _, 0 => rfl
  | .cons _ _ _ rest, P, i + 1 => RelForest.nth_toForest rest P i

/-- Translation commutes with taking subtrees. -/
theorem RelTree.sub_toTree : ∀ (p : List ℕ) (T : RelTree K V), T.toTree.sub p = (T.sub p).map RelTree.toTree
  | [], _ => rfl
  | i :: p, T => by
    simp only [Tree.sub, RelTree.sub, RelTree.toTree]
    rw [RelForest.nth_toForest]
    cases T.kids.nth i with
    | none => rfl
    | some U => exact RelTree.sub_toTree p U

omit [DecidableEq K] [DecidableEq V] in
/-- Agreement passes to the `i`-th tree. -/
theorem RelForest.agrees_nth : ∀ (F : RelForest K V) (i : ℕ) (u : K → V) (l : Labels (K → V))
    (U : RelTree K V) (s : (K → V) × Labels (K → V)),
    F.Agrees u l → F.nth i = some U → l.nth i = some s → U.Agrees u s
  | .nil, _, _, _, _, _, _, h, _ => by simp [RelForest.nth] at h
  | .cons _ _ _ _, _, _, .nil, _, _, h, _, _ => h.elim
  | .cons S R kids rest, 0, u, .cons t kt rt, U, s, ⟨h₁, h₂, _⟩, hU, hs => by
    simp only [RelForest.nth, Option.some.injEq] at hU
    simp only [Labels.nth, Option.some.injEq] at hs
    subst hU; subst hs
    exact ⟨h₁, h₂⟩
  | .cons S R kids rest, i + 1, u, .cons t kt rt, U, s, ⟨_, _, h₃⟩, hU, hs => by
    simp only [RelForest.nth] at hU
    simp only [Labels.nth] at hs
    exact RelForest.agrees_nth rest i u rt U s h₃ hU hs

omit [DecidableEq K] [DecidableEq V] in
/-- Agreement at the node reached by a path. -/
theorem RelTree.agrees_valAt : ∀ (p : List ℕ) (T : RelTree K V) (u : K → V)
    (s : (K → V) × Labels (K → V)) (U : RelTree K V) (t : K → V),
    T.Agrees u s → T.sub p = some U → valAt s p = some t → ∀ k ∈ U.S, t k = u k
  | [], T, u, s, U, t, h, hU, ht => by
    simp only [RelTree.sub, Option.some.injEq] at hU
    simp only [valAt, Option.some.injEq] at ht
    subst hU; subst ht
    exact h.1
  | i :: p, T, u, s, U, t, h, hU, ht => by
    simp only [RelTree.sub] at hU
    simp only [valAt] at ht
    cases hn : T.kids.nth i with
    | none => simp [hn] at hU
    | some U' =>
      rw [hn] at hU
      cases hl : s.2.nth i with
      | none => simp [hl] at ht
      | some s' =>
        rw [hl] at ht
        exact RelTree.agrees_valAt p U' u s' U t (RelForest.agrees_nth _ i u _ U' s' h.2 hn hl) hU ht

omit [DecidableEq K] [DecidableEq V] in
/-- Satisfaction passes to the `i`-th tree. -/
theorem RelForest.sat_nth : ∀ (F : RelForest K V) (i : ℕ) (u : K → V) (U : RelTree K V),
    F.Sat u → F.nth i = some U → U.Sat u
  | .nil, _, _, _, _, h => by simp [RelForest.nth] at h
  | .cons S R kids rest, 0, u, U, ⟨h₁, h₂, _⟩, hU => by
    simp only [RelForest.nth, Option.some.injEq] at hU
    subst hU; exact ⟨h₁, h₂⟩
  | .cons S R kids rest, i + 1, u, U, ⟨_, _, h₃⟩, hU => by
    simp only [RelForest.nth] at hU
    exact RelForest.sat_nth rest i u U h₃ hU

omit [DecidableEq K] [DecidableEq V] in
/-- Satisfaction passes to every subtree. -/
theorem RelTree.sat_sub : ∀ (p : List ℕ) (T : RelTree K V) (u : K → V) (U : RelTree K V),
    T.Sat u → T.sub p = some U → U.Sat u
  | [], T, u, U, h, hU => by
    simp only [RelTree.sub, Option.some.injEq] at hU; subst hU; exact h
  | i :: p, T, u, U, h, hU => by
    simp only [RelTree.sub] at hU
    cases hn : T.kids.nth i with
    | none => simp [hn] at hU
    | some U' =>
      rw [hn] at hU
      exact RelTree.sat_sub p U' u U (RelForest.sat_nth _ i u U' h.2 hn) hU

/-! ## The reduced relation, the full join and global consistency -/

/-- **The reduced relation at a node is the projection of the full join** (running intersection
assumed): a tuple over the node's schema is the restriction of a surviving tuple of the node iff
it is the restriction of a tuple of the full join. -/
theorem RelTree.project_fullJoin (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection)
    {p : List ℕ} {U : RelTree K V} (hp : T.sub p = some U) (w : K → V) :
    (∃ t ∈ T.toTree.feasibleAt p, ∀ k ∈ U.S, t k = w k) ↔ ∃ u ∈ T.FullJoin, ∀ k ∈ U.S, u k = w k := by
  have hs : (T.toTree.sub p).isSome := by rw [RelTree.sub_toTree, hp]; rfl
  constructor
  · rintro ⟨t, ht, htw⟩
    obtain ⟨s, hfit, hval⟩ := (Tree.mem_feasibleAt _ hs t).1 ht
    obtain ⟨hJ, hA⟩ := RelTree.fullJoin_of_fits d T hT s hfit
    refine ⟨T.glue d s, hJ, fun k hk => ?_⟩
    rw [← RelTree.agrees_valAt p T _ s U t hA hp hval k hk]; exact htw k hk
  · rintro ⟨u, hu, huw⟩
    obtain ⟨s, hfit, hA⟩ := RelTree.fits_of_fullJoin T hu
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (valAt_isSome p _ s hfit hs)
    refine ⟨t, (Tree.mem_feasibleAt _ hs t).2 ⟨s, hfit, ht⟩, fun k hk => ?_⟩
    rw [RelTree.agrees_valAt p T u s U t hA hp ht k hk]; exact huw k hk

/-- **Pairwise consistency on the tree edges is global consistency for join trees** (running
intersection assumed): every tuple of every relation is the restriction of a tuple of the full
join. -/
theorem RelTree.extends_of_consistent (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection)
    (hc : T.toTree.Consistent) {p : List ℕ} {U : RelTree K V} (hp : T.sub p = some U)
    {t : K → V} (ht : t ∈ U.R) : ∃ u ∈ T.FullJoin, ∀ k ∈ U.S, u k = t k := by
  have hs : T.toTree.sub p = some U.toTree := by rw [RelTree.sub_toTree, hp]; rfl
  have hf := Tree.feasibleAt_of_consistent _ hc hs ht
  exact (RelTree.project_fullJoin d T hT hp t).1 ⟨t, hf, fun _ _ => rfl⟩

/-- **The projection of the full join onto any relation is that relation** (running intersection
and pairwise consistency on the tree edges assumed). -/
theorem RelTree.projection_eq (d : K → V) (T : RelTree K V) (hT : T.RunningIntersection)
    (hc : T.toTree.Consistent) {p : List ℕ} {U : RelTree K V} (hp : T.sub p = some U) :
    (∀ t ∈ U.R, ∃ u ∈ T.FullJoin, ∀ k ∈ U.S, u k = t k) ∧
      (∀ u ∈ T.FullJoin, ∃ t ∈ U.R, ∀ k ∈ U.S, t k = u k) :=
  ⟨fun _ ht => RelTree.extends_of_consistent d T hT hc hp ht,
    fun u hu => (RelTree.sat_sub p T u U hu hp).1⟩

/-! ## Without running intersection -/

namespace Gap

/-- One coordinate `0`, Boolean values; the tuple with value `b` at every coordinate. -/
def const (b : Bool) : ℕ → Bool := fun _ => b

/-- A path `R₁(0) — R₂() — R₃(0)`: `R₁ = {0 ↦ false}`, `R₂` has the empty schema, `R₃ = {0 ↦ true}`. -/
def tree : RelTree ℕ Bool := ⟨[0], [const false], .cons [] [const false] (.cons [0] [const true] .nil .nil) .nil⟩

/-- **Smallest failure without running intersection.**  Three relations on a path, one coordinate,
one tuple each: every edge is consistent and the tree pass keeps every tuple, but the two ends
disagree on the coordinate the middle does not carry, and the full join is empty. -/
theorem consistent_without_join :
    ¬ tree.RunningIntersection ∧ tree.toTree.Consistent ∧ tree.toTree.feasible.length = 1 ∧
      tree.FullJoin = ∅ := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · simp only [RelTree.toTree, Tree.Consistent, tree, RelForest.toForest, Forest.Consistent]
    decide
  · ext u
    simp only [RelTree.FullJoin, RelTree.Sat, tree, RelForest.Sat, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨t, ht, htu⟩, -, ⟨⟨t', ht', htu'⟩, -, -⟩, -⟩
    simp only [List.mem_singleton] at ht ht'
    subst ht; subst ht'
    have h1 := htu 0 (by simp)
    have h2 := htu' 0 (by simp)
    simp only [const] at h1 h2
    rw [← h1] at h2; exact absurd h2 (by decide)

end Gap

namespace Triangle

/-- A tuple over the coordinates `0, 1, 2`. -/
def tup (x y z : Bool) : ℕ → Bool := fun k => if k = 0 then x else if k = 1 then y else z

/-- `x ≠ y` on `{0, 1}`, `y ≠ z` on `{1, 2}`, `z ≠ x` on `{2, 0}`. -/
def Rxy : List (ℕ → Bool) := [tup false true false, tup true false false]
def Ryz : List (ℕ → Bool) := [tup false false true, tup false true false]
def Rzx : List (ℕ → Bool) := [tup false false true, tup true false false]

/-- The three relations on a path `Rxy — Ryz — Rzx`. -/
def path : RelTree ℕ Bool := ⟨[0, 1], Rxy, .cons [1, 2] Ryz (.cons [2, 0] Rzx .nil .nil) .nil⟩

/-- **A cycle of three is not a join tree.**  On a path every edge is consistent and the tree
pass keeps every tuple, but running intersection fails and the full join is empty — Vorob'ev's
cyclic marginals (`Cascade.Assembly.CyclicMarginals.cyclic`). -/
theorem path_consistent_without_join :
    ¬ path.RunningIntersection ∧ path.toTree.Consistent ∧ path.toTree.feasible.length = 2 ∧
      path.FullJoin = ∅ := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · simp only [RelTree.toTree, Tree.Consistent, path, RelForest.toForest, Forest.Consistent]
    decide
  · ext u
    simp only [RelTree.FullJoin, RelTree.Sat, path, RelForest.Sat, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨t₁, h₁, a₁⟩, ⟨t₂, h₂, a₂⟩, ⟨⟨t₃, h₃, a₃⟩, -, -⟩, -⟩
    have e₁ : t₁ 0 ≠ t₁ 1 := by
      simp only [Rxy, List.mem_cons, List.not_mem_nil, or_false] at h₁
      rcases h₁ with rfl | rfl <;> decide
    have e₂ : t₂ 1 ≠ t₂ 2 := by
      simp only [Ryz, List.mem_cons, List.not_mem_nil, or_false] at h₂
      rcases h₂ with rfl | rfl <;> decide
    have e₃ : t₃ 2 ≠ t₃ 0 := by
      simp only [Rzx, List.mem_cons, List.not_mem_nil, or_false] at h₃
      rcases h₃ with rfl | rfl <;> decide
    rw [a₁ 0 (by simp), a₁ 1 (by simp)] at e₁
    rw [a₂ 1 (by simp), a₂ 2 (by simp)] at e₂
    rw [a₃ 2 (by simp), a₃ 0 (by simp)] at e₃
    exact Cascade.Assembly.CyclicMarginals.cyclic.2.2.2 ⟨u 0, u 1, u 2, e₁, e₂, e₃⟩

theorem schemas_nil {V : Type} (F : RelForest ℕ V) (h : F.schemas.length = 0) : F = .nil := by
  cases F with
  | nil => rfl
  | cons => simp [RelForest.schemas] at h

/-- **A tree with three nodes** is a path rooted at an end, or a root with two children. -/
theorem shape3 {V : Type} (T : RelTree ℕ V) (h : T.schemas.length = 3) :
    ∃ S₁ R₁ S₂ R₂, T.kids = .cons S₁ R₁ (.cons S₂ R₂ .nil .nil) .nil ∨
      T.kids = .cons S₁ R₁ .nil (.cons S₂ R₂ .nil .nil) := by
  obtain ⟨S, R, kids⟩ := T
  cases kids with
  | nil => simp [RelTree.schemas, RelForest.schemas] at h
  | cons S₁ R₁ k r =>
    simp only [RelTree.schemas, RelForest.schemas, List.length_cons, List.length_append] at h
    cases k with
    | nil =>
      cases r with
      | nil => simp [RelForest.schemas] at h
      | cons S₂ R₂ k₂ r₂ =>
        simp only [RelForest.schemas, List.length_nil, List.length_cons, List.length_append] at h
        rw [schemas_nil k₂ (by omega), schemas_nil r₂ (by omega)]
        exact ⟨S₁, R₁, S₂, R₂, Or.inr rfl⟩
    | cons S₂ R₂ k₂ r₂ =>
      simp only [RelForest.schemas, List.length_cons, List.length_append] at h
      rw [schemas_nil k₂ (by omega), schemas_nil r₂ (by omega), schemas_nil r (by omega)]
      exact ⟨S₁, R₁, S₂, R₂, Or.inl rfl⟩

/-- The schemas of the three relations. -/
def schemas3 : List (List ℕ) := [[0, 1], [1, 2], [2, 0]]

/-- Running intersection fails for both shapes with the schemas in the order given. -/
def bothFail : List (List ℕ) → Bool
  | [S, S₁, S₂] =>
    !(RelForest.cons S₁ ([] : List (ℕ → Bool)) (.cons S₂ [] .nil .nil) .nil).rip S &&
      !(RelForest.cons S₁ ([] : List (ℕ → Bool)) .nil (.cons S₂ [] .nil .nil)).rip S
  | _ => true

theorem bothFail_all : ∀ S ∈ schemas3, ∀ S₁ ∈ schemas3, ∀ S₂ ∈ schemas3,
    [S, S₁, S₂].Nodup → bothFail [S, S₁, S₂] = true := by decide

/-- **No tree on the three schemas has running intersection**, whatever its shape, its rooting, the
order of its children and its relations: in each of the six orders of the three schemas, for the
path rooted at an end and for the root with two children, two nodes share a coordinate that a node
between them lacks. -/
theorem no_join_tree {V : Type} [DecidableEq V] (T : RelTree ℕ V) (h : T.schemas.Perm schemas3) :
    ¬ T.RunningIntersection := by
  obtain ⟨S₁, R₁, S₂, R₂, hk | hk⟩ := shape3 T h.length_eq
  all_goals
    obtain ⟨S, R, kids⟩ := T
    simp only at hk
    subst hk
    have hp : [S, S₁, S₂].Perm schemas3 := by simpa [RelTree.schemas, RelForest.schemas] using h
    have hb := bothFail_all S (hp.mem_iff.1 (by simp)) S₁ (hp.mem_iff.1 (by simp))
      S₂ (hp.mem_iff.1 (by simp)) (hp.nodup_iff.2 (by decide))
    simp only [bothFail, Bool.and_eq_true, Bool.not_eq_true'] at hb
    intro hri
    simp only [RelTree.RunningIntersection] at hri
  · rw [← RelForest.rip_blank (W := Bool)] at hri
    simp only [RelForest.blank] at hri
    rw [hb.1] at hri; cases hri
  · rw [← RelForest.rip_blank (W := Bool)] at hri
    simp only [RelForest.blank] at hri
    rw [hb.2] at hri; cases hri

/-- The three rootings at the middle of a path, as instances. -/
example :
    ¬ (⟨[0, 1], Rxy, .cons [1, 2] Ryz .nil (.cons [2, 0] Rzx .nil .nil)⟩ : RelTree ℕ Bool).RunningIntersection ∧
      ¬ (⟨[1, 2], Ryz, .cons [0, 1] Rxy .nil (.cons [2, 0] Rzx .nil .nil)⟩ : RelTree ℕ Bool).RunningIntersection ∧
      ¬ (⟨[2, 0], Rzx, .cons [0, 1] Rxy .nil (.cons [1, 2] Ryz .nil .nil)⟩ : RelTree ℕ Bool).RunningIntersection :=
  ⟨no_join_tree _ (by decide), no_join_tree _ (by decide), no_join_tree _ (by decide)⟩

end Triangle

namespace Reduced

/-- A join tree `R(0,1) — S(1,2)` with `R = {x = y}` and `S = {y = 1, z = 1}`: running intersection
holds; the pass reduces `R` to its one tuple that extends. -/
def tree : RelTree ℕ Bool :=
  ⟨[0, 1], [Triangle.tup false false false, Triangle.tup true true false],
    .cons [1, 2] [Triangle.tup false true true] .nil .nil⟩

theorem reduced :
    tree.RunningIntersection ∧
      (tree.toTree.feasibleAt []).map (fun t => (t 0, t 1)) = [(true, true)] ∧
      (tree.toTree.feasibleAt [0]).map (fun t => (t 1, t 2)) = [(true, true)] := by
  decide

end Reduced

end Cascade.JoinTree
