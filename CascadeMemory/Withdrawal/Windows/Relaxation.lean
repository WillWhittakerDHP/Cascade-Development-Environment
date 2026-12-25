import Cascade.Assembly.JoinTree

/-!
# Relaxing a withdrawn node of a join tree

The trees are the join trees of relations `Cascade.JoinTree.RelTree`.  A node carries a schema `S : List K` and a
relation `R : List (K → V)`, a finite list of global tuples read on `S` only: `Sat` asks for some `t ∈ R` agreeing with
`u` on `S`.

* Nodes are addressed by paths of child indices, as `RelTree.sub` reads them.  A withdrawal is a Boolean marker
  `D : List ℕ → Bool` on paths (`D p = true`: the node at `p` is withdrawn).
* `full : List K → List (K → V)` supplies a relation for each schema.  `Covers full` says that every global tuple agrees
  on `S` with some member of `full S`.  `allTuples` builds such lists from a list of all values (`covers_allTuples`).
* `relax full D T` replaces the relation of every withdrawn node by `full S`, keeping every schema and the shape.
* `J D T` is the set of global tuples satisfying the relation of every node that is not withdrawn.

Relaxing keeps running intersection, which reads only the schemas (`relax_runningIntersection_iff`).  Whatever relations
are supplied, the full join of the relaxed tree is `J D T` cut down by them at the withdrawn nodes
(`fullJoin_relax_eq`), and if the original tree has running intersection the pass is exact for this set at every node,
withdrawn or not (`feasibleAt_relax_iff`).  With a covering `full` the set is `J D T` (`fullJoin_relax`,
`exact_at_withdrawn`), and this holds for every tree and marker only if `full` covers (`fullJoin_relax_iff`): for a tree
of one node, withdrawn, iff the list at its schema does (`fullJoin_relax_one_iff`).  Deleting the node instead can leave
schemas that no join tree carries (`Scheme.not_hereditary`).
-/

namespace Cascade.Withdrawal.Windows.Relaxation

open Cascade.JoinTree Cascade.TreeFamily

variable {K V : Type}

/-! ## Definitions -/

/-- `u` satisfies the node's own relation (on the node's schema). -/
def NodeSat (U : RelTree K V) (u : K → V) : Prop := ∃ t ∈ U.R, ∀ k ∈ U.S, t k = u k

/-- `full S` contains, for every global tuple, one agreeing with it on `S`: a full relation over `S`. -/
def Covers (full : List K → List (K → V)) : Prop := ∀ (S : List K) (u : K → V), ∃ t ∈ full S, ∀ k ∈ S, t k = u k

/-- Relaxing a forest.  `D j q` is the marker of the node at relative path `q` inside the `j`-th tree. -/
def relaxF (full : List K → List (K → V)) : (ℕ → List ℕ → Bool) → RelForest K V → RelForest K V
  | _, .nil => .nil
  | D, .cons S R kids rest =>
    .cons S (if D 0 [] then full S else R) (relaxF full (fun j q => D 0 (j :: q)) kids)
      (relaxF full (fun j q => D (j + 1) q) rest)

/-- Relaxation: every withdrawn node (`D p = true`) keeps its schema and gets the full relation. -/
def relax (full : List K → List (K → V)) (D : List ℕ → Bool) (T : RelTree K V) : RelTree K V :=
  ⟨T.S, if D [] then full T.S else T.R, relaxF full (fun j q => D (j :: q)) T.kids⟩

/-- Global tuples satisfying the relation of every node that is not withdrawn.  The carrier is all of `K → V`, as in
`Windows.J` with `Γ = Set.univ`. -/
def J (D : List ℕ → Bool) (T : RelTree K V) : Set (K → V) :=
  {u | ∀ (p : List ℕ) (U : RelTree K V), T.sub p = some U → D p = false → NodeSat U u}

/-! ## Shape and schemas are kept -/

theorem blank_relaxF (full : List K → List (K → V)) {W : Type} :
    ∀ (D : ℕ → List ℕ → Bool) (F : RelForest K V),
      ((relaxF full D F).blank : RelForest K W) = F.blank
  | _, .nil => rfl
  | D, .cons S R kids rest => by
    simp only [relaxF, RelForest.blank, blank_relaxF full _ kids, blank_relaxF full _ rest]

theorem schemas_relaxF (full : List K → List (K → V)) :
    ∀ (D : ℕ → List ℕ → Bool) (F : RelForest K V), (relaxF full D F).schemas = F.schemas
  | _, .nil => rfl
  | D, .cons S R kids rest => by
    simp only [relaxF, RelForest.schemas, schemas_relaxF full _ kids, schemas_relaxF full _ rest]

theorem schemas_relax (full : List K → List (K → V)) (D : List ℕ → Bool) (T : RelTree K V) :
    (relax full D T).schemas = T.schemas := by
  simp only [relax, RelTree.schemas, schemas_relaxF]

theorem relax_runningIntersection_iff [DecidableEq K] (full : List K → List (K → V))
    (D : List ℕ → Bool) (T : RelTree K V) :
    (relax full D T).RunningIntersection ↔ T.RunningIntersection := by
  have h := RelForest.rip_blank (W := Unit) T.S (relaxF full (fun j q => D (j :: q)) T.kids)
  rw [blank_relaxF, RelForest.rip_blank] at h
  show (relaxF full (fun j q => D (j :: q)) T.kids).rip T.S = true ↔ _
  rw [← h]

/-! ## Subtrees of the relaxed tree -/

theorem nth_relaxF (full : List K → List (K → V)) :
    ∀ (D : ℕ → List ℕ → Bool) (F : RelForest K V) (i : ℕ),
      (relaxF full D F).nth i = (F.nth i).map (relax full (D i))
  | _, .nil, _ => rfl
  | D, .cons S R kids rest, 0 => rfl
  | D, .cons S R kids rest, i + 1 => by
    simp only [relaxF, RelForest.nth]
    exact nth_relaxF full (fun j q => D (j + 1) q) rest i

theorem sub_relax (full : List K → List (K → V)) :
    ∀ (p : List ℕ) (D : List ℕ → Bool) (T : RelTree K V),
      (relax full D T).sub p = (T.sub p).map (relax full (fun q => D (p ++ q)))
  | [], D, T => by simp [RelTree.sub]
  | i :: p, D, T => by
    simp only [RelTree.sub]
    have h := nth_relaxF full (fun j q => D (j :: q)) T.kids i
    simp only [relax] at h ⊢
    rw [h]
    cases T.kids.nth i with
    | none => rfl
    | some U =>
      simp only [Option.map_some]
      rw [sub_relax full p (fun q => D (i :: q)) U]
      rfl

/-! ## The full join, node by node -/

theorem forest_sat_of (u : K → V) : ∀ (F : RelForest K V),
    (∀ (i : ℕ) (q : List ℕ) (U : RelTree K V), (F.nth i).bind (fun W => W.sub q) = some U → NodeSat U u) →
      F.Sat u
  | .nil, _ => trivial
  | .cons S R kids rest, h => by
    refine ⟨h 0 [] ⟨S, R, kids⟩ rfl, forest_sat_of u kids (fun i q U hU => ?_),
      forest_sat_of u rest (fun i q U hU => h (i + 1) q U hU)⟩
    apply h 0 (i :: q) U
    simp only [RelForest.nth, Option.bind_some, RelTree.sub]
    cases hn : kids.nth i with
    | none => simp [hn] at hU
    | some W => simpa [hn] using hU

theorem mem_fullJoin_iff (T : RelTree K V) (u : K → V) :
    u ∈ T.FullJoin ↔ ∀ (p : List ℕ) (U : RelTree K V), T.sub p = some U → NodeSat U u := by
  constructor
  · intro hu p U hp; exact (RelTree.sat_sub p T u U hu hp).1
  · intro h
    refine ⟨h [] T rfl, forest_sat_of u T.kids (fun i q U hU => h (i :: q) U ?_)⟩
    simp only [RelTree.sub]
    cases hn : T.kids.nth i with
    | none => simp [hn] at hU
    | some W => simpa [hn] using hU

theorem J_none (T : RelTree K V) : Relaxation.J (fun _ => false) T = T.FullJoin := by
  ext u; simp only [Relaxation.J, Set.mem_ofPred_eq, forall_const]; exact (mem_fullJoin_iff T u).symm

theorem fullJoin_relax_eq {rel : List K → List (K → V)} {D : List ℕ → Bool} {T : RelTree K V} :
    (relax rel D T).FullJoin =
      {u ∈ Relaxation.J D T | ∀ p U, T.sub p = some U → D p = true → ∃ t ∈ rel U.S, ∀ k ∈ U.S, t k = u k} := by
  ext u
  simp only [mem_fullJoin_iff, sub_relax, Option.map_eq_some_iff, forall_exists_index, and_imp, Relaxation.J,
    Set.mem_ofPred_eq, ← forall_and]
  refine forall_congr' fun p => ⟨fun h U hU => ?_, fun h _ U hU e => ?_⟩
  · have := h _ U hU rfl
    constructor <;> intro hD <;> simpa [NodeSat, relax, hD] using this
  · subst e
    cases hD : D p
    · simpa [NodeSat, relax, hD] using (h U hU).1 hD
    · simpa [NodeSat, relax, hD] using (h U hU).2 hD

theorem feasibleAt_relax_iff [DecidableEq K] [DecidableEq V] {rel : List K → List (K → V)} {D : List ℕ → Bool}
    {T : RelTree K V} (hT : T.RunningIntersection) {p : List ℕ} {U : RelTree K V} (hp : T.sub p = some U) (w : K → V) :
    (∃ t ∈ (relax rel D T).toTree.feasibleAt p, ∀ k ∈ U.S, t k = w k) ↔
      ∃ u ∈ Relaxation.J D T, (∀ p U, T.sub p = some U → D p = true → ∃ t ∈ rel U.S, ∀ k ∈ U.S, t k = u k) ∧
        ∀ k ∈ U.S, u k = w k := by
  have := RelTree.project_fullJoin w _ ((relax_runningIntersection_iff rel D T).2 hT) (by rw [sub_relax, hp]; rfl) w
  rw [fullJoin_relax_eq] at this
  exact this.trans (exists_congr fun _ => and_assoc)

theorem fullJoin_relax (full : List K → List (K → V)) (hfull : Covers full) (D : List ℕ → Bool)
    (T : RelTree K V) : (relax full D T).FullJoin = Relaxation.J D T :=
  fullJoin_relax_eq.trans (Set.sep_eq_self_iff_mem_true.2 fun u _ _ U _ _ => hfull U.S u)

theorem fullJoin_relax_one_iff {full : List K → List (K → V)} (S : List K) (R : List (K → V)) :
    (relax full (fun _ => true) ⟨S, R, .nil⟩).FullJoin = Relaxation.J (fun _ => true) ⟨S, R, .nil⟩ ↔
      ∀ u : K → V, ∃ t ∈ full S, ∀ k ∈ S, t k = u k := by
  have hJ (u : K → V) : u ∈ Relaxation.J (fun _ => true) (⟨S, R, .nil⟩ : RelTree K V) := fun p U _ hD => by simp at hD
  rw [fullJoin_relax_eq, Set.sep_eq_self_iff_mem_true]
  refine ⟨fun h u => h u (hJ u) [] _ rfl rfl, fun h u _ p U hU _ => ?_⟩
  cases p with
  | nil => obtain rfl : _ = U := Option.some.inj hU; exact h u
  | cons i q => simp [RelTree.sub, RelForest.nth] at hU

theorem fullJoin_relax_iff {full : List K → List (K → V)} :
    (∀ D (T : RelTree K V), (relax full D T).FullJoin = Relaxation.J D T) ↔ Covers full :=
  ⟨fun h S => (fullJoin_relax_one_iff S []).1 (h _ _), fun h => fullJoin_relax full h⟩

theorem exact_at_withdrawn [DecidableEq K] [DecidableEq V]
    (full : List K → List (K → V)) (hfull : Covers full) (D : List ℕ → Bool)
    (T : RelTree K V) (hT : T.RunningIntersection) {p : List ℕ} {U : RelTree K V}
    (hp : T.sub p = some U) (w : K → V) :
    (∃ t ∈ (relax full D T).toTree.feasibleAt p, ∀ k ∈ U.S, t k = w k) ↔
      ∃ u ∈ Relaxation.J D T, ∀ k ∈ U.S, u k = w k := by
  rw [feasibleAt_relax_iff hT hp]
  exact exists_congr fun u => and_congr_right fun _ => and_iff_right fun _ U _ _ => hfull U.S u

/-! ## A full relation from a list of all values -/

/-- All tuples over `S` with values from `vals`, equal to `d` off `S`. -/
def allTuples [DecidableEq K] (vals : List V) (d : K → V) : List K → List (K → V)
  | [] => [d]
  | k :: S => (allTuples vals d S).flatMap (fun t => vals.map (fun v => Function.update t k v))

theorem allTuples_covers [DecidableEq K] (vals : List V) (d : K → V) :
    ∀ (S : List K) (u : K → V), (∀ k ∈ S, u k ∈ vals) →
      ∃ t ∈ allTuples vals d S, ∀ k ∈ S, t k = u k
  | [], _, _ => ⟨d, by simp [allTuples]⟩
  | k :: S, u, hu => by
    obtain ⟨t, ht, htu⟩ := allTuples_covers vals d S u (fun k' hk' => hu k' (by simp [hk']))
    refine ⟨Function.update t k (u k), ?_, ?_⟩
    · simp only [allTuples, List.mem_flatMap, List.mem_map]
      exact ⟨t, ht, u k, hu k (by simp), rfl⟩
    · intro k' hk'
      by_cases e : k' = k
      · subst e; simp
      · rw [Function.update_of_ne e]
        exact htu k' (by simpa [e] using hk')

theorem covers_allTuples [DecidableEq K] (vals : List V) (hv : ∀ v, v ∈ vals) (d : K → V) :
    Covers (allTuples vals d) :=
  fun S u => allTuples_covers vals d S u (fun k _ => hv (u k))

/-! ## Deleting a hyperedge can destroy α-acyclicity -/

namespace Scheme

open Cascade.JoinTree.Triangle

/-- The scheme `{0,1,2}, {0,1}, {1,2}, {2,0}` as a star: the big edge at the root, the three
pairs as its children.  The relations are `x ≠ y`, `y ≠ z`, `z ≠ x` at the pairs and `R` at the root. -/
def star (R : List (ℕ → Bool)) : RelTree ℕ Bool :=
  ⟨[0, 1, 2], R, .cons [0, 1] Rxy .nil (.cons [1, 2] Ryz .nil (.cons [2, 0] Rzx .nil .nil))⟩

theorem star_runningIntersection (R : List (ℕ → Bool)) : (star R).RunningIntersection := by
  simp only [star, RelTree.RunningIntersection]; decide

theorem not_hereditary :
    (star []).RunningIntersection ∧
      ∀ T : RelTree ℕ Bool, T.schemas.Perm schemas3 → ¬ T.RunningIntersection :=
  ⟨star_runningIntersection [], fun T h => no_join_tree T h⟩

end Scheme

end Cascade.Withdrawal.Windows.Relaxation
