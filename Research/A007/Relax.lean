import Cascade.Assembly.JoinTree

/-!
# A007 — "relax, don't delete": withdrawing a window changes its constraint, not its scope

Setting: the adopted join trees of relations `Cascade.JoinTree.RelTree` (release 1.0.1).  A node
carries a schema `S : List K` and a relation `R : List (K → V)` (a finite list of global tuples, read
on `S` only: `Sat` asks for some `t ∈ R` agreeing with `u` on `S`).

* Nodes are addressed by paths of child indices, exactly as `RelTree.sub` reads them.  A withdrawal
  is a Boolean marker `D : List ℕ → Bool` on paths (`D p = true`: the node at `p` is withdrawn).
* Because relations are finite lists, "the full relation on `S`" is *supplied*: a function
  `full : List K → List (K → V)` with the covering hypothesis `Covers full`
  (every global tuple agrees on `S` with some member of `full S`).  `allTuples` builds such a list
  from a list of all values (`allTuples_covers`).
* `relax full D T` replaces the relation of every withdrawn node by `full S`, keeping every schema
  and the shape.
* `J D T` is the set of global tuples satisfying the relation of every *non-withdrawn* node; it is
  stated through `RelTree.sub`, independently of `relax`.
-/

namespace Research.A007.Relax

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

/-- **Relaxation**: every withdrawn node (`D p = true`) keeps its schema and gets the full relation. -/
def relax (full : List K → List (K → V)) (D : List ℕ → Bool) (T : RelTree K V) : RelTree K V :=
  ⟨T.S, if D [] then full T.S else T.R, relaxF full (fun j q => D (j :: q)) T.kids⟩

/-- **J(D)**: global tuples satisfying the relation of every node that is not withdrawn. -/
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

/-- Relaxation keeps every schema, in preorder (hence the scheme). -/
theorem schemas_relax (full : List K → List (K → V)) (D : List ℕ → Bool) (T : RelTree K V) :
    (relax full D T).schemas = T.schemas := by
  simp only [relax, RelTree.schemas, schemas_relaxF]

/-- **Target 2.** Relaxation keeps running intersection (it reads only the schemas). -/
theorem relax_runningIntersection [DecidableEq K] (full : List K → List (K → V)) (D : List ℕ → Bool)
    (T : RelTree K V) (hT : T.RunningIntersection) : (relax full D T).RunningIntersection := by
  have h := RelForest.rip_blank (W := Unit) T.S (relaxF full (fun j q => D (j :: q)) T.kids)
  rw [blank_relaxF, RelForest.rip_blank] at h
  show (relaxF full (fun j q => D (j :: q)) T.kids).rip T.S = true
  rw [← h]; exact hT

/-- …and in fact running intersection of the relaxed tree is *equivalent* to that of the original. -/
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

/-- The full join is node-by-node satisfaction over every path (no running intersection needed). -/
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

/-- Withdrawing nothing: `J` is the full join. -/
theorem J_none (T : RelTree K V) : J (fun _ => false) T = T.FullJoin := by
  ext u; simp only [J, Set.mem_ofPred_eq, forall_const]; exact (mem_fullJoin_iff T u).symm

/-- **Target 3.** With a covering `full`, the full join of the relaxed tree is `J D T`. -/
theorem fullJoin_relax (full : List K → List (K → V)) (hfull : Covers full) (D : List ℕ → Bool)
    (T : RelTree K V) : (relax full D T).FullJoin = J D T := by
  ext u
  rw [mem_fullJoin_iff]
  constructor
  · intro h p U hp hD
    have := h p (relax full (fun q => D (p ++ q)) U) (by rw [sub_relax, hp]; rfl)
    simpa [NodeSat, relax, hD] using this
  · intro h p U' hp
    rw [sub_relax] at hp
    cases hs : T.sub p with
    | none => simp [hs] at hp
    | some U =>
      simp only [hs, Option.map_some, Option.some.injEq] at hp
      subst hp
      by_cases hD : D p = true
      · simpa [NodeSat, relax, hD] using hfull U.S u
      · have := h p U hs (by simpa using hD)
        simpa [NodeSat, relax, hD] using this

/-- **Target 4.** Exactness at every node, withdrawn or not: under running intersection of the
*original* tree, the feasible tuples of the relaxed tree at node `p` project, on that node's schema,
exactly onto `J D T`. -/
theorem exact_at_withdrawn [DecidableEq K] [DecidableEq V] (d : K → V)
    (full : List K → List (K → V)) (hfull : Covers full) (D : List ℕ → Bool)
    (T : RelTree K V) (hT : T.RunningIntersection) {p : List ℕ} {U : RelTree K V}
    (hp : T.sub p = some U) (w : K → V) :
    (∃ t ∈ (relax full D T).toTree.feasibleAt p, ∀ k ∈ U.S, t k = w k) ↔
      ∃ u ∈ J D T, ∀ k ∈ U.S, u k = w k := by
  have hp' : (relax full D T).sub p = some (relax full (fun q => D (p ++ q)) U) := by
    rw [sub_relax, hp]; rfl
  have := RelTree.project_fullJoin d (relax full D T) (relax_runningIntersection full D T hT) hp' w
  rw [fullJoin_relax full hfull D T] at this
  exact this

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

/-- With a list containing every value, `allTuples` is a covering full relation. -/
theorem covers_allTuples [DecidableEq K] (vals : List V) (hv : ∀ v, v ∈ vals) (d : K → V) :
    Covers (allTuples vals d) :=
  fun S u => allTuples_covers vals d S u (fun k _ => hv (u k))

/-! ## Target 5: α-acyclicity is not hereditary under deleting a hyperedge -/

namespace Scheme

open Cascade.JoinTree.Triangle

/-- The scheme `{0,1,2}, {0,1}, {1,2}, {2,0}` as a star: the big edge at the root, the three
pairs as its children.  Relations are irrelevant to running intersection; here the triangle
inequalities at the pairs and nothing at the root. -/
def star (R : List (ℕ → Bool)) : RelTree ℕ Bool :=
  ⟨[0, 1, 2], R, .cons [0, 1] Rxy .nil (.cons [1, 2] Ryz .nil (.cons [2, 0] Rzx .nil .nil))⟩

/-- **The four-edge scheme has a join tree** (the star, for any relation at its root). -/
theorem star_runningIntersection (R : List (ℕ → Bool)) : (star R).RunningIntersection := by
  simp only [star, RelTree.RunningIntersection]; decide

/-- **Deleting the edge `{0,1,2}` leaves a scheme with no join tree**: no tree, of any shape,
rooting or order, whose three nodes carry `{0,1}, {1,2}, {2,0}` has running intersection
(the release's `Cascade.JoinTree.Triangle.no_join_tree`). -/
theorem not_hereditary :
    (star []).RunningIntersection ∧
      ∀ T : RelTree ℕ Bool, T.schemas.Perm schemas3 → ¬ T.RunningIntersection :=
  ⟨star_runningIntersection [], fun T h => no_join_tree T h⟩

/-- Relaxing instead of deleting: withdrawing the root `{0,1,2}` keeps the star, hence running
intersection. -/
theorem relax_root_runningIntersection (full : List ℕ → List (ℕ → Bool)) :
    (relax full (fun p => p == []) (star [])).RunningIntersection :=
  relax_runningIntersection full _ _ (star_runningIntersection [])

/-- The full relation over Booleans. -/
def fullB : List ℕ → List (ℕ → Bool) := allTuples [false, true] (fun _ => false)

theorem covers_fullB : Covers fullB :=
  covers_allTuples [false, true] (by intro v; cases v <;> simp) _

/-- Withdrawn root, relaxed: the tree pass at the (withdrawn) root finds no feasible tuple, as
exactness says it must since `J` (the triangle of inequalities) is empty.  Contrast the release's
`Triangle.path_consistent_without_join`, where the three pairs on a path keep two tuples. -/
theorem relaxed_root_feasible_empty :
    ((relax fullB (fun p => p == []) (star [])).toTree.feasibleAt []) = [] := by
  decide

/-- The same, as `J`: the withdrawn-root `J` of the star is empty. -/
theorem J_star_empty : J (fun p => p == []) (star []) = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  have h := (exact_at_withdrawn (fun _ => false) fullB covers_fullB (fun p => p == []) (star [])
    (star_runningIntersection []) (p := []) (U := star []) rfl u).2 ⟨u, hu, fun _ _ => rfl⟩
  rw [relaxed_root_feasible_empty] at h
  simp at h

end Scheme

/-! ## Boundary: the covering hypothesis does work -/

namespace Boundary

/-- One node, schema `{0}`, relation `{0 ↦ false}`. -/
def one : RelTree ℕ Bool := ⟨[0], [fun _ => false], .nil⟩

/-- Withdrawing the only node and "relaxing" to the empty list (not covering): the relaxed full
join is empty, while `J` (no constraint left) is everything. -/
theorem fullJoin_relax_needs_covers :
    (relax (fun _ => []) (fun _ => true) one).FullJoin = ∅ ∧ J (fun _ => true) one = Set.univ := by
  constructor
  · ext u
    simp [RelTree.FullJoin, RelTree.Sat, relax, one]
  · ext u
    simp [J]

end Boundary

end Research.A007.Relax
