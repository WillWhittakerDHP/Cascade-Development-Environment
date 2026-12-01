import Form.Identity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Form.Distance — route agreement is equality of the distance profile

The route question `Form.Pres.Ans G S T ℓ` asks for a walk of `1 … ℓ` connections from a leaf of a
referent in `S` to a leaf of a referent in `T`, where a **leaf of `x`** is a leaf whose owner has `x`
among its declared wholes-or-self (`Form.Pres.den`: owned by `x` or by a declared descendant of `x`;
unowned leaves are leaves of no referent).  This module computes exactly what that language observes.

* **Lists reduce to pairs** (`ans_iff_pairRoute`): a route question with lists `S`, `T` is the
  disjunction of the route questions for the pairs `x ∈ S`, `y ∈ T`.
* **The distance profile** (`dist`): for referents `x`, `y`, the least positive number of connections
  of a walk from a leaf of `x` to a leaf of `y`, or `none` when there is no such walk.  The pair question
  with bound `ℓ` holds iff the distance is at most `ℓ` (`pairRoute_iff_dist`).
* **Route agreement is equality of the distance profile** (`agree_route_iff_dist`), for any two leaf
  structures; for completions of a presentation whose declared containment is sound, equality on the
  pairs of declared referents suffices (`agree_route_iff_dist_refs`), since undeclared numbers have no
  leaves (`dist_eq_none_of_not_refs`).
* **Shortening** (`RouteP.shorten`): a route within any bound exists within the number of connections;
  so every finite distance is at most the number of connections (`dist_le_length`).  The profile is
  computed by bounded layered search (`distB`, `distB_eq`), and route agreement of two given completions
  is decided by comparing the computed profiles on declared referents (`routeAgree?`,
  `routeAgree?_eq_some`), which declines inputs outside its class.
-/

namespace Form

/-! ## Shortening routes -/

/-- The leaves reached from a leaf satisfying `S` by a walk of `1 … j` connections. -/
def Reached (E : List Edge) (S : Nat → Prop) (j c : Nat) : Prop :=
  ∃ a k, S a ∧ 1 ≤ k ∧ k ≤ j ∧ Walk E k a c

namespace Reached
variable {E : List Edge} {S : Nat → Prop}

theorem mono {j j' c : Nat} (h : j ≤ j') : Reached E S j c → Reached E S j' c := by
  rintro ⟨a, k, ha, h1, h2, w⟩; exact ⟨a, k, ha, h1, by omega, w⟩

/-- Everything reached is the target of a connection. -/
theorem target {j c : Nat} : Reached E S j c → c ∈ E.map Prod.snd := by
  rintro ⟨a, k, -, h1, -, w⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := w.dst_mem
  exact List.mem_map.2 ⟨(m, c), hm, rfl⟩

/-- If one more connection reaches nothing new, neither do two more. -/
theorem stable_succ {j : Nat} (h : ∀ c, Reached E S (j + 1) c → Reached E S j c) :
    ∀ c, Reached E S (j + 2) c → Reached E S (j + 1) c := by
  rintro c ⟨a, k, ha, h1, h2, w⟩
  by_cases hk : k ≤ j + 1
  · exact ⟨a, k, ha, h1, hk, w⟩
  · obtain rfl : k = j + 2 := by omega
    obtain ⟨m, w', he⟩ := w.unsnoc
    obtain ⟨a', k', ha', h1', h2', w''⟩ := h m ⟨a, j + 1, ha, by omega, le_rfl, w'⟩
    exact ⟨a', k' + 1, ha', by omega, by omega, w''.snoc he⟩

theorem stable_from {j : Nat} (h : ∀ c, Reached E S (j + 1) c → Reached E S j c) :
    ∀ i, j ≤ i → ∀ c, Reached E S (i + 1) c → Reached E S i c := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i _ ih => exact stable_succ ih

/-- Once stable, stable for ever. -/
theorem stable {j : Nat} (h : ∀ c, Reached E S (j + 1) c → Reached E S j c) :
    ∀ i, j ≤ i → ∀ c, Reached E S i c → Reached E S j c := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ h => h
  | succ i hi ih => exact fun c hc => ih c (stable_from h i hi c hc)

/-- **Stabilization within the number of targets** (pigeonhole on the reached sets). -/
theorem exists_stable : ∃ j ≤ (E.map Prod.snd).toFinset.card,
    ∀ c, Reached E S (j + 1) c → Reached E S j c := by
  classical
  by_contra hne
  push Not at hne
  let V := (E.map Prod.snd).toFinset
  let F : Nat → Finset Nat := fun j => V.filter (fun c => Reached E S j c)
  have hcard : ∀ j, j ≤ V.card + 1 → j ≤ (F j).card := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have ih := ih (by omega)
      obtain ⟨c, hc1, hc0⟩ := hne j (Nat.le_of_succ_le_succ hj)
      have hsub : F j ⊂ F (j + 1) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hc1.target, hc1⟩,
            fun h => hc0 (Finset.mem_filter.1 h).2⟩
        · intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨h1, h2.mono (by omega)⟩
      have := Finset.card_lt_card hsub
      omega
  have h1 := hcard (V.card + 1) le_rfl
  have h2 : (F (V.card + 1)).card ≤ V.card := Finset.card_filter_le _ _
  omega

end Reached

/-- **Shortening**: a route within the bound `ℓ` exists iff one exists within `min ℓ |E|`. -/
theorem RouteP.shorten {E : List Edge} {S T : Nat → Prop} {ℓ : Nat} :
    RouteP E S T ℓ ↔ RouteP E S T (min ℓ E.length) := by
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    by_cases hl : ℓ ≤ E.length
    · rw [min_eq_left hl]; exact ⟨a, c, k, ha, hc, h1, h2, w⟩
    · obtain ⟨j, hj, hst⟩ := Reached.exists_stable (E := E) (S := S)
      have hN : (E.map Prod.snd).toFinset.card ≤ E.length :=
        (List.toFinset_card_le _).trans (by simp)
      obtain ⟨a', k', ha', h1', h2', w'⟩ :=
        Reached.stable hst ℓ (by omega) c ⟨a, k, ha, h1, h2, w⟩
      exact ⟨a', c, k', ha', hc, h1', by omega, w'⟩
  · exact RouteP.mono_bound (min_le_left _ _)

namespace Pres
variable {P : Pres}

/-! ## Lists reduce to pairs -/

/-- The route question for one pair of referents: a leaf of `x` reaches a leaf of `y` by
`1 … ℓ` connections. -/
def PairRoute (P : Pres) (G : Comp) (x y ℓ : Nat) : Prop := RouteP G.E (P.den G x) (P.den G y) ℓ

/-- **Lists reduce to pairs.** -/
theorem ans_iff_pairRoute {G : Comp} {S T : List Nat} {ℓ : Nat} :
    P.Ans G S T ℓ ↔ ∃ x ∈ S, ∃ y ∈ T, P.PairRoute G x y ℓ := by
  unfold Ans PairRoute RouteP
  constructor
  · rintro ⟨a, c, k, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, h1, h2, w⟩
    exact ⟨x, hx, y, hy, a, c, k, hdx, hdy, h1, h2, w⟩
  · rintro ⟨x, hx, y, hy, a, c, k, hdx, hdy, h1, h2, w⟩
    exact ⟨a, c, k, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩, h1, h2, w⟩

theorem pairRoute_iff_ans {G : Comp} {x y ℓ : Nat} : P.PairRoute G x y ℓ ↔ P.Ans G [x] [y] ℓ := by
  rw [ans_iff_pairRoute]; simp

/-! ## The distance profile -/

/-- A leaf of `x` reaches a leaf of `y` by exactly `k` connections. -/
def ReachIn (P : Pres) (G : Comp) (x y k : Nat) : Prop :=
  ∃ a c, P.den G x a ∧ P.den G y c ∧ Walk G.E k a c

open Classical in
/-- **The distance profile** of a leaf structure: for referents `x`, `y`, the least positive number of
connections of a walk from a leaf of `x` to a leaf of `y`, and `none` if there is none. -/
noncomputable def dist (P : Pres) (G : Comp) (x y : Nat) : Option Nat :=
  if h : ∃ k, 1 ≤ k ∧ P.ReachIn G x y k then some (Nat.find h) else none

/-- **The pair question is a bound on the distance.** -/
theorem pairRoute_iff_dist {G : Comp} {x y ℓ : Nat} :
    P.PairRoute G x y ℓ ↔ ∃ d, P.dist G x y = some d ∧ d ≤ ℓ := by
  classical
  unfold dist
  split
  · rename_i h
    constructor
    · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
      exact ⟨_, rfl, (Nat.find_min' h ⟨h1, a, c, ha, hc, w⟩).trans h2⟩
    · rintro ⟨d, hd, hdl⟩
      cases hd
      obtain ⟨h1, a, c, ha, hc, w⟩ := Nat.find_spec h
      exact ⟨a, c, _, ha, hc, h1, hdl, w⟩
  · rename_i h
    constructor
    · rintro ⟨a, c, k, ha, hc, h1, -, w⟩; exact absurd ⟨k, h1, a, c, ha, hc, w⟩ h
    · rintro ⟨d, hd, -⟩; cases hd

/-- The distance, when finite, is attained and least. -/
theorem dist_spec {G : Comp} {x y d : Nat} (h : P.dist G x y = some d) :
    1 ≤ d ∧ P.ReachIn G x y d ∧ ∀ k, 1 ≤ k → P.ReachIn G x y k → d ≤ k := by
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := (pairRoute_iff_dist (P := P)).2 ⟨d, h, le_rfl⟩
  refine ⟨?_, ?_, fun k' hk' ⟨a', c', ha', hc', w'⟩ => ?_⟩
  · have hk : k = d := by
      have := (pairRoute_iff_dist (P := P)).1 ⟨a, c, k, ha, hc, h1, le_rfl, w⟩
      obtain ⟨d', hd', hle⟩ := this
      rw [h] at hd'; cases hd'; omega
    omega
  · have := (pairRoute_iff_dist (P := P)).1 ⟨a, c, k, ha, hc, h1, le_rfl, w⟩
    obtain ⟨d', hd', hle⟩ := this
    rw [h] at hd'; cases hd'
    obtain rfl : k = d := by omega
    exact ⟨a, c, ha, hc, w⟩
  · obtain ⟨d', hd', hle⟩ := (pairRoute_iff_dist (P := P)).1 ⟨a', c', k', ha', hc', hk', le_rfl, w'⟩
    rw [h] at hd'; cases hd'; exact hle

theorem dist_eq_none {G : Comp} {x y : Nat} :
    P.dist G x y = none ↔ ∀ k, 1 ≤ k → ¬ P.ReachIn G x y k := by
  classical
  unfold dist
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨k, hk, hr⟩ := h
    exact ⟨k, hk, hr⟩
  · rename_i h
    simp only [true_iff]
    exact fun k hk hr => h ⟨k, hk, hr⟩

/-- Two optional numbers with the same upper bounds are equal. -/
theorem option_eq_of_bounds {o o' : Option Nat}
    (h : ∀ ℓ, (∃ d, o = some d ∧ d ≤ ℓ) ↔ (∃ d, o' = some d ∧ d ≤ ℓ)) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some d' => obtain ⟨d, hd, -⟩ := (h d').2 ⟨d', rfl, le_rfl⟩; cases hd
  | some d =>
    cases o' with
    | none => obtain ⟨d', hd, -⟩ := (h d).1 ⟨d, rfl, le_rfl⟩; cases hd
    | some d' =>
      obtain ⟨e, he, h1⟩ := (h d).1 ⟨d, rfl, le_rfl⟩
      obtain ⟨e', he', h2⟩ := (h d').2 ⟨d', rfl, le_rfl⟩
      cases he; cases he'
      rw [le_antisymm h2 h1]

/-- **A route question is answered by the distance profile.** -/
theorem ans_iff_dist {G : Comp} {S T : List Nat} {ℓ : Nat} :
    P.Ans G S T ℓ ↔ ∃ x ∈ S, ∃ y ∈ T, ∃ d, P.dist G x y = some d ∧ d ≤ ℓ := by
  simp only [ans_iff_pairRoute, pairRoute_iff_dist]

/-- **Route agreement is equality of the distance profile**, for any two leaf structures. -/
theorem agree_route_iff_dist {G H : Comp} :
    Cascade.Agreement.Agree (routeObs P) G H ↔ ∀ x y, P.dist G x y = P.dist H x y := by
  rw [agree_route_iff]
  constructor
  · intro h x y
    apply option_eq_of_bounds
    intro ℓ
    rw [← pairRoute_iff_dist, ← pairRoute_iff_dist, pairRoute_iff_ans, pairRoute_iff_ans]
    exact h _ _ _
  · intro h S T ℓ
    simp only [ans_iff_dist, h]

/-! ## Declared referents suffice -/

/-- In a completion of a presentation with sound containment, only declared referents have leaves. -/
theorem den_mem_refs (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {x a : Nat}
    (ha : a ∈ G.leaves) (hd : P.den G x a) : x ∈ P.refs := by
  obtain ⟨o, ho, hx⟩ := hd
  exact (P.struct_up hs (P.mem_refs_of_isHolder (hG.own a ha o ho).1) hx).1

theorem reachIn_refs (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {x y k : Nat}
    (h : P.ReachIn G x y k) (hk : 1 ≤ k) : x ∈ P.refs ∧ y ∈ P.refs := by
  obtain ⟨a, c, ha, hc, w⟩ := h
  obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := walk_ends w hk
  exact ⟨den_mem_refs hs hG (hG.edges _ hm).1 ha, den_mem_refs hs hG (hG.edges _ hm').2 hc⟩

theorem dist_eq_none_of_not_refs (hs : P.struct = true) {G : Comp} (hG : P.Completes G)
    {x y : Nat} (hxy : x ∉ P.refs ∨ y ∉ P.refs) : P.dist G x y = none := by
  rw [dist_eq_none]
  intro k hk hr
  have := reachIn_refs hs hG hr hk
  rcases hxy with h | h
  · exact h this.1
  · exact h this.2

/-- **Route agreement of completions is equality of the profile on declared referents.** -/
theorem agree_route_iff_dist_refs (hs : P.struct = true) {G H : Comp} (hG : P.Completes G)
    (hH : P.Completes H) :
    Cascade.Agreement.Agree (routeObs P) G H ↔
      ∀ x ∈ P.refs, ∀ y ∈ P.refs, P.dist G x y = P.dist H x y := by
  rw [agree_route_iff_dist]
  refine ⟨fun h x _ y _ => h x y, fun h x y => ?_⟩
  by_cases hx : x ∈ P.refs
  · by_cases hy : y ∈ P.refs
    · exact h x hx y hy
    · rw [dist_eq_none_of_not_refs hs hG (Or.inr hy), dist_eq_none_of_not_refs hs hH (Or.inr hy)]
  · rw [dist_eq_none_of_not_refs hs hG (Or.inl hx), dist_eq_none_of_not_refs hs hH (Or.inl hx)]

/-! ## The profile is bounded and computed -/

/-- **Every finite distance is at most the number of connections.** -/
theorem dist_le_length {G : Comp} {x y d : Nat} (h : P.dist G x y = some d) : d ≤ G.E.length := by
  have hr : P.PairRoute G x y d := (pairRoute_iff_dist).2 ⟨d, h, le_rfl⟩
  have hr' : P.PairRoute G x y (min d G.E.length) := RouteP.shorten.1 hr
  obtain ⟨e, he, hle⟩ := (pairRoute_iff_dist).1 hr'
  rw [h] at he; cases he; omega

/-- The distance profile, computed: the least `k ∈ 1 … |E|` for which the pair question holds. -/
def distB (P : Pres) (G : Comp) (x y : Nat) : Option Nat :=
  ((List.range G.E.length).find? (fun i => P.ansB G [x] [y] (i + 1))).map (· + 1)

/-- **The computed profile is the distance profile** (on completions). -/
theorem distB_eq {G : Comp} (hG : P.Completes G) (x y : Nat) : P.distB G x y = P.dist G x y := by
  have key : ∀ i, P.ansB G [x] [y] (i + 1) = true ↔ ∃ d, P.dist G x y = some d ∧ d ≤ i + 1 := by
    intro i; rw [P.ansB_iff hG, ← pairRoute_iff_ans, pairRoute_iff_dist]
  unfold distB
  cases hd : P.dist G x y with
  | none =>
    have : (List.range G.E.length).find? (fun i => P.ansB G [x] [y] (i + 1)) = none := by
      rw [List.find?_range_eq_none]
      intro i _
      have : ¬ P.ansB G [x] [y] (i + 1) = true := by rw [key, hd]; simp
      simpa using this
    rw [this]; rfl
  | some d =>
    have hd1 := (dist_spec hd).1
    have hdl := dist_le_length hd
    have : (List.range G.E.length).find? (fun i => P.ansB G [x] [y] (i + 1)) = some (d - 1) := by
      rw [List.find?_range_eq_some]
      refine ⟨(key _).2 ⟨d, hd, by omega⟩, List.mem_range.2 (by omega), fun j hj => ?_⟩
      have : ¬ P.ansB G [x] [y] (j + 1) = true := by
        rw [key, hd]; rintro ⟨d', hd', hle⟩; cases hd'; omega
      simpa using this
    rw [this]; simp only [Option.map_some, Option.some.injEq]; omega

/-- **Deciding route agreement of two given completions**: `none` (declined) unless `P` has sound
containment and both structures are completions of `P`; otherwise the comparison of the computed
profiles on the declared referents. -/
def routeAgree? (P : Pres) (G H : Comp) : Option Bool :=
  if P.struct && P.completesB G && P.completesB H then
    some (P.refs.all (fun x => P.refs.all (fun y => P.distB G x y == P.distB H x y)))
  else none

/-- **Correctness of the route-agreement test.** -/
theorem routeAgree?_eq_some {G H : Comp} {b : Bool} :
    P.routeAgree? G H = some b ↔
      P.struct = true ∧ P.Completes G ∧ P.Completes H ∧
        (b = true ↔ Cascade.Agreement.Agree (routeObs P) G H) := by
  unfold routeAgree?
  by_cases hc : (P.struct && P.completesB G && P.completesB H) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hs, hG⟩, hH⟩ := hc
    have hG' := (P.completesB_iff G).1 hG
    have hH' := (P.completesB_iff H).1 hH
    have e : (P.refs.all (fun x => P.refs.all (fun y => P.distB G x y == P.distB H x y))) = true ↔
        ∀ x ∈ P.refs, ∀ y ∈ P.refs, P.dist G x y = P.dist H x y := by
      simp [List.all_eq_true, distB_eq hG', distB_eq hH']
    rw [agree_route_iff_dist_refs hs hG' hH', ← e]
    simp only [Option.some.injEq, hs, hG', hH', true_and]
    cases b <;> simp
  · rw [ite_eq_right hc]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hs, hG, hH, -⟩
    apply hc
    simp [hs, (P.completesB_iff G).2 hG, (P.completesB_iff H).2 hH]

end Pres
end Form
