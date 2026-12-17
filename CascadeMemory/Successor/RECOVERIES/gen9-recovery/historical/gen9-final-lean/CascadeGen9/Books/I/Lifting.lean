import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Joins
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Coarse

/-!
# Book I · Routes over a family of accounts, and lifting across a grain (2March03 candidate)

STATUS: 2March03 Steward construction, proposed, **not seated**. Additive to the accepted 1March06
candidate: no earlier Book I declaration is changed. Placed in Book I because every statement uses
only Book I and pinned concepts (a family of accounts, a per-account step relation, a grain map, the
four verdicts); Book II `Routes` calls it for named organizational relations.

## Question

A *route* is composed of steps **within one complete account**. Given a family of accounts, what does
a route claim across the family assert, and when may a route at a coarse grain (or one assembled from
overlapping accounts) be lifted to a route at the fine grain without combining witnesses that no single
compatible account carries together?

## Inherited material actually called

* Book I `Summaries`: `PathIn`, `PossibleRoute`, `EveryRoute`, `ParticularRoute`, `Pooled`, `Common`,
  the separating controls `Examples.pooled_false_route`, `Examples.every_not_particular`,
  `Examples.possible_not_every`, and `Adequate`/`adequate_of_factors`.
* Book I `Joins`: `ReachSummary` and its adequacy for possible/every routes; `JointImage`.
* Book I `Coarse.route_projects` (the sound projection) and `Grain.ReconstructedRoute`.
* Pinned `Cascade.Coarsening`: `FiberConnected` (fine points with one coarse image are joined by a fine
  chain), `push_reflTransGen_trans_of_fiberConnected` (two coarse-witnessed fine chains join at a shared
  whole) and `push_of_reflTransGen`. The one-account lifting theory is the pinned one; it is called, not
  re-proved.
* Book I `Records.qualify`, `Grain.transGen_closed`.

## Account

1. **Account–route pairs** (`RoutePairs`). A route claim is read from the set of compatible pairs
   (account, intermediates) — each route keeps its account and endpoints. The three Book I route
   notions are exactly: the pair set is nonempty (`possibleRoute_iff_pairs`); every account of an
   inhabited family occurs in it (`everyRoute_iff_pairs`); one list of intermediates occurs with every
   account of an inhabited family (`particularRoute_iff_pairs`). On an **empty family** the pair set is
   empty, no Book I route verdict holds, and the unguarded "every account has a route" holds vacuously
   (`empty_family`). Inhabitation is therefore part of each verdict.
2. **Union of edges.** A route through the pooled edges is a possible route under a separately
   stated **joint-realizability premise** (sufficient; not shown necessary) (`JointlyDominated`: any two compatible accounts are both
   contained in a compatible account) — `possibleRoute_of_pooled`. Without that premise the pooled
   route is not licensed (Book I `Summaries.Examples.pooled_false_route`; the split family is not jointly
   dominated, `Examples.split_not_dominated`).
3. **Restriction by a record** (`pairs_qualify`, `possibleRoute_of_qualify`, `everyRoute_qualify`):
   restriction intersects the pair set; a possible route can be lost; an every-route verdict survives on
   an inhabited restriction. **Summary retention:** to certify route queries *after* any record from an
   observation class, it **suffices** to keep each account's record value together with its
   reachability (`RecordReach`, a Book I `Joins.JointImage`; `recordReach_adequate_possible`,
   `recordReach_adequate_every`), and the Book I `Joins.ReachSummary` alone does **not** suffice
   (`Examples.reach_not_adequate_after_record`). Necessity of the joint image in general is not claimed.
4. **Projection and lifting across a grain** (`π : C → B`, coarse relation `Relation.Map s π π`).
   Projection is sound (Book I `Coarse.route_projects`). Lifting is conditional: within one account,
   under the pinned `FiberConnected π s` premise, a coarse route of any length (any number of successive
   joins) gives a fine chain between *some* member of its first whole and *some* member of its last
   (`lift_of_fiberConnected`) — not between bearers a query names — i.e. a
   Book I `Grain.ReconstructedRoute` (`reconstructed_of_fiberConnected`). At family level the premise
   and the coarse route must be **in the same account**: `possible_lift`, `every_lift`. A coarse route
   whose legs, or whose fiber links, are realized only in *different* accounts is not lifted:
   `Examples.legs_in_different_accounts` (each of three coarse legs over two successive joins is
   possible, no account has a coarse route, the pooled fine edges contain a route, no account has a fine
   route) and `Examples.borrowed_link` (the coarse route is in one account, the needed fiber link only in
   another; in the pooled relation the two contacts of `V` reach each other; no account has the fine
   route). Within one account,
   the second of two joins can be the first obstruction (`Examples.second_join_obstructs`), and a link
   there restores the lift (`Examples.both_joins_linked`).
   **Route-local decomposition (what a case can actually warrant).** `FiberConnected` asks every pair of
   a whole's members to reach each other in both directions; no directed relation on a whole with two
   members can meet it (case `OvenFeed.oven_not_fiberConnected`), and even when it holds the lift joins
   only some member pair. `JoinChain` is **not a weaker sufficient premise**: a join chain exists exactly
   when a fine route does (`route_iff_joinChain`). Its value is a *decomposition* of a fine route, in one
   account, into separately warrantable links: the crossing steps and, at each join, a chain
   from the arriving to the departing contact; `GrainJoinChain π` adds that each join's two contacts lie
   in one whole (only the contacts: the chain between them may leave the whole and re-enter it, so it is
   not "internal" to the whole; a chain confined to the whole's members is `OneStep.RouteVia`, composed by
   the 2March04 Book I chapter `Reach`). A join chain gives the fine route between the named end bearers (`route_of_joinChain`,
   iterating r6 `Coarse.join_of_witness`, whose one-join case is `joinChain_one`) and projects to the
   coarse route (`joinChain_projects`). Necessity of *some* join warrant is r6
   `Grain.Examples.projected_join`.
5. **`∀ account ∃ route` versus `∃ route ∀ account`** after lifting: per-account lifting gives a fine
   route in every account (`every_lift`), each with its own witnesses. A particular fine route is not
   licensed: `Examples.lift_every_not_particular` gives each account its own targeted join chain (through
   a different contact of `V`), so every account has the lifted route and no list of intermediates is a
   path in both (the route-only separation is Book I `Summaries.Examples.every_not_particular`).

The lifting premise `FiberConnected` and the requirement that it hold in the same account as the coarse
route are stated premises; nothing here warrants them for a physical whole. Their interpretation (what
internal arrangement of a whole links its contacts) belongs to later books.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Lifting

open Cascade.QuestionStatus CascadeGen9.BookI.OneStep CascadeGen9.BookI.Summaries

universe u v w

/-! ## §1 Account–route pairs -/

section Pairs

variable {W : Type u} {B : Type v}

/-- A route has a list of intermediates (converse of Book I `Summaries.route_of_pathIn`). -/
theorem exists_pathIn_of_route {r : B → B → Prop} {a b : B} (h : Route r a b) :
    ∃ ms, PathIn r a ms b := by
  refine Relation.TransGen.head_induction_on h (fun hab => ⟨[], hab⟩) ?_
  rintro x c hxc - ⟨ms, hms⟩
  exact ⟨c :: ms, hxc, hms⟩

/-- A route is exactly a path with some intermediates. -/
theorem route_iff_pathIn {r : B → B → Prop} {a b : B} : Route r a b ↔ ∃ ms, PathIn r a ms b :=
  ⟨exists_pathIn_of_route, fun ⟨_, h⟩ => route_of_pathIn h⟩

/-- **The set of compatible account–route pairs**: each pair keeps the account in which its
intermediates form a path from `a` to `b`. -/
def RoutePairs (F : W → Prop) (acc : W → B → B → Prop) (a b : B) : Set (W × List B) :=
  {p | F p.1 ∧ PathIn (acc p.1) a p.2 b}

theorem possibleRoute_iff_pairs {F : W → Prop} {acc : W → B → B → Prop} {a b : B} :
    PossibleRoute F acc a b ↔ (RoutePairs F acc a b).Nonempty := by
  constructor
  · rintro ⟨w, hw, hr⟩
    obtain ⟨ms, hms⟩ := exists_pathIn_of_route hr
    exact ⟨(w, ms), hw, hms⟩
  · rintro ⟨⟨w, ms⟩, hw, hms⟩
    exact ⟨w, hw, route_of_pathIn hms⟩

theorem everyRoute_iff_pairs {F : W → Prop} {acc : W → B → B → Prop} {a b : B} :
    EveryRoute F acc a b ↔ (∃ w, F w) ∧ ∀ w, F w → ∃ ms, (w, ms) ∈ RoutePairs F acc a b := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun w hw => ?_⟩
    obtain ⟨ms, hms⟩ := exists_pathIn_of_route (h w hw)
    exact ⟨ms, hw, hms⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun w hw => let ⟨_, _, hms⟩ := h w hw; route_of_pathIn hms⟩

theorem particularRoute_iff_pairs {F : W → Prop} {acc : W → B → B → Prop} {a b : B} :
    ParticularRoute F acc a b ↔
      ∃ ms, (∃ w, F w) ∧ ∀ w, F w → (w, ms) ∈ RoutePairs F acc a b :=
  ⟨fun ⟨ms, hne, h⟩ => ⟨ms, hne, fun w hw => ⟨hw, h w hw⟩⟩,
    fun ⟨ms, hne, h⟩ => ⟨ms, hne, fun w hw => (h w hw).2⟩⟩

/-- The accounts of the pair set are exactly the compatible accounts with a route. -/
theorem accounts_of_pairs (F : W → Prop) (acc : W → B → B → Prop) (a b : B) :
    Prod.fst '' RoutePairs F acc a b = {w | F w ∧ Route (acc w) a b} := by
  ext w
  constructor
  · rintro ⟨⟨w, ms⟩, ⟨hw, hms⟩, rfl⟩
    exact ⟨hw, route_of_pathIn hms⟩
  · rintro ⟨hw, hr⟩
    obtain ⟨ms, hms⟩ := exists_pathIn_of_route hr
    exact ⟨(w, ms), ⟨hw, hms⟩, rfl⟩

/-- **Empty family.** No pair, no Book I route verdict; the unguarded universal holds vacuously. -/
theorem empty_family {F : W → Prop} {acc : W → B → B → Prop} {a b : B} (hF : ¬ ∃ w, F w) :
    RoutePairs F acc a b = ∅ ∧ ¬ PossibleRoute F acc a b ∧ ¬ EveryRoute F acc a b ∧
      ¬ ParticularRoute F acc a b ∧ (∀ w, F w → Route (acc w) a b) := by
  refine ⟨?_, fun ⟨w, hw, _⟩ => hF ⟨w, hw⟩, fun h => hF h.1, fun ⟨_, h, _⟩ => hF h,
    fun w hw => absurd ⟨w, hw⟩ hF⟩
  ext ⟨w, ms⟩
  exact ⟨fun h => hF ⟨w, h.1⟩, fun h => h.elim⟩

/-! ### Union of edges -/

/-- **Joint realizability** (a premise, not a consequence of the family): any two compatible accounts
are both contained, edge for edge, in one compatible account. -/
def JointlyDominated (F : W → Prop) (acc : W → B → B → Prop) : Prop :=
  ∀ w₁ w₂, F w₁ → F w₂ → ∃ w, F w ∧ (∀ x y, acc w₁ x y → acc w x y) ∧ (∀ x y, acc w₂ x y → acc w x y)

/-- **A route through the pooled edges is a possible route under joint realizability.** Without the
premise it is not (`Summaries.Examples.pooled_false_route`). -/
theorem possibleRoute_of_pooled {F : W → Prop} {acc : W → B → B → Prop}
    (hdom : JointlyDominated F acc) {a b : B} (h : Route (Pooled F acc) a b) :
    PossibleRoute F acc a b := by
  induction h with
  | single he =>
    obtain ⟨w, hw, he⟩ := he
    exact ⟨w, hw, .single he⟩
  | tail _ he ih =>
    obtain ⟨w₁, hw₁, hr⟩ := ih
    obtain ⟨w₂, hw₂, he⟩ := he
    obtain ⟨w, hw, h₁, h₂⟩ := hdom w₁ w₂ hw₁ hw₂
    exact ⟨w, hw, (transGen_of_imp h₁ hr).tail (h₂ _ _ he)⟩

/- Pooling is always sound in the other direction: Book I `Summaries.pooled_of_possibleRoute`. -/

/-! ### Restriction by a record -/

theorem pairs_qualify (F : W → Prop) (q : Records.Qualification W) (acc : W → B → B → Prop)
    (a b : B) : RoutePairs (Records.qualify F q) acc a b = RoutePairs F acc a b ∩ {p | q p.1} := by
  ext ⟨w, ms⟩
  exact ⟨fun ⟨⟨hF, hq⟩, h⟩ => ⟨⟨hF, h⟩, hq⟩, fun ⟨⟨hF, h⟩, hq⟩ => ⟨⟨hF, hq⟩, h⟩⟩

/-- A possible route after a record was possible before it (it may be lost, never created). -/
theorem possibleRoute_of_qualify {F : W → Prop} {q : Records.Qualification W}
    {acc : W → B → B → Prop} {a b : B} (h : PossibleRoute (Records.qualify F q) acc a b) :
    PossibleRoute F acc a b :=
  let ⟨w, hw, hr⟩ := h; ⟨w, hw.1, hr⟩

/-- An every-route verdict survives an inhabited restriction. -/
theorem everyRoute_qualify {F : W → Prop} {q : Records.Qualification W} {acc : W → B → B → Prop}
    {a b : B} (h : EveryRoute F acc a b) (hne : ∃ w, Records.qualify F q w) :
    EveryRoute (Records.qualify F q) acc a b :=
  ⟨hne, fun w hw => h.2 w hw.1⟩

/-! ### What a summary must retain to certify route queries after a record -/

section Retention

variable {V : Type w}

/-- **Record-and-reach summary**: each compatible account's observed value kept together with its
reachability relation (Book I `Joins.JointImage`). -/
def RecordReach (obs : W → V) (acc : W → B → B → Prop) (F : W → Prop) : Set (V × (B → B → Prop)) :=
  Joins.JointImage F obs (fun w => Route (acc w))

theorem possibleRoute_after_iff (obs : W → V) (acc : W → B → B → Prop) (F : W → Prop) (v : V)
    (a b : B) :
    PossibleRoute (Records.qualify F (Records.fiber obs v)) acc a b ↔
      ∃ p ∈ RecordReach obs acc F, p.1 = v ∧ p.2 a b := by
  constructor
  · rintro ⟨w, ⟨hw, hv⟩, hr⟩
    exact ⟨(obs w, Route (acc w)), ⟨w, hw, rfl, rfl⟩, hv, hr⟩
  · rintro ⟨p, ⟨w, hw, h1, h2⟩, hv, hr⟩
    refine ⟨w, ⟨hw, h1.trans hv⟩, ?_⟩
    have h2' : Route (acc w) = p.2 := h2
    rw [h2']; exact hr

theorem everyRoute_after_iff (obs : W → V) (acc : W → B → B → Prop) (F : W → Prop) (v : V)
    (a b : B) :
    EveryRoute (Records.qualify F (Records.fiber obs v)) acc a b ↔
      (∃ p ∈ RecordReach obs acc F, p.1 = v) ∧ ∀ p ∈ RecordReach obs acc F, p.1 = v → p.2 a b := by
  constructor
  · rintro ⟨⟨w, hw, hv⟩, h⟩
    refine ⟨⟨(obs w, Route (acc w)), ⟨w, hw, rfl, rfl⟩, hv⟩, ?_⟩
    rintro p ⟨u, hu, h1, h2⟩ hpv
    have h2' : Route (acc u) = p.2 := h2
    rw [← h2']; exact h u ⟨hu, h1.trans hpv⟩
  · rintro ⟨⟨p, ⟨w, hw, h1, -⟩, hpv⟩, h⟩
    refine ⟨⟨w, hw, h1.trans hpv⟩, fun u hu => ?_⟩
    exact h (obs u, Route (acc u)) ⟨u, hu.1, rfl, rfl⟩ hu.2

/-- **The record-and-reach summary certifies the possible-route query after any record value**
(Book I `Summaries.adequate_of_factors`, called). -/
theorem recordReach_adequate_possible (𝒜 : Set (W → Prop)) (obs : W → V) (acc : W → B → B → Prop)
    (v : V) (a b : B) :
    Adequate 𝒜 (RecordReach obs acc)
      (fun F => PossibleRoute (Records.qualify F (Records.fiber obs v)) acc a b) :=
  adequate_of_factors _ _ _ (fun S => ∃ p ∈ S, p.1 = v ∧ p.2 a b)
    (fun F => possibleRoute_after_iff obs acc F v a b)

/-- **… and the every-route query after any record value.** -/
theorem recordReach_adequate_every (𝒜 : Set (W → Prop)) (obs : W → V) (acc : W → B → B → Prop)
    (v : V) (a b : B) :
    Adequate 𝒜 (RecordReach obs acc)
      (fun F => EveryRoute (Records.qualify F (Records.fiber obs v)) acc a b) :=
  adequate_of_factors _ _ _
    (fun S => (∃ p ∈ S, p.1 = v) ∧ ∀ p ∈ S, p.1 = v → p.2 a b)
    (fun F => everyRoute_after_iff obs acc F v a b)

end Retention

end Pairs

/-! ## §2 Lifting a route across a grain -/

section Lift

variable {C : Type v} {B : Type v}

/-- **One coarse step lifts into the pushforward of the fine closure.** -/
theorem map_closure_of_step {s : C → C → Prop} {π : C → B} {A A' : B}
    (h : Relation.Map s π π A A') : Relation.Map (Relation.ReflTransGen s) π π A A' :=
  let ⟨x, y, hxy, hx, hy⟩ := h; ⟨x, y, .single hxy, hx, hy⟩

/-- **Lifting in one account (any number of successive joins).** Under the pinned premise
`FiberConnected π s`, every nonempty coarse route is witnessed by a fine chain between members of its
end wholes. Each join is made by the pinned `push_reflTransGen_trans_of_fiberConnected`. -/
theorem lift_of_fiberConnected {s : C → C → Prop} {π : C → B}
    (hFC : Cascade.Coarsening.FiberConnected π s) {A A' : B}
    (h : Relation.TransGen (Relation.Map s π π) A A') :
    Relation.Map (Relation.ReflTransGen s) π π A A' := by
  induction h with
  | single hs => exact map_closure_of_step hs
  | tail _ hs ih =>
    exact Cascade.Coarsening.push_reflTransGen_trans_of_fiberConnected hFC _ _ _ ih
      (map_closure_of_step hs)

/-- The lifted chain is a Book I reconstructed route when the end wholes differ (a fine route needs
at least one step). -/
theorem reconstructed_of_fiberConnected {s : C → C → Prop} {π : C → B}
    (hFC : Cascade.Coarsening.FiberConnected π s) {A A' : B} (hne : A ≠ A')
    (h : Relation.TransGen (Relation.Map s π π) A A') : Grain.ReconstructedRoute π s A A' := by
  obtain ⟨x, y, hxy, rfl, rfl⟩ := lift_of_fiberConnected hFC h
  rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨c, hxc, hcy⟩
  · exact absurd rfl hne
  · exact ⟨x, y, rfl, rfl, Relation.TransGen.head' hxc hcy⟩

/-- **A join chain**: a fine step `x → h₁`, then a fine chain from `hᵢ` to `hᵢ'`, then a fine step
onward, ending with a step into `y`. It is a decomposition of a fine route (`route_iff_joinChain`), not a
weaker premise; with `GrainJoinChain` each join's two contacts `(hᵢ, hᵢ')` are required to lie in one
whole, while the chain between them is not confined to that whole. Its links can be warranted by a record
one by one. -/
def JoinChain (s : C → C → Prop) : C → List (C × C) → C → Prop
  | x, [], y => s x y
  | x, (h, h') :: js, y => s x h ∧ Relation.ReflTransGen s h h' ∧ JoinChain s h' js y

/-- **A targeted join chain is a fine route.** One join is r6 `Coarse.join_of_witness` (see
`joinChain_one`); successive joins compose. -/
theorem route_of_joinChain {s : C → C → Prop} :
    ∀ {x y : C} {js : List (C × C)}, JoinChain s x js y → Route s x y
  | _, _, [], h => .single h
  | _, _, (_, _) :: _, ⟨h1, hj, hrest⟩ => (Relation.TransGen.head' h1 hj).trans (route_of_joinChain hrest)

/-- **A join chain is exactly a decomposition of a route** (due to the 2March03 routes reviewer, probe R1):
every fine route has one (all joins trivial), so a join chain is not a weaker premise than the route. -/
theorem route_iff_joinChain {s : C → C → Prop} {x y : C} :
    Route s x y ↔ ∃ js, JoinChain s x js y := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => route_of_joinChain h⟩
  refine Relation.TransGen.head_induction_on h (fun hab => ⟨[], hab⟩) ?_
  rintro a c hac - ⟨js, hjs⟩
  exact ⟨(c, c) :: js, hac, .refl, hjs⟩

/-- **A join chain at a grain**: every join's two contacts lie in one whole. Only the contacts are
constrained: the chain between them may leave the whole and return (routes reviewer, probe S2), and every
fine route still has such a chain with trivial joins (probe S1), so this too is a decomposition, not a
weaker premise. -/
def GrainJoinChain (π : C → B) (s : C → C → Prop) (x : C) (js : List (C × C)) (y : C) : Prop :=
  JoinChain s x js y ∧ ∀ p ∈ js, π p.1 = π p.2

/-- The one-join instance is r6 `Coarse.join_of_witness` (called). -/
theorem joinChain_one {s : C → C → Prop} {x h h' y : C} (h1 : s x h) (hw : h = h' ∨ Route s h h')
    (h2 : s h' y) : Route s x y :=
  Coarse.join_of_witness h1 h2 hw

/-- A join chain gives the fine route where `FiberConnected` fails, and its coarse image is a coarse
route (Book I `Coarse.route_projects`). -/
theorem joinChain_projects {s : C → C → Prop} (π : C → B) {x y : C} {js : List (C × C)}
    (h : JoinChain s x js y) : Relation.TransGen (Relation.Map s π π) (π x) (π y) :=
  Coarse.route_projects π (route_of_joinChain h)

/- Projection is sound without premises: Book I `Coarse.route_projects` (called directly by users). -/

end Lift

/-! ### Family level: the lift premise and the coarse route in the same account -/

section FamilyLift

variable {W : Type u} {C : Type v} {B : Type v}

/-- The coarse route of account `w`. -/
def CoarseRoute (acc : W → C → C → Prop) (π : C → B) (w : W) (A A' : B) : Prop :=
  Relation.TransGen (Relation.Map (acc w) π π) A A'

/-- The lifted fine chain of account `w`: members of `A` and `A'` joined by a fine chain of `w`. -/
def FineLift (acc : W → C → C → Prop) (π : C → B) (w : W) (A A' : B) : Prop :=
  Relation.Map (Relation.ReflTransGen (acc w)) π π A A'

/-- **Possible lift.** If some compatible account has the coarse route *and* satisfies the lifting
premise, that same account has the fine chain. -/
theorem possible_lift {F : W → Prop} {acc : W → C → C → Prop} {π : C → B} {A A' : B}
    (h : ∃ w, F w ∧ Cascade.Coarsening.FiberConnected π (acc w) ∧ CoarseRoute acc π w A A') :
    Grain.Possible F (fun w => FineLift acc π w A A') :=
  let ⟨w, hw, hFC, hr⟩ := h; ⟨w, hw, lift_of_fiberConnected hFC hr⟩

/-- **Every lift.** If every compatible account of an inhabited family has the coarse route and
satisfies the lifting premise, every account has a fine chain (each with its own witnesses). -/
theorem every_lift {F : W → Prop} {acc : W → C → C → Prop} {π : C → B} {A A' : B}
    (hFC : ∀ w, F w → Cascade.Coarsening.FiberConnected π (acc w))
    (h : Entailed F (fun w => CoarseRoute acc π w A A')) :
    Entailed F (fun w => FineLift acc π w A A') :=
  ⟨h.1, fun w hw => lift_of_fiberConnected (hFC w hw) (h.2 w hw)⟩

/-- **A fine route of an account projects to a coarse route of the same account** (Book I
`Coarse.route_projects`). The converse fails, and a coarse route assembled from different accounts is a
coarse route of no account in general (`Examples.legs_in_different_accounts`). -/
theorem coarse_of_fine {acc : W → C → C → Prop} {π : C → B} {w : W} {x y : C}
    (h : Route (acc w) x y) : CoarseRoute acc π w (π x) (π y) :=
  Coarse.route_projects π h

end FamilyLift

/-! ## §3 Separating controls -/

namespace Examples

/-- Fine bearers: an entry `x`, two contacts `v₁ v₂` of one whole `V`, two contacts `u₁ u₂` of one
whole `U`, an exit `y`. -/
inductive Pt | x | v₁ | v₂ | u₁ | u₂ | y
  deriving DecidableEq

/-- Wholes. -/
inductive Wh | X | V | U | Y
  deriving DecidableEq

/-- The grain map. -/
def gm : Pt → Wh
  | .x => .X | .v₁ => .V | .v₂ => .V | .u₁ => .U | .u₂ => .U | .y => .Y

/-- Accounts. `p`: legs `X → V`, `V → U` with the link at `V`. `q`: leg `U → Y` with the link at `U`.
`r`: all three legs and the link at `V` only. `t`: all three legs and both links. -/
inductive Ac | p | q | r | t
  deriving DecidableEq

/-- Fine steps (links are two-way so that the linked fiber is connected). -/
def st : Ac → Pt → Pt → Prop
  | .p, .x, .v₁ | .p, .v₁, .v₂ | .p, .v₂, .v₁ | .p, .v₂, .u₁ => True
  | .q, .u₁, .u₂ | .q, .u₂, .u₁ | .q, .u₂, .y => True
  | .r, .x, .v₁ | .r, .v₁, .v₂ | .r, .v₂, .v₁ | .r, .v₂, .u₁ | .r, .u₂, .y => True
  | .t, .x, .v₁ | .t, .v₁, .v₂ | .t, .v₂, .v₁ | .t, .v₂, .u₁ | .t, .u₁, .u₂ | .t, .u₂, .u₁
  | .t, .u₂, .y => True
  | _, _, _ => False

instance (a : Ac) (i j : Pt) : Decidable (st a i j) := by
  cases a <;> cases i <;> cases j <;> simp only [st] <;> infer_instance

/-- The split family of the first control. -/
def Fpq : Ac → Prop := fun a => a = .p ∨ a = .q

/-- Points reachable from `x` in account `p`. -/
theorem reach_p {z : Pt} (h : Route (st .p) .x z) : z = .v₁ ∨ z = .v₂ ∨ z = .u₁ := by
  have := Grain.transGen_closed (r := st .p) {z | z = .v₁ ∨ z = .v₂ ∨ z = .u₁}
    (fun z hz => by cases z <;> simp_all [st]) (fun z hz z' hz' => by
      rcases hz with rfl | rfl | rfl <;> cases z' <;> simp_all [st]) h
  exact this

/-- Points reachable from `x` in account `r`. -/
theorem reach_r {z : Pt} (h : Route (st .r) .x z) : z = .v₁ ∨ z = .v₂ ∨ z = .u₁ := by
  have := Grain.transGen_closed (r := st .r) {z | z = .v₁ ∨ z = .v₂ ∨ z = .u₁}
    (fun z hz => by cases z <;> simp_all [st]) (fun z hz z' hz' => by
      rcases hz with rfl | rfl | rfl <;> cases z' <;> simp_all [st]) h
  exact this

/-- Coarse points reachable from `X` in account `p`. -/
theorem coarse_reach_p {Z : Wh} (h : CoarseRoute st gm .p .X Z) : Z = .V ∨ Z = .U := by
  have := Grain.transGen_closed (r := Relation.Map (st .p) gm gm) {Z | Z = .V ∨ Z = .U}
    (fun Z hZ => by
      obtain ⟨a, b, hab, ha, rfl⟩ := hZ
      cases a <;> cases b <;> simp_all [st, gm])
    (fun Z hZ Z' hZ' => by
      obtain ⟨a, b, hab, ha, rfl⟩ := hZ'
      rcases hZ with rfl | rfl <;> cases a <;> cases b <;> simp_all [st, gm]) h
  exact this

/-- In account `q` nothing starts at `X`. -/
theorem coarse_none_q {Z : Wh} : ¬ CoarseRoute st gm .q .X Z := by
  intro h
  obtain ⟨Z₁, hZ₁, -⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨a, b, hab, ha, -⟩ := hZ₁
  cases a <;> cases b <;> simp_all [st, gm]

/-- In account `q` nothing starts at `x`. -/
theorem fine_none_q {z : Pt} : ¬ Route (st .q) .x z := by
  intro h
  obtain ⟨z₁, hz₁, -⟩ := Relation.TransGen.head'_iff.mp h
  cases z₁ <;> simp_all [st]

/-- **Legs in different accounts (two successive joins).** Each coarse leg `X → V`, `V → U`, `U → Y`
is possible; the pooled fine relation has a fine route `x → y` through both joins; but no compatible
account has a coarse route from `X` to `Y`, and none has a fine route from `x` to `y`. A route
assembled from different accounts is not licensed. -/
theorem legs_in_different_accounts :
    Grain.Possible Fpq (fun a => Relation.Map (st a) gm gm .X .V) ∧
      Grain.Possible Fpq (fun a => Relation.Map (st a) gm gm .V .U) ∧
      Grain.Possible Fpq (fun a => Relation.Map (st a) gm gm .U .Y) ∧
      Route (Pooled Fpq st) .x .y ∧
      ¬ Grain.Possible Fpq (fun a => CoarseRoute st gm a .X .Y) ∧
      ¬ PossibleRoute Fpq st .x .y := by
  refine ⟨⟨.p, Or.inl rfl, .x, .v₁, trivial, rfl, rfl⟩, ⟨.p, Or.inl rfl, .v₂, .u₁, trivial, rfl, rfl⟩,
    ⟨.q, Or.inr rfl, .u₂, .y, trivial, rfl, rfl⟩, ?_, ?_, ?_⟩
  · have e : ∀ a i j, st a i j → (a = .p ∨ a = .q) → Pooled Fpq st i j := fun a i j h ha => ⟨a, ha, h⟩
    exact (Relation.TransGen.single (e .p .x .v₁ trivial (Or.inl rfl))).tail
      (e .p .v₁ .v₂ trivial (Or.inl rfl)) |>.tail (e .p .v₂ .u₁ trivial (Or.inl rfl))
      |>.tail (e .q .u₁ .u₂ trivial (Or.inr rfl)) |>.tail (e .q .u₂ .y trivial (Or.inr rfl))
  · rintro ⟨a, ha | ha, hr⟩ <;> subst ha
    · rcases coarse_reach_p hr with h | h <;> cases h
    · exact coarse_none_q hr
  · rintro ⟨a, ha | ha, hr⟩ <;> subst ha
    · rcases reach_p hr with h | h | h <;> cases h
    · exact fine_none_q hr

/-- The split family is not jointly dominated (by `possibleRoute_of_pooled` and the previous control). -/
theorem split_not_dominated : ¬ JointlyDominated Fpq st := fun h =>
  legs_in_different_accounts.2.2.2.2.2 (possibleRoute_of_pooled h legs_in_different_accounts.2.2.2.1)

/-- **The second of two joins obstructs.** Account `r` has the coarse route `X → V → U → Y` (two
successive joins) and the link at `V`, but no link at `U`: no fine route `x → y`, no reconstructed
fine route from `X` to `Y`, and the lifting premise fails. -/
theorem second_join_obstructs :
    CoarseRoute st gm .r .X .Y ∧ ¬ Route (st .r) .x .y ∧
      ¬ Grain.ReconstructedRoute gm (st .r) .X .Y ∧
      ¬ Cascade.Coarsening.FiberConnected gm (st .r) := by
  have hno : ¬ Route (st .r) .x .y := fun h => by rcases reach_r h with h | h | h <;> cases h
  refine ⟨?_, hno, ?_, ?_⟩
  · exact ((Relation.TransGen.single (⟨.x, .v₁, trivial, rfl, rfl⟩ : Relation.Map (st .r) gm gm .X .V)).tail
      ⟨.v₂, .u₁, trivial, rfl, rfl⟩).tail ⟨.u₂, .y, trivial, rfl, rfl⟩
  · rintro ⟨a, b, ha, hb, hr⟩
    cases a <;> cases b <;> simp [gm] at ha hb
    exact hno hr
  · intro hFC
    have h := hFC .u₁ .u₂ rfl
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
    · cases h
    · cases c <;> simp [st] at hc

/-- **Both joins linked: the lift holds.** Account `t` has both links; it satisfies the lifting
premise and `lift_of_fiberConnected` gives the fine chain from `X` to `Y`. -/
theorem both_joins_linked :
    Cascade.Coarsening.FiberConnected gm (st .t) ∧ FineLift st gm .t .X .Y ∧ Route (st .t) .x .y := by
  have hFC : Cascade.Coarsening.FiberConnected gm (st .t) := by
    intro a b hab
    cases a <;> cases b <;> simp [gm] at hab <;>
      first
      | exact .refl
      | exact .single trivial
  have hc : CoarseRoute st gm .t .X .Y :=
    ((Relation.TransGen.single (⟨.x, .v₁, trivial, rfl, rfl⟩ : Relation.Map (st .t) gm gm .X .V)).tail
      ⟨.v₂, .u₁, trivial, rfl, rfl⟩).tail ⟨.u₂, .y, trivial, rfl, rfl⟩
  refine ⟨hFC, lift_of_fiberConnected hFC hc, ?_⟩
  exact (((((Relation.TransGen.single (show st .t .x .v₁ from trivial)).tail
    (show st .t .v₁ .v₂ from trivial)).tail (show st .t .v₂ .u₁ from trivial)).tail
    (show st .t .u₁ .u₂ from trivial)).tail (show st .t .u₂ .y from trivial))

/-! ### A link borrowed from another account -/

/-- Accounts of the second control: `a` has the coarse route `X → V → Y` through contacts `v₁` (in)
and `v₂` (out) without an internal link; `b` has only the internal link `v₁ ↔ v₂`. -/
inductive Bc | a | b
  deriving DecidableEq

def stB : Bc → Pt → Pt → Prop
  | .a, .x, .v₁ | .a, .v₂, .y => True
  | .b, .v₁, .v₂ | .b, .v₂, .v₁ => True
  | _, _, _ => False

instance (c : Bc) (i j : Pt) : Decidable (stB c i j) := by
  cases c <;> cases i <;> cases j <;> simp only [stB] <;> infer_instance

def Fab : Bc → Prop := fun _ => True

theorem reach_a {z : Pt} (h : Route (stB .a) .x z) : z = .v₁ := by
  have := Grain.transGen_closed (r := stB .a) {z | z = .v₁}
    (fun z hz => by cases z <;> simp_all [stB]) (fun z hz z' hz' => by
      subst hz; cases z' <;> simp_all [stB]) h
  exact this

theorem none_b {z : Pt} : ¬ Route (stB .b) .x z := by
  intro h
  obtain ⟨z₁, hz₁, -⟩ := Relation.TransGen.head'_iff.mp h
  cases z₁ <;> simp_all [stB]

/-- **A borrowed link is not licensed.** Account `a` has the coarse route `X → V → Y`; the link at
`V` exists only in account `b`; the pooled relation has the route `x → y` and is fiber-connected over
`V`; yet no compatible account has a fine route from `x` to `y`, and account `a` fails the lifting
premise. -/
theorem borrowed_link :
    CoarseRoute stB gm .a .X .Y ∧ Route (Pooled Fab stB) .x .y ∧
      Relation.ReflTransGen (Pooled Fab stB) .v₁ .v₂ ∧ Relation.ReflTransGen (Pooled Fab stB) .v₂ .v₁ ∧
      ¬ PossibleRoute Fab stB .x .y ∧ ¬ Cascade.Coarsening.FiberConnected gm (stB .a) := by
  have e : ∀ c i j, stB c i j → Pooled Fab stB i j := fun c i j h => ⟨c, trivial, h⟩
  refine ⟨(Relation.TransGen.single (⟨.x, .v₁, trivial, rfl, rfl⟩ : Relation.Map (stB .a) gm gm .X .V)).tail
      ⟨.v₂, .y, trivial, rfl, rfl⟩,
    ((Relation.TransGen.single (e .a .x .v₁ trivial)).tail (e .b .v₁ .v₂ trivial)).tail
      (e .a .v₂ .y trivial),
    .single (e .b .v₁ .v₂ trivial), .single (e .b .v₂ .v₁ trivial), ?_, ?_⟩
  · rintro ⟨c, -, hr⟩
    cases c
    · cases reach_a hr
    · exact none_b hr
  · intro hFC
    rcases Relation.ReflTransGen.cases_head (hFC .v₁ .v₂ rfl) with h | ⟨c, hc, -⟩
    · cases h
    · cases c <;> simp [stB] at hc

/-! ### `∀ account ∃ route` versus `∃ route ∀ account` after lifting -/

/-- Accounts of the third control: the same coarse route `X → V → Y` in both accounts, entered and left
at `v₁` in account `a`, entered and left at `v₂` in account `b`. -/
def stE : Bc → Pt → Pt → Prop
  | .a, .x, .v₁ | .a, .v₁, .y => True
  | .b, .x, .v₂ | .b, .v₂, .y => True
  | _, _, _ => False

instance (c : Bc) (i j : Pt) : Decidable (stE c i j) := by
  cases c <;> cases i <;> cases j <;> simp only [stE] <;> infer_instance

/-- **Lifted in every account by different contacts; no particular fine route.** Both accounts carry the
coarse route `X → V → Y`; each has a join chain through its own contact of `V`
(`route_of_joinChain`), so every account has the fine route `x → y`; no single list of intermediates is a
path in both. -/
theorem lift_every_not_particular :
    CoarseRoute stE gm .a .X .Y ∧ CoarseRoute stE gm .b .X .Y ∧
      JoinChain (stE .a) .x [(.v₁, .v₁)] .y ∧ JoinChain (stE .b) .x [(.v₂, .v₂)] .y ∧
      EveryRoute Fab stE .x .y ∧ ¬ ParticularRoute Fab stE .x .y := by
  have ja : JoinChain (stE .a) .x [(.v₁, .v₁)] .y := ⟨trivial, .refl, trivial⟩
  have jb : JoinChain (stE .b) .x [(.v₂, .v₂)] .y := ⟨trivial, .refl, trivial⟩
  refine ⟨Coarse.route_projects (π := gm) (route_of_joinChain ja),
    Coarse.route_projects (π := gm) (route_of_joinChain jb), ja, jb,
    ⟨⟨.a, trivial⟩, fun c _ => ?_⟩, ?_⟩
  · cases c
    · exact route_of_joinChain ja
    · exact route_of_joinChain jb
  · rintro ⟨ms, -, h⟩
    have ha := h .a trivial
    have hb := h .b trivial
    rcases ms with _ | ⟨m, ms⟩
    · exact ha
    · have h1 : stE .a .x m := ha.1
      have h2 : stE .b .x m := hb.1
      cases m <;> simp [stE] at h1 h2

/-! ### Summary retention after a record -/

/-- Accounts `(record value, route present)`. -/
def accR : Bool × Bool → Pt → Pt → Prop := fun w i j => w.2 = true ∧ i = .x ∧ j = .y

/-- Two families with the same reachability summary, pairing the record value differently. -/
def G₁ : Bool × Bool → Prop := fun w => w = (false, true) ∨ w = (true, false)
def G₂ : Bool × Bool → Prop := fun w => w = (false, false) ∨ w = (true, true)

theorem route_accR {w : Bool × Bool} : Route (accR w) .x .y ↔ w.2 = true := by
  constructor
  · intro h
    obtain ⟨z, hz, -⟩ := Relation.TransGen.head'_iff.mp h
    exact hz.1
  · intro h; exact .single ⟨h, rfl, rfl⟩

/-- **Reachability alone does not certify a route query after a record.** `G₁` and `G₂` have the
same `Joins.ReachSummary`; after the record "value `false`" the route `x → y` is possible in `G₁` and
not in `G₂`. The record-and-reach summary separates them (`recordReach_adequate_possible`). -/
theorem reach_not_adequate_after_record :
    Joins.ReachSummary accR G₁ = Joins.ReachSummary accR G₂ ∧
      PossibleRoute (Records.qualify G₁ (Records.fiber Prod.fst false)) accR .x .y ∧
      ¬ PossibleRoute (Records.qualify G₂ (Records.fiber Prod.fst false)) accR .x .y ∧
      ¬ Adequate Set.univ (Joins.ReachSummary accR)
        (fun F => PossibleRoute (Records.qualify F (Records.fiber Prod.fst false)) accR .x .y) := by
  have hsum : Joins.ReachSummary accR G₁ = Joins.ReachSummary accR G₂ := by
    ext r
    constructor
    · rintro ⟨w, hw | hw, rfl⟩ <;> subst hw
      · exact ⟨(true, true), Or.inr rfl, rfl⟩
      · exact ⟨(false, false), Or.inl rfl, rfl⟩
    · rintro ⟨w, hw | hw, rfl⟩ <;> subst hw
      · exact ⟨(true, false), Or.inr rfl, rfl⟩
      · exact ⟨(false, true), Or.inl rfl, rfl⟩
  have h1 : PossibleRoute (Records.qualify G₁ (Records.fiber Prod.fst false)) accR .x .y :=
    ⟨(false, true), ⟨Or.inl rfl, rfl⟩, route_accR.mpr rfl⟩
  have h2 : ¬ PossibleRoute (Records.qualify G₂ (Records.fiber Prod.fst false)) accR .x .y := by
    rintro ⟨w, ⟨hw | hw, hv⟩, hr⟩ <;> subst hw
    · exact absurd (route_accR.mp hr) (by decide)
    · exact absurd hv (by simp [Records.fiber])
  exact ⟨hsum, h1, h2, fun had => h2 ((had G₁ trivial G₂ trivial hsum).mp h1)⟩

end Examples

end CascadeGen9.BookI.Lifting
