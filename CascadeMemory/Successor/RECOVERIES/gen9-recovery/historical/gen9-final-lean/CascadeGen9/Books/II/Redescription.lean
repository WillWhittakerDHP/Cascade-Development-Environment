import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Incidence
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Correspondence

/-!
# Book II · Reachability, particular routes and directness across organizational redescription (2March05)

STATUS: 2March05 Steward construction, proposed, **not seated**. Imports Book II `Incidence` and the
proposed Book I chapter `Correspondence`; neither is modified. No location, orientation, physical
direction, distance, geometry, material interface, state or physical law enters. The wall/surface/
cavity wording of the Owner's question is **not** used: bearers are abstract (`a b m`, wholes `S C`,
coarse whole `K`).

## Question

Two descriptions of organization use different distinctions: a coarse description names one whole
`K`; a finer description names two wholes `S`, `C` where the coarse description has one. Accounts of the
two descriptions are related by a warranted relation `Rel` (Book I `Correspondence`); endpoints are
related by an **explicit** vertex map, never by reusing a variable name. Which of (a) reachability of
represented endpoints, (b) a particular route / mediating structure, (c) directness of a step survives,
in which direction, under which premise?

## Results

* **(a) Reachability, fine → coarse** (`every_reach_transfers`, `possible_reach_transfers`): if on every
  related pair the pair's vertex map sends each fine step to a coarse step or collapses it
  (`StepSound`), every fine route projects to a coarse reflexive-transitive route (`reach_projects`, by
  induction on the route), and the Book I one-way transfers
  (`Correspondence.entailed_of_entailed_coveredBy`, `Correspondence.possible_of_possible_covers`)
  carry the family verdict. This is the first Book I → Book II consumption of `Correspondence`. If the
  map sends both endpoints to one coarse vertex (`X = Y`) the conclusion is trivial; the theorem is
  informative only for distinct images.
* **(a) Reachability, coarse → fine** (`every_lift_across`, fine and coarse vertex types distinct): only
  with a lifting premise established **inside each related fine account**: the coarse steps are among the
  projected fine steps of that partner and its fibers are connected (Book I
  `Lifting.lift_of_fiberConnected` in the partner). Without it the lift fails: a coarse route corresponds
  to two fine accounts each holding one leg (`Examples.legs_in_two_accounts`); pooling their memberships
  manufactures a route present in neither.
* **(b) Particular route** (`particular_transfers`): a fine particular route transfers as the **mapped**
  list of intermediates, under a common vertex map that sends every fine step to a coarse step
  (`StepMaps`, no collapse). It does not lift: the coarse description has the particular route
  `a, K, b` while every corresponding fine account reaches `b` through a different whole and no fine
  route is common (`Examples.reach_without_particular`); `∀ account, ∃ route` is not
  `∃ route, ∀ account`. Per-pair maps do not suffice for a particular route even fine → coarse: two
  fine accounts share one particular route, but their per-pair maps send its intermediate to different
  coarse vertices, so reachability transfers and no coarse particular route exists
  (`Examples.per_pair_maps_no_particular`, adopted from the Stage-2 reviewer's probe P4). The common map
  is sufficient, not weakest (maps agreeing on the endpoints and the intermediates suffice).
* **(c) Directness** is preserved in neither direction without a pattern. Refinement resolves a coarse
  co-membership `a, b` into a mediated fine route, and the coarse incidence step `a – K` into a mediated
  route **to the particular preimage `C`**, while another preimage `S` is one step away
  (`Examples.direct_resolves`); merging erases the boundary at which a fine whole–whole step was direct
  (`Examples.merge_erases_boundary`); merging creates a direct coarse member link from a fine two-step
  route (`Examples.merge_creates_direct`); the endpoint-avoiding `Incidence.AdjUnmediated` is destroyed
  by splitting a bearer (`Examples.unmediated_not_stable`). The two "positive" statements are
  definitional restatements of the step patterns, recorded for the interface: under `StepMaps` a fine step
  is a coarse step between the images, and is direct between *distinct* coarse ends only when the map keeps
  them distinct (`direct_projects`); under an exact step correspondence a coarse step is witnessed by a fine
  step between **some** preimages (`direct_reflects_some`), not between given ones.
* **Finding.** None of the compared direct readings (primitive link, immediate co-membership, overlap,
  incidence step, endpoint-avoiding unmediated step) is preserved by both splits and merges. What survives
  is relative to a declared vertex map and a pattern (`StepMaps` with distinct images; exact steps plus a
  chosen preimage). No grain-independent adjacency is proposed.

**Controls by freedom.** Distinction variation (fixed accounts, changed vertex vocabulary):
`direct_resolves`, `merge_erases_boundary`, `merge_creates_direct`, `unmediated_not_stable`. Account
variation within one description: `legs_in_two_accounts`, `reach_without_particular` (several fine
accounts under one coarse account). The two interact in every family theorem of §2.

**Review history.** Stage-2 independent review (2March05): `every_lift_across` generalized to distinct
vertex types with the inclusion premise; `direct_projects` restated with distinct ends and labelled a
restatement; `direct_resolves` corrected to the particular preimage; endpoint premises restricted to the
families; the per-pair-map control adopted from the reviewer's probe.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.Redescription

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.OneStep CascadeGen9.BookI.Summaries
  CascadeGen9.BookI.Correspondence CascadeGen9.BookII.Incidence

universe u v w x

/-! ## §1 Step correspondence under an explicit vertex map -/

section Steps

variable {V : Type u} {V' : Type v}

/-- Every fine step goes to a coarse step or collapses (both ends to one coarse vertex). -/
def StepSound (π : V → V') (s : V → V → Prop) (s' : V' → V' → Prop) : Prop :=
  ∀ x y, s x y → π x = π y ∨ s' (π x) (π y)

/-- Every fine step goes to a coarse step (no collapse). -/
def StepMaps (π : V → V') (s : V → V → Prop) (s' : V' → V' → Prop) : Prop :=
  ∀ x y, s x y → s' (π x) (π y)

/-- **A fine route projects** to a coarse reflexive-transitive route under a sound step map. (The
reflexive part is needed: a merge can collapse a route to one vertex.) -/
theorem reach_projects {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (h : StepSound π s s') {x y : V} (hr : Route s x y) : Relation.ReflTransGen s' (π x) (π y) := by
  induction hr with
  | single hab =>
    rcases h _ _ hab with e | e
    · rw [e]
    · exact .single e
  | tail _ hab ih =>
    rcases h _ _ hab with e | e
    · rwa [← e]
    · exact ih.tail e

/-- **A fine path with listed intermediates maps to a coarse path with the mapped intermediates.** -/
theorem pathIn_maps {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop} (h : StepMaps π s s') :
    ∀ {x y : V} {ms : List V}, PathIn s x ms y → PathIn s' (π x) (ms.map π) (π y)
  | _, _, [], hp => h _ _ hp
  | _, _, _ :: _, hp => ⟨h _ _ hp.1, pathIn_maps h hp.2⟩

/-- **A fine step is a coarse step between distinct ends** when the map keeps the ends distinct (a
restatement of `StepMaps`; without `π x ≠ π y` the image may be a coarse self-step). -/
theorem direct_projects {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (h : StepMaps π s s') {x y : V} (hxy : s x y) (hne : π x ≠ π y) :
    s' (π x) (π y) ∧ π x ≠ π y := ⟨h x y hxy, hne⟩

/-- **A coarse direct step under an exact step correspondence** (`s' = Relation.Map s π π`) is
witnessed by a fine direct step between *some* preimages of its ends. -/
theorem direct_reflects_some {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (hex : s' = Relation.Map s π π) {X Y : V'} (h : s' X Y) : ∃ x y, π x = X ∧ π y = Y ∧ s x y := by
  subst hex
  obtain ⟨x, y, hxy, rfl, rfl⟩ := h
  exact ⟨x, y, rfl, rfl, hxy⟩

end Steps

/-! ## §2 Family verdicts across a correspondence of accounts -/

section Families

variable {σ : Type u} {τ : Type v} {V : Type w} {V' : Type x}

/-- **Every-account reachability transfers fine → coarse.** Fine family `F` (accounts `acc`), coarse
family `G` (accounts `acc'`), relation `Rel`; every coarse account has a fine partner (`CoveredBy`);
each related pair has its own vertex map `π w v`, sound on steps and sending the given endpoints to
`X`, `Y`. Then every coarse account of an inhabited `G` has a (reflexive-transitive) route `X ⇝ Y`.
Calls Book I `Correspondence.entailed_of_entailed_coveredBy`. -/
theorem every_reach_transfers {Rel : σ → τ → Prop} {F : σ → Prop} {G : τ → Prop}
    {acc : σ → V → V → Prop} {acc' : τ → V' → V' → Prop} {π : σ → τ → V → V'} {x y : V} {X Y : V'}
    (hstep : ∀ w v, F w → G v → Rel w v → StepSound (π w v) (acc w) (acc' v))
    (hx : ∀ w v, F w → G v → Rel w v → π w v x = X) (hy : ∀ w v, F w → G v → Rel w v → π w v y = Y)
    (hcov : CoveredBy Rel F G) (hG : ∃ v, G v) (h : EveryRoute F acc x y) :
    Entailed G (fun v => Relation.ReflTransGen (acc' v) X Y) :=
  entailed_of_entailed_coveredBy hcov
    (fun w v hw hv hr hroute => by
      have := reach_projects (hstep w v hw hv hr) hroute
      rwa [hx w v hw hv hr, hy w v hw hv hr] at this) hG h

/-- **Possible reachability transfers fine → coarse** along forward coverage. Calls Book I
`Correspondence.possible_of_possible_covers`. -/
theorem possible_reach_transfers {Rel : σ → τ → Prop} {F : σ → Prop} {G : τ → Prop}
    {acc : σ → V → V → Prop} {acc' : τ → V' → V' → Prop} {π : σ → τ → V → V'} {x y : V} {X Y : V'}
    (hstep : ∀ w v, F w → G v → Rel w v → StepSound (π w v) (acc w) (acc' v))
    (hx : ∀ w v, F w → G v → Rel w v → π w v x = X) (hy : ∀ w v, F w → G v → Rel w v → π w v y = Y)
    (hcov : Covers Rel F G) (h : PossibleRoute F acc x y) :
    Grain.Possible G (fun v => Relation.ReflTransGen (acc' v) X Y) :=
  possible_of_possible_covers hcov
    (fun w v hw hv hr hroute => by
      have := reach_projects (hstep w v hw hv hr) hroute
      rwa [hx w v hw hv hr, hy w v hw hv hr] at this) h

/-- **A particular fine route transfers as its mapped intermediates** under a *common* vertex map that
sends every fine step of every related pair to a coarse step. -/
theorem particular_transfers {Rel : σ → τ → Prop} {F : σ → Prop} {G : τ → Prop}
    {acc : σ → V → V → Prop} {acc' : τ → V' → V' → Prop} {π : V → V'} {x y : V}
    (hstep : ∀ w v, F w → G v → Rel w v → StepMaps π (acc w) (acc' v))
    (hcov : CoveredBy Rel F G) (hG : ∃ v, G v) (h : ParticularRoute F acc x y) :
    ParticularRoute G acc' (π x) (π y) := by
  obtain ⟨ms, hms⟩ := h
  exact ⟨ms.map π, entailed_of_entailed_coveredBy hcov
    (fun w v hw hv hr hp => pathIn_maps (hstep w v hw hv hr) hp) hG hms⟩

/-- **Every-account reachability lifts coarse → fine only with a lifting premise in each partner.**
Every fine account of an inhabited `F` has a coarse partner (`Covers`); on related pairs every coarse
step is a projected step of *that* fine partner under a common `π` (fine and coarse vertex types
distinct), and the partner's fibers are connected. Then every fine account has a fine chain between constituents of `A` and `A'`
(Book I `Lifting.lift_of_fiberConnected`, applied inside one fine account). -/
theorem every_lift_across {V₀ : Type w} {V₁ : Type w} {Rel : σ → τ → Prop} {F : σ → Prop}
    {G : τ → Prop} {acc : σ → V₀ → V₀ → Prop} {acc' : τ → V₁ → V₁ → Prop} {π : V₀ → V₁} {A A' : V₁}
    (hcov : Covers Rel F G) (hF : ∃ w, F w)
    (hex : ∀ w v, F w → G v → Rel w v → ∀ X Y, acc' v X Y → Relation.Map (acc w) π π X Y)
    (hFC : ∀ w, F w → Cascade.Coarsening.FiberConnected π (acc w))
    (h : Entailed G (fun v => Route (acc' v) A A')) :
    Entailed F (fun w => Relation.Map (Relation.ReflTransGen (acc w)) π π A A') := by
  refine ⟨hF, fun w hw => ?_⟩
  obtain ⟨v, hv, hr⟩ := hcov w hw
  have hroute : Route (acc' v) A A' := h.2 v hv
  have hmap : Relation.TransGen (Relation.Map (acc w) π π) A A' := by
    clear h
    induction hroute with
    | single hXY => exact .single (hex w v hw hv hr _ _ hXY)
    | tail _ hXY ih => exact ih.tail (hex w v hw hv hr _ _ hXY)
  exact Lifting.lift_of_fiberConnected (hFC w hw) hmap

end Families

/-! ## §3 Organizational controls on `Incidence.OrgAccount` -/

namespace Examples

/-- Members (shared by both descriptions, related by the identity member map). -/
inductive Mb | a | b | m
  deriving DecidableEq

instance : Fintype Mb := Fintype.ofList [.a, .b, .m] (by intro x; cases x <;> simp)

/-- Fine wholes: two wholes where the coarse description has one. -/
inductive FW | S | C
  deriving DecidableEq

instance : Fintype FW := Fintype.ofList [.S, .C] (by intro x; cases x <;> simp)

/-- Coarse wholes: one whole. -/
inductive CW | K
  deriving DecidableEq

/-- Fine accounts. `f1`: `a b ∈ S`. `f2`: `a b ∈ C`. `g1`: only `a ∈ S`. `g2`: only `b ∈ S`.
`f4`: `a m ∈ S`, `m b ∈ C`. -/
inductive FA | f1 | f2 | g1 | g2 | f4
  deriving DecidableEq

/-- Fine membership tables. -/
def memF : FA → Mb → FW → Bool
  | .f1, .a, .S | .f1, .b, .S => true
  | .f2, .a, .C | .f2, .b, .C => true
  | .g1, .a, .S => true
  | .g2, .b, .S => true
  | .f4, .a, .S | .f4, .m, .S | .f4, .m, .C | .f4, .b, .C => true
  | _, _, _ => false

/-- A fine account from its table (no nesting, no primitive links). -/
def fine (f : FA) : OrgAccount Mb FW :=
  ⟨fun p q => memF f p q = true, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

/-- The one coarse account: `a b m ∈ K`. -/
def coarse : OrgAccount Mb CW :=
  ⟨fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

/-- The explicit vertex map: members to themselves, both fine wholes to `K` (a merge of wholes). -/
def vmap : Mb ⊕ FW → Mb ⊕ CW
  | .inl p => .inl p
  | .inr _ => .inr .K

/-- **The incidence step maps** (membership is preserved by the merge): `StepMaps` for every fine
account. -/
theorem inc_maps (f : FA) : StepMaps vmap (fine f).inc coarse.inc := by
  rintro (p | w) (q | w') h
  · exact h.elim
  · exact trivial
  · exact trivial
  · exact h.elim

/-- Boolean incidence table of a fine account. -/
def incF (f : FA) : Mb ⊕ FW → Mb ⊕ FW → Bool
  | .inl p, .inr w => memF f p w
  | .inr w, .inl p => memF f p w
  | _, _ => false

theorem incF_sound (f : FA) : ∀ p q, (fine f).inc p q → incF f p q = true := by
  rintro (p | w) (p' | w') h <;> first | exact h | exact h.elim

/-- Route in the coarse account through `K`. -/
theorem coarse_route (p q : Mb) : PathIn coarse.inc (.inl p) [.inr .K] (.inl q) :=
  ⟨trivial, trivial⟩

/-- **(a) vs (b): reachability transfers, no particular route lifts.** Fine family `{f1, f2}`, both
related to the one coarse account. Every fine account reaches `b` from `a` (each through its own
whole), and this transfers to the coarse account (`every_reach_transfers`). The coarse account has the
particular route `a, K, b`. No fine route is common to `f1` and `f2`. -/
theorem reach_without_particular :
    let Ff : FA → Prop := fun f => f = .f1 ∨ f = .f2
    EveryRoute Ff (fun f => (fine f).inc) (.inl .a) (.inl .b) ∧
      Entailed (fun _ : Unit => True) (fun _ => Relation.ReflTransGen coarse.inc (.inl .a) (.inl .b)) ∧
      ParticularRoute (fun _ : Unit => True) (fun _ => coarse.inc) (.inl .a) (.inl .b) ∧
      ¬ ParticularRoute Ff (fun f => (fine f).inc) (.inl .a) (.inl .b) := by
  intro Ff
  have hev : EveryRoute Ff (fun f => (fine f).inc) (.inl .a) (.inl .b) := by
    refine ⟨⟨.f1, Or.inl rfl⟩, ?_⟩
    rintro f (rfl | rfl)
    · exact route_of_pathIn (ms := [.inr .S]) ⟨rfl, rfl⟩
    · exact route_of_pathIn (ms := [.inr .C]) ⟨rfl, rfl⟩
  refine ⟨hev, ?_, ⟨[.inr .K], ⟨(), trivial⟩, fun _ _ => coarse_route .a .b⟩, ?_⟩
  · exact every_reach_transfers (Rel := fun _ _ => True) (π := fun _ _ => vmap) (X := .inl .a)
      (Y := .inl .b) (fun w _ _ _ _ => fun p q h => Or.inr (inc_maps w p q h))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => ⟨.f1, Or.inl rfl, trivial⟩) ⟨(), trivial⟩ hev
  · rintro ⟨ms, -, hms⟩
    have h1 := hms .f1 (Or.inl rfl)
    have h2 := hms .f2 (Or.inr rfl)
    -- the first intermediate of a members-to-members path is a whole shared by `a` in both accounts
    cases ms with
    | nil => exact h1
    | cons p ms =>
      rcases p with p | w
      · exact h1.1
      · cases w
        · exact absurd (show memF .f2 .a .S = true from h2.1) (by decide)
        · exact absurd (show memF .f1 .a .C = true from h1.1) (by decide)

/-- **Coarse → fine lift fails by legs in two accounts.** The coarse account has a route `a ⇝ b`;
both `g1` and `g2` are understood as related to it (the relation is not part of this statement, since
only the per-account facts are at issue). Neither fine account has one, yet pooling their memberships gives a
route: `a ∈ S` from `g1`, `b ∈ S` from `g2`. -/
theorem legs_in_two_accounts :
    let Fg : FA → Prop := fun f => f = .g1 ∨ f = .g2
    Route coarse.inc (.inl .a) (.inl .b) ∧
      ¬ PossibleRoute Fg (fun f => (fine f).inc) (.inl .a) (.inl .b) ∧
      Route (Pooled Fg (fun f => (fine f).inc)) (.inl .a) (.inl .b) := by
  intro Fg
  refine ⟨route_of_pathIn (coarse_route .a .b), ?_, ?_⟩
  · rintro ⟨f, hf, hr⟩
    rcases hf with rfl | rfl
    · exact Incidence.Examples.not_route_of_table (incF .g1) (incF_sound .g1)
        (fun p => match p with | .inl .a => true | .inr .S => true | _ => false)
        (by decide) rfl rfl hr
    · exact Incidence.Examples.not_route_of_table (incF .g2) (incF_sound .g2)
        (fun p => match p with | .inl .a => true | _ => false) (by decide) rfl rfl hr
  · exact (Relation.TransGen.single (⟨.g1, Or.inl rfl, rfl⟩ :
        Pooled Fg (fun f => (fine f).inc) (.inl .a) (.inr .S))).tail
      (⟨.g2, Or.inr rfl, rfl⟩ : Pooled Fg (fun f => (fine f).inc) (.inr .S) (.inl .b))

/-- **(c) A direct coarse relation resolves into mediated fine routes.** Coarsely `a` is one incidence
step from `K` and `a`, `b` are immediate co-members. In the fine account `f4`, `a` is one step from the
preimage `S` of `K` but **not** from the other preimage `C`, which it reaches only through `S` and `m`;
`a`, `b` are not co-members and are joined through `S`, `m`, `C`. -/
theorem direct_resolves :
    coarse.inc (.inl .a) (.inr .K) ∧ coarse.CoMem .a .b ∧ (fine .f4).inc (.inl .a) (.inr .S) ∧
      ¬ (fine .f4).inc (.inl .a) (.inr .C) ∧ ¬ (fine .f4).CoMem .a .b ∧
      PathIn (fine .f4).inc (.inl .a) [.inr .S, .inl .m] (.inr .C) ∧
      PathIn (fine .f4).inc (.inl .a) [.inr .S, .inl .m, .inr .C] (.inl .b) := by
  refine ⟨trivial, ⟨.K, trivial, trivial⟩, rfl,
    fun h => absurd (show memF .f4 .a .C = true from h) (by decide), ?_, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩⟩
  rintro ⟨w, h1, h2⟩
  cases w
  · exact absurd (show memF .f4 .b .S = true from h2) (by decide)
  · exact absurd (show memF .f4 .a .C = true from h1) (by decide)

/-- A fine account with a whole–whole link `S → C`. -/
def linked : OrgAccount Mb FW :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun p q => p = .S ∧ q = .C, fun _ _ => False⟩

/-- **Merging erases the boundary at which a step was direct.** The fine whole–whole link `S → C` is a
direct step between distinct wholes; under the merge both ends become `K`, so no direct step between
two distinct coarse wholes is even expressible. -/
theorem merge_erases_boundary :
    linked.lww .S .C ∧ FW.S ≠ FW.C ∧ vmap (.inr .S) = vmap (.inr .C) ∧ ∀ X Y : CW, X = Y :=
  ⟨⟨rfl, rfl⟩, by decide, rfl, fun X Y => by cases X; cases Y; rfl⟩

/-- Fine member links `a → m → b`. -/
def chainF : OrgAccount Mb FW :=
  ⟨fun _ _ => False, fun _ _ => False, fun p q => (p = .a ∧ q = .m) ∨ (p = .m ∧ q = .b),
    fun _ _ => False, fun _ _ => False⟩

/-- Merge the member `m` into `b`. -/
def mergeMB : Mb → Mb
  | .m => .b
  | p => p

/-- The coarse member links: the projected fine links. -/
def chainC : Mb → Mb → Prop := Relation.Map chainF.lmm mergeMB mergeMB

/-- **Merging creates directness.** Finely `a` and `b` are not directly linked (a two-step route through
`m`); after merging `m` into `b` the coarse link `a → b` is direct. -/
theorem merge_creates_direct :
    ¬ chainF.lmm .a .b ∧ PathIn chainF.lmm .a [.m] .b ∧ chainC (mergeMB .a) (mergeMB .b) := by
  refine ⟨?_, ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩, ⟨.a, .m, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩⟩
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> exact Mb.noConfusion h

/-- Coarse steps on two bearers: `false → true`. -/
def twoStep : Bool → Bool → Prop := fun p q => p = false ∧ q = true

/-- Fine steps after splitting `false` into `a` and `m`: `a → b`, `a → m`, `m → b`. -/
def splitStep : Mb → Mb → Prop := fun p q =>
  (p = .a ∧ q = .b) ∨ (p = .a ∧ q = .m) ∨ (p = .m ∧ q = .b)

/-- **The endpoint-avoiding unmediated reading is not stable under a split.** On the coarse side the
step `false → true` is `AdjUnmediated` (there is no third bearer). Splitting `false` into `a` and `m`,
with every fine step mapping to a coarse step or collapsing, the step `a → b` acquires the mediator `m`
and is no longer unmediated. -/
theorem unmediated_not_stable :
    AdjUnmediated twoStep false true ∧ ¬ AdjUnmediated splitStep .a .b ∧
      StepSound (fun p : Mb => match p with | .b => true | _ => false) splitStep twoStep := by
  refine ⟨⟨by decide, ⟨rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨m, h1, h2, -⟩
    cases m <;> simp_all
  · rintro ⟨-, -, h⟩
    refine h ⟨.m, by decide, by decide, .single ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨by decide, by decide⟩⟩,
      .single ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩⟩
  · rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩

/-- Fine steps for the per-pair-map control: `0 → 1 → 2`. -/
def fs : Fin 3 → Fin 3 → Prop := fun p q => (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2)

/-- Coarse steps: account `false` has `0 → 1 → 2`, account `true` has `0 → 3 → 2`. -/
def cs : Bool → Fin 4 → Fin 4 → Prop
  | false, p, q => (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2)
  | true,  p, q => (p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 2)

/-- Per-pair maps: the intermediate `1` goes to `1` for the pair `(false, false)` and to `3` for
`(true, true)`. -/
def pp : Bool → Bool → Fin 3 → Fin 4 := fun _ v i => if i = 1 then (if v then 3 else 1) else i.castSucc

/-- **Per-pair maps do not carry a particular route** (Stage-2 reviewer's probe P4, adopted). Two fine
accounts (both with steps `fs`) share the particular route `0, 1, 2`; each is related only to the coarse
account of the same name; each pair's map is step-preserving. Reachability `0 ⇝ 2` transfers to every
coarse account (`every_reach_transfers`), but no coarse particular route exists. -/
theorem per_pair_maps_no_particular :
    ParticularRoute (fun _ : Bool => True) (fun _ => fs) 0 2 ∧
      (∀ w v, w = v → StepMaps (pp w v) fs (cs v)) ∧
      Entailed (fun _ : Bool => True) (fun v => Relation.ReflTransGen (cs v) 0 2) ∧
      ¬ ParticularRoute (fun _ : Bool => True) cs 0 2 := by
  refine ⟨⟨[1], ⟨true, trivial⟩, fun _ _ => ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩⟩, ?_, ?_, ?_⟩
  · rintro w v rfl p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> cases w <;> simp [pp, cs]
  · exact every_reach_transfers (Rel := fun w v => w = v) (F := fun _ => True) (acc := fun _ => fs)
      (π := pp) (x := 0) (y := 2) (X := 0) (Y := 2)
      (fun w v _ _ hr => fun p q h => Or.inr (by
        subst hr; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> simp [pp, cs]))
      (fun w v _ _ _ => by simp [pp]) (fun w v _ _ _ => by simp [pp])
      (fun v _ => ⟨v, trivial, rfl⟩) ⟨true, trivial⟩
      ⟨⟨true, trivial⟩, fun _ _ => .tail (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨ms, -, h⟩
    have h0 := h false trivial
    have h1 := h true trivial
    match ms, h0, h1 with
    | [], h0, _ => simp [cs, PathIn] at h0
    | m :: _, h0, h1 =>
      have a0 := h0.1; have a1 := h1.1
      simp [cs] at a0 a1; rw [a0] at a1; exact absurd a1 (by decide)

end Examples

end CascadeGen9.BookII.Redescription
