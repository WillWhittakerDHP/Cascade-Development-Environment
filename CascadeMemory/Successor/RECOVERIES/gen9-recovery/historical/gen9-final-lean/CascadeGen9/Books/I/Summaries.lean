import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Grain

/-!
# Book I · Composing within accounts and certifying summaries (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated. Imports
`CascadeGen9.Books.I.Grain` (and through it `CascadeGen9.Books.I.OneStep`, the pinned inherited
`Cascade` and Mathlib).

## Question (lead I19)

Routes are composed of steps *within one account*. When a family of accounts is replaced by a
summary of its step relations, which route questions does the summary still answer, and how is a
summary certified for a question?

## Account (what is stipulated, what is derived)

* **Stipulated.** A family `F : W → Prop` of accounts, each with a step relation `acc w`. Three
  route notions are defined and kept distinct: `PossibleRoute` (some account has a route),
  `EveryRoute` (every account has a route, on an inhabited family) and `ParticularRoute` (one fixed
  path of intermediates lies in every account). Two edge-set summaries are defined: the pooled
  relation `Pooled` (union of the accounts' edges) and the common relation `Common` (intersection).
  The certification criterion `Adequate 𝒜 S Qy` (equal summaries give equal answers on admitted
  families) is a stipulated definition.
* **Derived, negative.** Pooling composes edges from different accounts into a false route
  (`Examples.pooled_false_route`). Intersecting loses routes that every account has by different
  paths (`Examples.common_loses_route`). A projection onto a common label joins different fine
  intermediates (`Examples.label_join`, calling `Grain.Examples.projected_join`). The three route
  notions differ (`Examples.possible_not_every`, `Examples.every_not_particular`). Pooling is not
  adequate for `PossibleRoute` and intersecting is not adequate for `EveryRoute`
  (`Examples.pooled_not_adequate`, `Examples.common_not_adequate`).
* **Derived, positive.** A route in the common relation of an inhabited family gives a particular
  route and hence a route in every account (`particularRoute_of_common`, `everyRoute_of_common`);
  conversely a particular route lies along a path in the common relation
  (`pathIn_common_of_particular`), so on an inhabited family a particular route is exactly a path in
  `Common` (`particularRoute_iff_common_path`) (revision r3, pre-freeze; review F12); a
  possible route gives a route in the pooled relation (`pooled_of_possibleRoute`); a particular route
  gives every route (`everyRoute_of_particular`). The summary that keeps the set of per-account
  relations (`RelSummary`, the joint witness) determines both edge-set summaries
  (`pooled_eq_of_relSummary`, `common_eq_of_relSummary`) and is adequate for all three route
  notions on every admitted class (`relSummary_adequate_possible`, `relSummary_adequate_every`,
  `relSummary_adequate_particular`). It repairs each counterexample (`Examples.joint_repair`).
* **Limit on the positive adequacy results** (revision r3, pre-freeze; review F12). `RelSummary` is
  the image of the family under `acc`, i.e. the joint witness itself, and loses only which account
  index carries which relation. Its adequacy for every route query is therefore close to trivial and
  carries little content; the substantive results here are the two negative adequacy results and the
  exact characterization of particular routes by `Common`.
* **Certification as factoring** (1March05, additive). `adequate_iff_factors`: a summary is
  certified for a query on an admitted class exactly when the query factors through the summary on
  that class. `CascadeGen9.BookI.Agreement` applies this criterion to candidate sets.

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Summaries

open Cascade.QuestionStatus CascadeGen9.BookI.OneStep

universe u v w

section General

variable {W : Type u} {B : Type v}

/-- A fixed path: `PathIn r a ms b` says `a → m₁ → … → mₖ → b` with intermediates `ms`. -/
def PathIn (r : B → B → Prop) : B → List B → B → Prop
  | a, [], b => r a b
  | a, m :: ms, b => r a m ∧ PathIn r m ms b

theorem route_of_pathIn {r : B → B → Prop} : ∀ {a b : B} {ms : List B}, PathIn r a ms b → Route r a b
  | _, _, [], h => Relation.TransGen.single h
  | _, _, _ :: _, h => Relation.TransGen.head h.1 (route_of_pathIn h.2)

theorem pathIn_mono {r p : B → B → Prop} (hrp : ∀ x y, r x y → p x y) :
    ∀ {a b : B} {ms : List B}, PathIn r a ms b → PathIn p a ms b
  | _, _, [], h => hrp _ _ h
  | _, _, _ :: _, h => ⟨hrp _ _ h.1, pathIn_mono hrp h.2⟩

/-- Some account of the family has a route. -/
def PossibleRoute (F : W → Prop) (acc : W → B → B → Prop) (a b : B) : Prop :=
  ∃ w, F w ∧ Route (acc w) a b

/-- Every account of an inhabited family has a route (possibly a different one). -/
def EveryRoute (F : W → Prop) (acc : W → B → B → Prop) (a b : B) : Prop :=
  Entailed F (fun w => Route (acc w) a b)

/-- One fixed path of intermediates lies in every account of an inhabited family. -/
def ParticularRoute (F : W → Prop) (acc : W → B → B → Prop) (a b : B) : Prop :=
  ∃ ms : List B, Entailed F (fun w => PathIn (acc w) a ms b)

/-- The pooled summary: the union of the accounts' edges. -/
def Pooled (F : W → Prop) (acc : W → B → B → Prop) (x y : B) : Prop := ∃ w, F w ∧ acc w x y

/-- The common summary: the intersection of the accounts' edges. -/
def Common (F : W → Prop) (acc : W → B → B → Prop) (x y : B) : Prop := ∀ w, F w → acc w x y

/-- The joint-witness summary: the set of per-account relations. -/
def RelSummary (acc : W → B → B → Prop) (F : W → Prop) : Set (B → B → Prop) :=
  {r | ∃ w, F w ∧ acc w = r}

/-- **Certification of a summary for a family-level query.** On the admitted families `𝒜`, equal
summaries give equal answers. -/
def Adequate {S : Type w} (𝒜 : Set (W → Prop)) (sm : (W → Prop) → S)
    (Qy : (W → Prop) → Prop) : Prop :=
  ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, sm F = sm G → (Qy F ↔ Qy G)

/-- A query that is a function of the summary is certified on every admitted class. -/
theorem adequate_of_factors {S : Type w} (𝒜 : Set (W → Prop)) (sm : (W → Prop) → S)
    (Qy : (W → Prop) → Prop) (g : S → Prop) (hg : ∀ F, Qy F ↔ g (sm F)) : Adequate 𝒜 sm Qy :=
  fun F _ G _ he => by rw [hg F, hg G, he]

/-- **Certification is factoring on the admitted class** (1March05, additive). A summary is certified
for a query on `𝒜` exactly when, on `𝒜`, the query is a function of the summary. The decision
function is read off the admitted families realizing each summary value; no choice is used. This is
the general boundary statement behind every adequacy result: certification is relative to a query and
a declared admitted class, and says nothing off that class. -/
theorem adequate_iff_factors {S : Type w} (𝒜 : Set (W → Prop)) (sm : (W → Prop) → S)
    (Qy : (W → Prop) → Prop) :
    Adequate 𝒜 sm Qy ↔ ∃ g : S → Prop, ∀ F ∈ 𝒜, (Qy F ↔ g (sm F)) := by
  constructor
  · intro h
    exact ⟨fun s => ∃ G ∈ 𝒜, sm G = s ∧ Qy G, fun F hF =>
      ⟨fun hq => ⟨F, hF, rfl, hq⟩, fun ⟨G, hG, he, hq⟩ => (h F hF G hG he.symm).mpr hq⟩⟩
  · rintro ⟨g, hg⟩ F hF G hG he
    rw [hg F hF, hg G hG, he]

/-! ### Positive results -/

theorem everyRoute_of_particular {F : W → Prop} {acc : W → B → B → Prop} {a b : B}
    (h : ParticularRoute F acc a b) : EveryRoute F acc a b :=
  let ⟨_, hne, hp⟩ := h
  ⟨hne, fun w hw => route_of_pathIn (hp w hw)⟩

/-- **A path in the common relation is a particular route** on an inhabited family. -/
theorem particularRoute_of_common {F : W → Prop} {acc : W → B → B → Prop} {a b : B}
    (hne : ∃ w, F w) {ms : List B} (h : PathIn (Common F acc) a ms b) :
    ParticularRoute F acc a b :=
  ⟨ms, hne, fun w hw => pathIn_mono (fun _ _ hc => hc w hw) h⟩

/-- **Converse: a particular route lies along a path in the common relation** (revision r3,
pre-freeze; review F12; the reviewer's S2-D proof). The fixed path of intermediates lies in every
account, so each of its steps is in `Common`. -/
theorem pathIn_common_of_particular {F : W → Prop} {acc : W → B → B → Prop} {a b : B}
    (h : ParticularRoute F acc a b) : ∃ ms, PathIn (Common F acc) a ms b := by
  obtain ⟨ms, _, hp⟩ := h
  refine ⟨ms, ?_⟩
  induction ms generalizing a with
  | nil => exact fun w hw => hp w hw
  | cons m ms ih =>
    exact ⟨fun w hw => (hp w hw).1, ih (fun w hw => (hp w hw).2)⟩

/-- **The intersection is exact for particular routes** (revision r3, pre-freeze; review F12): a
particular route is exactly an inhabited family together with a path in `Common`. -/
theorem particularRoute_iff_common_path {F : W → Prop} {acc : W → B → B → Prop} {a b : B} :
    ParticularRoute F acc a b ↔ (∃ w, F w) ∧ ∃ ms, PathIn (Common F acc) a ms b :=
  ⟨fun h => ⟨let ⟨_, hne, _⟩ := h; hne, pathIn_common_of_particular h⟩,
    fun ⟨hne, _, hp⟩ => particularRoute_of_common hne hp⟩

/-- **A route in the common relation is a route in every account** of an inhabited family. -/
theorem everyRoute_of_common {F : W → Prop} {acc : W → B → B → Prop} {a b : B}
    (hne : ∃ w, F w) (h : Route (Common F acc) a b) : EveryRoute F acc a b :=
  ⟨hne, fun w hw => transGen_of_imp (fun _ _ hc => hc w hw) h⟩

/-- **A possible route is a route in the pooled relation** (sound in this direction only). -/
theorem pooled_of_possibleRoute {F : W → Prop} {acc : W → B → B → Prop} {a b : B}
    (h : PossibleRoute F acc a b) : Route (Pooled F acc) a b :=
  let ⟨w, hw, hr⟩ := h
  transGen_of_imp (fun _ _ hs => ⟨w, hw, hs⟩) hr

/-- The joint-witness summary determines the pooled summary. -/
theorem pooled_eq_of_relSummary (acc : W → B → B → Prop) (F : W → Prop) :
    Pooled F acc = fun x y => ∃ r ∈ RelSummary acc F, r x y := by
  funext x y
  exact propext ⟨fun ⟨w, hw, h⟩ => ⟨acc w, ⟨w, hw, rfl⟩, h⟩,
    fun ⟨_, ⟨w, hw, he⟩, h⟩ => ⟨w, hw, he ▸ h⟩⟩

/-- The joint-witness summary determines the common summary. -/
theorem common_eq_of_relSummary (acc : W → B → B → Prop) (F : W → Prop) :
    Common F acc = fun x y => ∀ r ∈ RelSummary acc F, r x y := by
  funext x y
  exact propext ⟨fun h _ ⟨w, hw, he⟩ => he ▸ h w hw, fun h w hw => h (acc w) ⟨w, hw, rfl⟩⟩

theorem possibleRoute_iff_relSummary (F : W → Prop) (acc : W → B → B → Prop) (a b : B) :
    PossibleRoute F acc a b ↔ ∃ r ∈ RelSummary acc F, Route r a b :=
  ⟨fun ⟨w, hw, h⟩ => ⟨acc w, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, he⟩, h⟩ => ⟨w, hw, he ▸ h⟩⟩

theorem everyRoute_iff_relSummary (F : W → Prop) (acc : W → B → B → Prop) (a b : B) :
    EveryRoute F acc a b ↔ (RelSummary acc F).Nonempty ∧ ∀ r ∈ RelSummary acc F, Route r a b :=
  ⟨fun ⟨⟨w, hw⟩, h⟩ => ⟨⟨acc w, w, hw, rfl⟩, fun _ ⟨w, hw, he⟩ => he ▸ h w hw⟩,
    fun ⟨⟨_, w, hw, _⟩, h⟩ => ⟨⟨w, hw⟩, fun w hw => h (acc w) ⟨w, hw, rfl⟩⟩⟩

theorem particularRoute_iff_relSummary (F : W → Prop) (acc : W → B → B → Prop) (a b : B) :
    ParticularRoute F acc a b ↔
      (RelSummary acc F).Nonempty ∧ ∃ ms, ∀ r ∈ RelSummary acc F, PathIn r a ms b :=
  ⟨fun ⟨ms, ⟨w, hw⟩, h⟩ => ⟨⟨acc w, w, hw, rfl⟩, ms, fun _ ⟨w, hw, he⟩ => he ▸ h w hw⟩,
    fun ⟨⟨_, w, hw, _⟩, ms, h⟩ => ⟨ms, ⟨w, hw⟩, fun w hw => h (acc w) ⟨w, hw, rfl⟩⟩⟩

/-- **The joint-witness summary is certified for possible routes**, on every admitted class. -/
theorem relSummary_adequate_possible (𝒜 : Set (W → Prop)) (acc : W → B → B → Prop) (a b : B) :
    Adequate 𝒜 (RelSummary acc) (fun F => PossibleRoute F acc a b) :=
  adequate_of_factors 𝒜 _ _ (fun R => ∃ r ∈ R, Route r a b)
    (fun F => possibleRoute_iff_relSummary F acc a b)

/-- **The joint-witness summary is certified for every-account routes.** -/
theorem relSummary_adequate_every (𝒜 : Set (W → Prop)) (acc : W → B → B → Prop) (a b : B) :
    Adequate 𝒜 (RelSummary acc) (fun F => EveryRoute F acc a b) :=
  adequate_of_factors 𝒜 _ _ (fun R => R.Nonempty ∧ ∀ r ∈ R, Route r a b)
    (fun F => everyRoute_iff_relSummary F acc a b)

/-- **The joint-witness summary is certified for particular routes.** -/
theorem relSummary_adequate_particular (𝒜 : Set (W → Prop)) (acc : W → B → B → Prop) (a b : B) :
    Adequate 𝒜 (RelSummary acc) (fun F => ParticularRoute F acc a b) :=
  adequate_of_factors 𝒜 _ _ (fun R => R.Nonempty ∧ ∃ ms, ∀ r ∈ R, PathIn r a ms b)
    (fun F => particularRoute_iff_relSummary F acc a b)

end General

namespace Examples

open OneStep.Examples (P3 viaM route_severed)

/-- Three accounts on `a, m, b`: only `a → m`; only `m → b`; and both. -/
inductive A3 | first | second | both
  deriving DecidableEq

def acc3 : A3 → P3 → P3 → Prop
  | .first, .a, .m => True
  | .second, .m, .b => True
  | .both, x, y => viaM x y
  | _, _, _ => False

def Fsplit : A3 → Prop := fun w => w = .first ∨ w = .second
def Fjoint : A3 → Prop := fun w => w = .both

theorem no_route_first : ¬ Route (acc3 .first) .a .b := by
  intro hr
  have : P3.b ∈ ({.m} : Set P3) :=
    Grain.transGen_closed {.m} (fun z hz => by cases z <;> first | rfl | exact hz.elim)
      (fun z hz z' hz' => by
        have hz : z = .m := hz
        subst hz; cases z' <;> exact hz'.elim) hr
  exact absurd this (by decide)

theorem no_route_second : ¬ Route (acc3 .second) .a .b := by
  intro hr
  obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.mp hr
  cases c <;> exact hc

/-- **Pooled false route.** Pooling `{a → m}` and `{m → b}` composes a route `a → b` that no
account has. -/
theorem pooled_false_route : Route (Pooled Fsplit acc3) .a .b ∧ ¬ PossibleRoute Fsplit acc3 .a .b := by
  refine ⟨Relation.TransGen.tail
    (Relation.TransGen.single (b := P3.m) ⟨.first, Or.inl rfl, trivial⟩)
    ⟨.second, Or.inr rfl, trivial⟩, ?_⟩
  rintro ⟨w, hw, hr⟩
  rcases hw with rfl | rfl
  · exact no_route_first hr
  · exact no_route_second hr

/-- The pooled summaries of the split and joint families coincide. -/
theorem pooled_split_eq_joint : Pooled Fsplit acc3 = Pooled Fjoint acc3 := by
  funext x y
  apply propext
  constructor
  · rintro ⟨w, hw, h⟩
    rcases hw with rfl | rfl <;> cases x <;> cases y <;>
      first | exact h.elim | exact ⟨.both, rfl, trivial⟩
  · rintro ⟨w, rfl, h⟩
    cases x <;> cases y <;>
      first | exact h.elim | exact ⟨.first, Or.inl rfl, trivial⟩ | exact ⟨.second, Or.inr rfl, trivial⟩

theorem possible_joint : PossibleRoute Fjoint acc3 .a .b := ⟨.both, rfl, (route_severed).1⟩

/-- **The pooled summary is not certified for possible routes.** -/
theorem pooled_not_adequate :
    ¬ Adequate Set.univ (fun F => Pooled F acc3) (fun F => PossibleRoute F acc3 .a .b) := by
  intro hA
  exact (pooled_false_route).2
    ((hA Fsplit trivial Fjoint trivial pooled_split_eq_joint).mpr possible_joint)

/-- Four bearers: endpoints and two alternative intermediates. -/
inductive Q4 | a | m₁ | m₂ | b
  deriving DecidableEq

/-- Two path accounts and an empty account. -/
inductive A2 | p₁ | p₂ | none
  deriving DecidableEq

def acc2 : A2 → Q4 → Q4 → Prop
  | .p₁, .a, .m₁ => True
  | .p₁, .m₁, .b => True
  | .p₂, .a, .m₂ => True
  | .p₂, .m₂, .b => True
  | _, _, _ => False

def Fpaths : A2 → Prop := fun w => w = .p₁ ∨ w = .p₂
def Fnone : A2 → Prop := fun w => w = .none

theorem common_paths_empty (x y : Q4) : ¬ Common Fpaths acc2 x y := by
  intro h
  have h1 := h .p₁ (Or.inl rfl)
  have h2 := h .p₂ (Or.inr rfl)
  cases x <;> cases y <;> first | exact h1 | exact h2

theorem every_paths : EveryRoute Fpaths acc2 .a .b := by
  refine ⟨⟨.p₁, Or.inl rfl⟩, fun w hw => ?_⟩
  rcases hw with rfl | rfl
  · exact (Relation.TransGen.single (show acc2 .p₁ .a .m₁ from trivial)).tail
      (show acc2 .p₁ .m₁ .b from trivial)
  · exact (Relation.TransGen.single (show acc2 .p₂ .a .m₂ from trivial)).tail
      (show acc2 .p₂ .m₂ .b from trivial)

/-- **Common-edge loss.** Every account has a route `a → b`, but the common relation is empty and
has no route. -/
theorem common_loses_route : EveryRoute Fpaths acc2 .a .b ∧ ¬ Route (Common Fpaths acc2) .a .b := by
  refine ⟨every_paths, fun hr => ?_⟩
  obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.mp hr
  exact common_paths_empty _ _ hc

/-- **Every-account route without a particular route.** No fixed path lies in both accounts. -/
theorem every_not_particular :
    EveryRoute Fpaths acc2 .a .b ∧ ¬ ParticularRoute Fpaths acc2 .a .b := by
  refine ⟨every_paths, ?_⟩
  rintro ⟨ms, _, h⟩
  have h1 := h .p₁ (Or.inl rfl)
  have h2 := h .p₂ (Or.inr rfl)
  rcases ms with _ | ⟨m, _⟩
  · exact h1
  · have e1 := h1.1
    have e2 := h2.1
    cases m <;> first | exact e1 | exact e2

/-- **Possible route without every-account route** (the route-only account with an empty one). -/
theorem possible_not_every :
    PossibleRoute (fun w => w = A3.both ∨ w = A3.second) acc3 .a .b ∧
      ¬ EveryRoute (fun w => w = A3.both ∨ w = A3.second) acc3 .a .b :=
  ⟨⟨.both, Or.inl rfl, (route_severed).1⟩, fun h => no_route_second (h.2 .second (Or.inr rfl))⟩

/-- The common summaries of the path family and the empty family coincide. -/
theorem common_paths_eq_none : Common Fpaths acc2 = Common Fnone acc2 := by
  funext x y
  apply propext
  constructor
  · intro h; exact (common_paths_empty x y h).elim
  · intro h
    have := h .none rfl
    exact this.elim

/-- **The common summary is not certified for every-account routes.** -/
theorem common_not_adequate :
    ¬ Adequate Set.univ (fun F => Common F acc2) (fun F => EveryRoute F acc2 .a .b) := by
  intro hA
  have hn := (hA Fpaths trivial Fnone trivial common_paths_eq_none).mp every_paths
  obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.mp (hn.2 .none rfl)
  exact hc

/-- **Apparent join through a common label** (cross-reference to I18): a projected route
`X → V → Y` with no fine route behind it, and no reconstructed fine route. -/
theorem label_join :
    Grain.ProjectedRoute Grain.Examples.jπ Grain.Examples.joinSteps .X .Y ∧
      ¬ Grain.ReconstructedRoute Grain.Examples.jπ Grain.Examples.joinSteps .X .Y :=
  let h := Grain.Examples.projected_join
  ⟨h.2.2.1, h.2.2.2.2.1⟩

/-- **Joint repair.** The joint-witness summary separates each pair of families that the edge-set
summaries conflate, and it is certified for both route queries. -/
theorem joint_repair :
    (Pooled Fsplit acc3 = Pooled Fjoint acc3 ∧ RelSummary acc3 Fsplit ≠ RelSummary acc3 Fjoint) ∧
    (Common Fpaths acc2 = Common Fnone acc2 ∧ RelSummary acc2 Fpaths ≠ RelSummary acc2 Fnone) ∧
    Adequate Set.univ (RelSummary acc3) (fun F => PossibleRoute F acc3 .a .b) ∧
    Adequate Set.univ (RelSummary acc2) (fun F => EveryRoute F acc2 .a .b) := by
  refine ⟨⟨pooled_split_eq_joint, fun he => ?_⟩, ⟨common_paths_eq_none, fun he => ?_⟩,
    relSummary_adequate_possible _ _ _ _, relSummary_adequate_every _ _ _ _⟩
  · exact (pooled_false_route).2
      ((relSummary_adequate_possible Set.univ acc3 .a .b Fsplit trivial Fjoint trivial he).mpr
        possible_joint)
  · have hn := (relSummary_adequate_every Set.univ acc2 .a .b Fpaths trivial Fnone trivial he).mp
      every_paths
    obtain ⟨c, hc, _⟩ := Relation.TransGen.head'_iff.mp (hn.2 .none rfl)
    exact hc

end Examples

end CascadeGen9.BookI.Summaries
