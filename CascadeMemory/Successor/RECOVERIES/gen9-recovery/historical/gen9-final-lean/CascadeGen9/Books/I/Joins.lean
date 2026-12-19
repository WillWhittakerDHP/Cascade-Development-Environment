import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Summaries

/-!
# Book I · Summaries that save information, and safe joins (1March06, Inquiry E)

STATUS: 1March06 development candidate, additive to r6, proposed, not seated. Imports `Summaries`;
it is not modified.

## Question

r6 certifies a summary for a query on a declared class (`Summaries.Adequate`) and shows that pooled
and common edges fail for route queries, while the per-account relation (`RelSummary`) succeeds by
copying everything. Is there a genuinely smaller summary, which queries does each summary answer,
and when can separately stored information be joined without inventing combinations?

## Account

* **A smaller route summary.** `ReachSummary` keeps, for each compatible account, only its
  reachability relation (`Route (acc w)`), forgetting which edges and paths realize it. It is a
  function of `RelSummary` (`reachSummary_factors`), so it never carries more.
  - It is certified for "some account has a route" and "every account has some route" on every
    class (`reach_adequate_possible`, `reach_adequate_every`).
  - It is **not** certified for "one particular route works in every account"
    (`reach_not_adequate_particular`): two families have the same reachability relations and
    different per-account edge relations (`reach_strictly_coarser`), and only one has a common
    path. What it saves is the identity of edges and paths. It is, in effect, the per-account table
    of answers to every route-existence query, so its saving is for route-existence queries only
    (review finding R-F6a).
* **Stored separately, joined.** For two attributes `f, g` of the accounts, the separately stored
  images `f '' F`, `g '' F` (independent candidate sets) and the joint image (joint pairs) differ.
  The joint image is always inside the product (`joint_subset_product`); the product equals it
  exactly when the family is *rectangular* (`product_eq_joint_iff`). Otherwise the join of
  separately stored sets can contain a combination no account realizes (`spurious_pair`, on one
  diagonal family).
* **Join on a shared attribute.** For a relation `T ⊆ A × B × C` stored as its projections on
  `(A, B)` and `(B, C)`, the natural join always contains `T` (`subset_natJoin`) and equals it
  exactly when `T` satisfies the multivalued dependency `B ↠ C` (`natJoin_eq_iff_mvd`); a
  functional dependency `B → C` is a sufficient special case (`mvd_of_fd`). The incomplete-
  information reading: the represented worlds are the accounts, projection is the image of the
  joint family, the certain answer is the r6 verdict `Entailed`, and the dependency is the premise
  that prevents the join from inventing combinations.
* **Route form of the spurious tuple.** Storing each account's edges as rows and joining on the
  shared node is the pooled-edge summary; r6 `Summaries.pooled_false_route` is its spurious route.

No axiom, `sorry` or placeholder is used.
-/

universe u v w

namespace CascadeGen9.BookI.Joins

open Cascade.QuestionStatus CascadeGen9.BookI.Summaries CascadeGen9.BookI.OneStep

/-! ## §1 Reachability summary -/

section Reach

variable {W : Type u} {B : Type v}

/-- The set of per-account reachability relations. -/
def ReachSummary (acc : W → B → B → Prop) (F : W → Prop) : Set (B → B → Prop) :=
  {r | ∃ w, F w ∧ Route (acc w) = r}

/-- It is a function of the per-account relation summary. -/
theorem reachSummary_factors (acc : W → B → B → Prop) (F : W → Prop) :
    ReachSummary acc F = (fun r => Route r) '' RelSummary acc F := by
  ext r; constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨acc w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩

theorem possibleRoute_iff_reach (F : W → Prop) (acc : W → B → B → Prop) (a b : B) :
    PossibleRoute F acc a b ↔ ∃ r ∈ ReachSummary acc F, r a b := by
  constructor
  · rintro ⟨w, hw, hr⟩; exact ⟨_, ⟨w, hw, rfl⟩, hr⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hr⟩; exact ⟨w, hw, hr⟩

theorem everyRoute_iff_reach (F : W → Prop) (acc : W → B → B → Prop) (a b : B) :
    EveryRoute F acc a b ↔ (ReachSummary acc F).Nonempty ∧ ∀ r ∈ ReachSummary acc F, r a b := by
  constructor
  · rintro ⟨⟨w, hw⟩, h⟩
    exact ⟨⟨_, w, hw, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact h v hv⟩
  · rintro ⟨⟨_, w, hw, -⟩, h⟩
    exact ⟨⟨w, hw⟩, fun v hv => h _ ⟨v, hv, rfl⟩⟩

theorem reach_adequate_possible (𝒜 : Set (W → Prop)) (acc : W → B → B → Prop) (a b : B) :
    Adequate 𝒜 (ReachSummary acc) (fun F => PossibleRoute F acc a b) :=
  adequate_of_factors _ _ _ (fun S => ∃ r ∈ S, r a b) (fun F => possibleRoute_iff_reach F acc a b)

theorem reach_adequate_every (𝒜 : Set (W → Prop)) (acc : W → B → B → Prop) (a b : B) :
    Adequate 𝒜 (ReachSummary acc) (fun F => EveryRoute F acc a b) :=
  adequate_of_factors _ _ _ (fun S => S.Nonempty ∧ ∀ r ∈ S, r a b)
    (fun F => everyRoute_iff_reach F acc a b)

end Reach

/-- Points of the control. -/
inductive P | a | m₁ | m₂ | b
  deriving DecidableEq

/-- Four accounts: `p₁`, `p₂` route through `m₁`, `m₂` only; `q₁`, `q₂` add the direct edge. -/
inductive Acc | p₁ | p₂ | q₁ | q₂
  deriving DecidableEq

def accE : Acc → P → P → Prop
  | .p₁, .a, .m₁ | .p₁, .m₁, .b => True
  | .p₂, .a, .m₂ | .p₂, .m₂, .b => True
  | .q₁, .a, .m₁ | .q₁, .m₁, .b | .q₁, .a, .b => True
  | .q₂, .a, .m₂ | .q₂, .m₂, .b | .q₂, .a, .b => True
  | _, _, _ => False

/-- Reachability through `m`: `a ⇝ m`, `m ⇝ b`, `a ⇝ b`. -/
def reachVia (m : P) : P → P → Prop := fun x y =>
  (x = .a ∧ y = m) ∨ (x = m ∧ y = .b) ∨ (x = .a ∧ y = .b)

theorem transGen_eq {B : Type v} {r T : B → B → Prop} (h1 : ∀ x y, r x y → T x y)
    (h2 : ∀ x y z, T x y → T y z → T x z) (h3 : ∀ x y, T x y → Relation.TransGen r x y) :
    Relation.TransGen r = T := by
  funext x y; apply propext; constructor
  · intro h
    induction h with
    | single h => exact h1 _ _ h
    | tail _ hbc ih => exact h2 _ _ _ ih (h1 _ _ hbc)
  · exact h3 x y

theorem reach_eq (w : Acc) (m : P) (hm : m = .m₁ ∨ m = .m₂)
    (hw : (m = .m₁ ∧ (w = .p₁ ∨ w = .q₁)) ∨ (m = .m₂ ∧ (w = .p₂ ∨ w = .q₂))) :
    Route (accE w) = reachVia m := by
  apply transGen_eq
  · intro x y h
    rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      cases x <;> cases y <;> simp_all [accE, reachVia]
  · intro x y z h1 h2
    rcases hm with rfl | rfl <;> simp only [reachVia] at h1 h2 ⊢ <;>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · intro x y h
    have s1 : accE w .a m := by
      rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> trivial
    have s2 : accE w m .b := by
      rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> trivial
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .single s1
    · exact .single s2
    · exact (Relation.TransGen.single s1).tail s2

/-- **The reachability summary is not certified for a particular route.** Families `{p₁, p₂}` and
`{q₁, q₂}` have the same reachability relations; the direct path `a → b` is common to `q₁, q₂`,
and no path is common to `p₁, p₂`. -/
theorem reach_not_adequate_particular :
    ReachSummary accE (fun w => w = .p₁ ∨ w = .p₂) = ReachSummary accE (fun w => w = .q₁ ∨ w = .q₂) ∧
      ParticularRoute (fun w => w = .q₁ ∨ w = .q₂) accE .a .b ∧
      ¬ ParticularRoute (fun w => w = .p₁ ∨ w = .p₂) accE .a .b ∧
      ¬ Adequate {F : Acc → Prop | ∃ w, F w} (ReachSummary accE)
        (fun F => ParticularRoute F accE .a .b) := by
  have e1 := reach_eq .p₁ .m₁ (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩)
  have e2 := reach_eq .p₂ .m₂ (Or.inr rfl) (Or.inr ⟨rfl, Or.inl rfl⟩)
  have e3 := reach_eq .q₁ .m₁ (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩)
  have e4 := reach_eq .q₂ .m₂ (Or.inr rfl) (Or.inr ⟨rfl, Or.inr rfl⟩)
  have hS : ReachSummary accE (fun w => w = .p₁ ∨ w = .p₂) =
      ReachSummary accE (fun w => w = .q₁ ∨ w = .q₂) := by
    ext r; constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact ⟨.q₁, Or.inl rfl, by rw [e1, e3]⟩
      · exact ⟨.q₂, Or.inr rfl, by rw [e2, e4]⟩
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact ⟨.p₁, Or.inl rfl, by rw [e1, e3]⟩
      · exact ⟨.p₂, Or.inr rfl, by rw [e2, e4]⟩
  have hq : ParticularRoute (fun w => w = .q₁ ∨ w = .q₂) accE .a .b := by
    exact ⟨[], ⟨.q₁, Or.inl rfl⟩, fun w hw => by rcases hw with rfl | rfl <;> trivial⟩
  have hp : ¬ ParticularRoute (fun w => w = .p₁ ∨ w = .p₂) accE .a .b := by
    rintro ⟨ms, -, hms⟩
    have h1 := hms .p₁ (Or.inl rfl)
    have h2 := hms .p₂ (Or.inr rfl)
    rcases ms with _ | ⟨m, _ | ⟨m', t⟩⟩
    · exact h1
    · cases m <;> simp [PathIn, accE] at h1 h2
    · cases m <;> simp [PathIn, accE] at h1 h2
  refine ⟨hS, hq, hp, fun h => hp ((h _ ⟨.p₁, Or.inl rfl⟩ _ ⟨.q₁, Or.inl rfl⟩ hS).2 hq)⟩

/-- **The reachability summary is strictly coarser than the per-account relation summary.** -/
theorem reach_strictly_coarser :
    RelSummary accE (fun w => w = .p₁ ∨ w = .p₂) ≠ RelSummary accE (fun w => w = .q₁ ∨ w = .q₂) ∧
      ReachSummary accE (fun w => w = .p₁ ∨ w = .p₂) = ReachSummary accE (fun w => w = .q₁ ∨ w = .q₂) := by
  refine ⟨fun h => ?_, reach_not_adequate_particular.1⟩
  have : accE .q₁ ∈ RelSummary accE (fun w => w = .p₁ ∨ w = .p₂) := h ▸ ⟨.q₁, Or.inl rfl, rfl⟩
  obtain ⟨w, hw, he⟩ := this
  have hab : accE .q₁ .a .b := trivial
  rw [← he] at hab
  rcases hw with rfl | rfl <;> exact hab

/-! ## §2 Independent sets versus joint pairs -/

section Product

variable {W : Type u} {X : Type v} {Y : Type w}

/-- The joint image of two attributes on a family. -/
def JointImage (F : W → Prop) (f : W → X) (g : W → Y) : Set (X × Y) :=
  {p | ∃ w, F w ∧ f w = p.1 ∧ g w = p.2}

/-- Rectangular: any realized first value combines with any realized second value. -/
def Rectangular (F : W → Prop) (f : W → X) (g : W → Y) : Prop :=
  ∀ w w', F w → F w' → ∃ w'', F w'' ∧ f w'' = f w ∧ g w'' = g w'

theorem joint_subset_product (F : W → Prop) (f : W → X) (g : W → Y) :
    JointImage F f g ⊆ (f '' {w | F w}) ×ˢ (g '' {w | F w}) := by
  rintro ⟨x, y⟩ ⟨w, hw, rfl, rfl⟩; exact ⟨⟨w, hw, rfl⟩, ⟨w, hw, rfl⟩⟩

/-- **Separately stored sets rejoin exactly on rectangular families.** -/
theorem product_eq_joint_iff (F : W → Prop) (f : W → X) (g : W → Y) :
    (f '' {w | F w}) ×ˢ (g '' {w | F w}) = JointImage F f g ↔ Rectangular F f g := by
  constructor
  · intro h w w' hw hw'
    have : (f w, g w') ∈ JointImage F f g := h ▸ ⟨⟨w, hw, rfl⟩, ⟨w', hw', rfl⟩⟩
    obtain ⟨w'', hw'', h1, h2⟩ := this
    exact ⟨w'', hw'', h1, h2⟩
  · intro hR
    apply Set.Subset.antisymm _ (joint_subset_product F f g)
    rintro ⟨x, y⟩ ⟨⟨w, hw, rfl⟩, ⟨w', hw', rfl⟩⟩
    obtain ⟨w'', hw'', h1, h2⟩ := hR w w' hw hw'
    exact ⟨w'', hw'', h1, h2⟩

/-- **A spurious pair.** On the diagonal family the product of the stored sets contains
`(false, true)`, which no account realizes. (The third conjunct only records that the per-account
identity `id w = id w` is entailed; it is tautological. The theorem does not state that "the two
values agree" fails on the product; that reading follows from the first two conjuncts by
inspection, not from a proved clause.) -/
theorem spurious_pair :
    let F : Bool → Prop := fun _ => True
    ((false, true) ∈ ((id : Bool → Bool) '' {w | F w}) ×ˢ ((id : Bool → Bool) '' {w | F w})) ∧
      (false, true) ∉ JointImage F id id ∧ Entailed F (fun w => id w = id w) := by
  intro F
  refine ⟨⟨⟨false, trivial, rfl⟩, ⟨true, trivial, rfl⟩⟩, ?_, ⟨⟨true, trivial⟩, fun _ _ => rfl⟩⟩
  rintro ⟨w, -, h1, h2⟩; simp only [id] at h1 h2; rw [h1] at h2; cases h2

end Product

/-! ## §3 Join on a shared attribute -/

section NatJoin

variable {A : Type u} {B : Type v} {C : Type w}

def projAB (T : Set (A × B × C)) : Set (A × B) := {p | ∃ c, (p.1, p.2, c) ∈ T}
def projBC (T : Set (A × B × C)) : Set (B × C) := {p | ∃ a, (a, p.1, p.2) ∈ T}

/-- The natural join of the two stored projections. -/
def natJoin (T : Set (A × B × C)) : Set (A × B × C) :=
  {t | (t.1, t.2.1) ∈ projAB T ∧ (t.2.1, t.2.2) ∈ projBC T}

/-- Multivalued dependency `B ↠ C`. -/
def MVD (T : Set (A × B × C)) : Prop :=
  ∀ a a' b c c', (a, b, c) ∈ T → (a', b, c') ∈ T → (a, b, c') ∈ T

/-- Functional dependency `B → C`. -/
def FD (T : Set (A × B × C)) : Prop :=
  ∀ a a' b c c', (a, b, c) ∈ T → (a', b, c') ∈ T → c = c'

theorem subset_natJoin (T : Set (A × B × C)) : T ⊆ natJoin T := by
  rintro ⟨a, b, c⟩ h; exact ⟨⟨c, h⟩, ⟨a, h⟩⟩

/-- **Lossless join iff the multivalued dependency.** -/
theorem natJoin_eq_iff_mvd (T : Set (A × B × C)) : natJoin T = T ↔ MVD T := by
  constructor
  · intro h a a' b c c' h1 h2
    have : (a, b, c') ∈ natJoin T := ⟨⟨c, h1⟩, ⟨a', h2⟩⟩
    rwa [h] at this
  · intro hM
    apply Set.Subset.antisymm _ (subset_natJoin T)
    rintro ⟨a, b, c'⟩ ⟨⟨c, h1⟩, ⟨a', h2⟩⟩
    exact hM a a' b c c' h1 h2

theorem mvd_of_fd {T : Set (A × B × C)} (h : FD T) : MVD T := by
  intro a a' b c c' h1 h2
  rwa [← h a a' b c c' h1 h2]

/-- **A spurious tuple without the dependency.** -/
theorem spurious_tuple :
    let T : Set (Bool × Unit × Bool) := {(false, (), false), (true, (), true)}
    (false, (), true) ∈ natJoin T ∧ (false, (), true) ∉ T ∧ ¬ MVD T := by
  intro T
  have hj : (false, (), true) ∈ natJoin T :=
    ⟨⟨false, Or.inl rfl⟩, ⟨true, Or.inr rfl⟩⟩
  have hn : (false, (), true) ∉ T := by
    rintro (h | h) <;> simp at h
  exact ⟨hj, hn, fun hM => hn (hM false true () false true (Or.inl rfl) (Or.inr rfl))⟩

end NatJoin

end CascadeGen9.BookI.Joins
