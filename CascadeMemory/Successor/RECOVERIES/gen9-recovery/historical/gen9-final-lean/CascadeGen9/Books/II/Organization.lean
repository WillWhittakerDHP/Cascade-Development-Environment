import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I

/-!
# Book II · Fixed membership and the first organizational connection (2March01 candidate)

STATUS: 2March01 Steward construction, proposed, **not seated**. Developed against the exact
1March05 Book I working candidate r6 (provisional; not a stable Book I release). Imports Book I
through `CascadeGen9.Books.I`; does not import the inherited `BookII.Assembly` chapter.

## Question (queue items 4, 16; Book II use of 17)

When compatible accounts agree on one whole and on which bearers belong to it, what does that
settle about how those members connect? Can an additional record warrant one connection while more
than one complete organization of the whole survives?

## Account

* **Grain and accounts.** `B` is the type of bearers registered at a stated grain; `σ` is a type
  of accounts and a family `F : σ → Prop` selects the compatible ones (Book I families). The whole
  is fixed by the setting: one `OrgFrame` concerns one whole. Its identity is a premise of every
  use, warranted (or not) by the record outside this module.
* **Membership** `O.mem s b`: in account `s`, `b` is a member of the whole. **Fixed membership**
  (`FixedMembership F M`): every compatible account has the same member predicate `M`.
* **Direct organization** `O.rel s a b`: in account `s`, the stated organizational relation holds
  from `a` to `b`. The relation is left **uninterpreted**: no symmetry, direction, adjacency,
  passage, fastening or one-step meaning is assumed here. Each use names its interpretation and
  what the record must warrant. `EndsAreMembers F` is the named well-formedness premise that related
  endpoints are members; it is assumed only where stated.
* **Three notions kept apart.** Co-membership (`CoMember`: both bearers belong to the whole),
  overlap (`Overlap`: two selected subsets share a bearer) and direct organization (`Rel`).
* **Verdicts are Book I's.** An organization query `Rel a b` is judged on a family by the pinned
  `Cascade.QuestionStatus` verdicts `Entailed`, `Excluded`, `MixedAnswers`, `Inconsistent`, used
  through Book I `Records` (`qualify`, `Inquiry`, `HasVerdict`) and `Determination`
  (`DeterminesOn`). "Holds in at least one compatible account" is Book I `Grain.Possible`; pooling
  and route summaries are Book I `Summaries.Pooled` and `Summaries.EveryRoute`.

## Results

* Fixed membership settles co-membership across the family (`comember_entailed`), but **does not
  determine the relation**: two compatible accounts with the same members and different values of
  `rel a b` make the query mixed and refute `DeterminesOn F O.mem (Rel a b)`
  (`rel_not_determined_of_split`). Separating control at one abstract grain:
  `Examples.membership_not_determine_relation`.
* **A record of membership alone cannot settle organization.** If a qualification depends on the
  account only through its member predicate, on a fixed-membership family it removes every account
  or none (`membership_record_all_or_none`); so it never turns a mixed organization query into an
  entailed or excluded one (`membership_record_keeps_mixed`).
* **The four statuses are distinct** for organization queries: possible (Book I `Grain.Possible`)
  versus `Entailed` (`possible_of_entailed`, `Examples.possible_not_entailed`), `Excluded`
  (`excluded_iff_not_possible`), `MixedAnswers` (`mixed_iff_possible_both`), `Inconsistent`
  (`inconsistent_iff_not_possible_true`), and all four occur on one fixed-membership frame
  (`Examples.four_statuses`).
* **One connection warranted, organization open.** `settles_one_leaves_open` is a *packaging
  lemma*: it assembles its premises (a reading law `Warrants` carrying `rel a b` under the record
  `q`, and two surviving accounts that differ on another pair) into Book I verdicts. Its content is
  in what it keeps apart, not in a deep derivation: the reading law is a premise (taking the query
  itself as `q` satisfies it trivially, so every use must say what independent observation `q` is
  and what warrants the law), and the theorem does not make the record warrant it. The
  substantive companion is `settling_record_not_membership_only`: any record that turns a mixed
  organization query into an entailed one on a fixed-membership family cannot depend on membership
  alone. The CP09 case shows the reading law doing the work: without it the same observation
  leaves the connection mixed (`Cases.SuspendedCeilingHanger.record_without_reading_law`). Pooling
  the accounts' relations (Book I `Summaries.Pooled`) does not give an account
  (`Examples.pooled_relation_not_an_account`).
* **Shared subsets.** Overlap gives exactly a shared bearer (`overlap_iff`); if one subset lies
  inside the whole, that bearer is a member (`overlap_member`). It warrants no relation: a frame
  where two subsets of members overlap and no two bearers are related (`Examples.overlap_no_rel`).
  Read through the inherited membership incidence, overlap is the `LabelSteps` lift of identity
  (`overlap_iff_labelSteps_eq`), not the lift of the relation.
* **Bounded follow-through (overlap branch).** If each of two overlapping subsets is internally
  route-connected by the relation (read without direction, Book I `OneStep.Connected`), every
  member of one reaches every member of the other by a Book I route through the shared bearer
  (`route_of_overlap`). The route is not a direct relation (`Examples.route_not_direct`), and
  overlap without internal connectedness gives no route (`Examples.overlap_no_route`). These routes
  may pass through any bearer, member or not. **Recorded Book I gap:** a route kept inside the
  members would use Book I `OneStep.RouteVia (Connected r) mem`; the step waiting is the
  members-only form of `route_of_overlap`, which needs the missing Book I lemma
  `OneStep.routeVia_trans : RouteVia r I a m → RouteVia r I m b → m ∈ I → RouteVia r I a b`.
  The general form of `membership_record_all_or_none` (a qualification factoring through an
  observation that is constant on the family keeps all or none of it) also belongs in Book I
  `Records`; the Book II lemma is proved directly and does not wait on it.

No axiom is added; no `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.Organization

open Cascade.QuestionStatus
open CascadeGen9.BookI

universe u v

/-- **Organization data at a stated grain.** For each account `s`: which bearers are members of
the one whole (`mem s`), and a binary organizational relation between bearers (`rel s`). The
relation is uninterpreted here. -/
structure OrgFrame (σ : Type u) (B : Type v) where
  mem : σ → B → Prop
  rel : σ → B → B → Prop

section General

variable {σ : Type u} {B : Type v} (O : OrgFrame σ B)

/-- **Fixed membership:** every account of the family has member predicate `M`. -/
def OrgFrame.FixedMembership (F : σ → Prop) (M : B → Prop) : Prop := ∀ s, F s → O.mem s = M

/-- **Well-formedness premise (named):** in every account of the family, related endpoints are
members of the whole. -/
def OrgFrame.EndsAreMembers (F : σ → Prop) : Prop :=
  ∀ s, F s → ∀ a b, O.rel s a b → O.mem s a ∧ O.mem s b

/-- **Co-membership:** in account `s`, both bearers belong to the whole. -/
def OrgFrame.CoMember (a b : B) : σ → Prop := fun s => O.mem s a ∧ O.mem s b

/-- **Direct organization query:** in account `s`, the stated relation holds from `a` to `b`. -/
def OrgFrame.Rel (a b : B) : σ → Prop := fun s => O.rel s a b

/-- **Overlap** of two account-indexed subsets of bearers: in account `s` they share a bearer. -/
def Overlap (S T : σ → B → Prop) : σ → Prop := fun s => ∃ m, S s m ∧ T s m

/-- **Reading law (named premise):** on the family, every account satisfying the record
qualification `q` has the relation from `a` to `b`. It states how the record is interpreted; its
warrant lies outside the mathematics. Taking `q` to be the query itself satisfies it trivially, so a
use must identify `q` as an observation separate from the relation and say what warrants the law. -/
def OrgFrame.Warrants (F : σ → Prop) (q : Records.Qualification σ) (a b : B) : Prop :=
  ∀ s, F s → q s → O.rel s a b

/-! ### Membership and co-membership -/

/-- Fixed membership settles co-membership of two members in every compatible account. -/
theorem comember_of_fixed {F : σ → Prop} {M : B → Prop} (hF : O.FixedMembership F M) {a b : B}
    (ha : M a) (hb : M b) : ∀ s, F s → O.CoMember a b s := by
  intro s hs
  rw [OrgFrame.CoMember, hF s hs]
  exact ⟨ha, hb⟩

/-- On an inhabited fixed-membership family, co-membership of two members is entailed. -/
theorem comember_entailed {F : σ → Prop} {M : B → Prop} (hF : O.FixedMembership F M)
    (hne : ∃ s, F s) {a b : B} (ha : M a) (hb : M b) : Entailed F (O.CoMember a b) :=
  ⟨hne, comember_of_fixed O hF ha hb⟩

/-- **Membership does not determine organization.** Two compatible accounts with the same
members and different values of the relation on `(a, b)`: the query is mixed and is not
determined by membership on the family. -/
theorem rel_not_determined_of_split {F : σ → Prop} {M : B → Prop} (hF : O.FixedMembership F M)
    {s₁ s₂ : σ} (h₁ : F s₁) (h₂ : F s₂) {a b : B} (hr₁ : O.rel s₁ a b) (hr₂ : ¬ O.rel s₂ a b) :
    MixedAnswers F (O.Rel a b) ∧ ¬ Determination.DeterminesOn F O.mem (O.Rel a b) := by
  refine ⟨⟨⟨s₁, h₁, hr₁⟩, ⟨s₂, h₂, hr₂⟩⟩, fun hd => ?_⟩
  rw [Determination.determinesOn_iff] at hd
  have he : O.mem s₁ = O.mem s₂ := (hF s₁ h₁).trans (hF s₂ h₂).symm
  exact hr₂ ((hd s₁ s₂ h₁ h₂ he).mp hr₁)

/-! ### A record of membership alone -/

/- Source and dependency record (routine v0.1.2, step 3). The general rule (a qualification that
factors through an observation constant on the family keeps all or none of it) uses only Book I
`Records` and `Determination` concepts; natural home Book I `Records`. Half of it is already there
(`Records.qualify_of_not_discriminates`); the factoring step and the all-or-none dichotomy are
missing (queued).
The Book II-specific concept is the member predicate as that observation. Proved directly here; no
Book II step waits on the Book I placement. -/

/-- **A membership-only record removes every account or none.** If the qualification depends on
an account only through its member predicate, then on a fixed-membership family it either keeps
the family or empties it. -/
theorem membership_record_all_or_none {F : σ → Prop} {M : B → Prop} (hF : O.FixedMembership F M)
    (g : (B → Prop) → Prop) :
    Records.qualify F (fun s => g (O.mem s)) = F ∨
      Inconsistent (Records.qualify F (fun s => g (O.mem s))) := by
  by_cases hg : g M
  · left
    funext s
    apply propext
    exact ⟨fun h => h.1, fun h => ⟨h, by show g (O.mem s); rw [hF s h]; exact hg⟩⟩
  · right
    rintro ⟨s, hs, hq⟩
    exact hg (by have := hq; rw [hF s hs] at this; exact this)

/-- **So a membership-only record never settles a mixed organization query**: the qualified
family is either still mixed or inconsistent. -/
theorem membership_record_keeps_mixed {F : σ → Prop} {M : B → Prop} (hF : O.FixedMembership F M)
    (g : (B → Prop) → Prop) {a b : B} (hmix : MixedAnswers F (O.Rel a b)) :
    MixedAnswers (Records.qualify F (fun s => g (O.mem s))) (O.Rel a b) ∨
      Inconsistent (Records.qualify F (fun s => g (O.mem s))) := by
  rcases membership_record_all_or_none O hF g with h | h
  · left; rw [h]; exact hmix
  · right; exact h

/-! ### The four statuses for an organization query -/

/-- Entailed implies possible (Book I `Grain.Possible`). -/
theorem possible_of_entailed {F φ : σ → Prop} (h : Entailed F φ) : Grain.Possible F φ :=
  let ⟨⟨s, hs⟩, hall⟩ := h; ⟨s, hs, hall s hs⟩

/-- On an inhabited family, excluded is exactly: possible in no compatible account. -/
theorem excluded_iff_not_possible {F φ : σ → Prop} (hne : ∃ s, F s) :
    Excluded F φ ↔ ¬ Grain.Possible F φ := by
  constructor
  · rintro ⟨-, h⟩ ⟨s, hs, hφ⟩; exact h s hs hφ
  · intro h; exact ⟨hne, fun s hs hφ => h ⟨s, hs, hφ⟩⟩

/-- Mixed is exactly: the query is possible and so is its negation. -/
theorem mixed_iff_possible_both {F φ : σ → Prop} :
    MixedAnswers F φ ↔ Grain.Possible F φ ∧ Grain.Possible F (fun s => ¬ φ s) := Iff.rfl

/-- Inconsistent is exactly: no compatible account at all. -/
theorem inconsistent_iff_not_possible_true {F : σ → Prop} :
    Inconsistent F ↔ ¬ Grain.Possible F (fun _ => True) :=
  ⟨fun h ⟨s, hs, _⟩ => h ⟨s, hs⟩, fun h ⟨s, hs⟩ => h ⟨s, hs, trivial⟩⟩

/-! ### One connection warranted while the organization stays open -/

/- Source and dependency record (routine v0.1.2, step 3). Apart from the fixed-membership conjunct,
this packaging lemma is stated with Book I concepts (family, qualification, per-account relation,
verdicts); it adds no step beyond Book I definitions (cf. `Records.qualify_mixed_iff`,
`Records.entailed_of_qualify_by_query`, `Records.law_excludes_antecedent`), though Book I has no
named theorem for its entailment step. The Book II-specific content is the reading of `rel`
as organization of one whole with fixed members, and the separation of the record from the
reading law, demonstrated on CP09 (`record_without_reading_law`, `after_record`). -/

/-- **One connection warranted, organization open** (packaging lemma: it assembles its premises
into Book I verdicts; the reading law `hw` is a premise). Fixed membership, a record qualification
`q` with a reading law carrying `rel a b`, and two accounts surviving the record that differ on
`rel c d`. After the record: `rel a b` is entailed, `rel c d` is mixed, membership is still fixed,
and the two surviving complete organizations differ. -/
theorem settles_one_leaves_open {F : σ → Prop} {M : B → Prop} (hF : O.FixedMembership F M)
    {q : Records.Qualification σ} {a b c d : B} (hw : O.Warrants F q a b) {s₁ s₂ : σ}
    (h₁ : Records.qualify F q s₁) (h₂ : Records.qualify F q s₂)
    (hc₁ : O.rel s₁ c d) (hc₂ : ¬ O.rel s₂ c d) :
    Entailed (Records.qualify F q) (O.Rel a b) ∧
      MixedAnswers (Records.qualify F q) (O.Rel c d) ∧
      O.FixedMembership (Records.qualify F q) M ∧
      O.rel s₁ ≠ O.rel s₂ := by
  refine ⟨⟨⟨s₁, h₁⟩, fun s hs => hw s hs.1 hs.2⟩, ⟨⟨s₁, h₁, hc₁⟩, ⟨s₂, h₂, hc₂⟩⟩,
    fun s hs => hF s hs.1, fun he => hc₂ ?_⟩
  rw [← he]; exact hc₁

/-- The same result through Book I's inquiry verdicts: opened on `F` with the record, the
warranted query has verdict `entailed` and the other has verdict `mixed`. -/
theorem settles_one_leaves_open_verdicts {F : σ → Prop} {M : B → Prop}
    (hF : O.FixedMembership F M) {q : Records.Qualification σ} {a b c d : B}
    (hw : O.Warrants F q a b) {s₁ s₂ : σ} (h₁ : Records.qualify F q s₁)
    (h₂ : Records.qualify F q s₂) (hc₁ : O.rel s₁ c d) (hc₂ : ¬ O.rel s₂ c d) :
    Records.HasVerdict (Records.Inquiry.openWith F q) (O.Rel a b) .entailed ∧
      Records.HasVerdict (Records.Inquiry.openWith F q) (O.Rel c d) .mixed :=
  let h := settles_one_leaves_open O hF hw h₁ h₂ hc₁ hc₂
  ⟨h.1, h.2.1⟩

/-- **A record that settles a mixed organization query is not about membership alone.** On a
fixed-membership family where `rel a b` is mixed, if qualifying by `q` makes `rel a b` entailed,
then `q` is not a function of the member predicate. -/
theorem settling_record_not_membership_only {F : σ → Prop} {M : B → Prop}
    (hF : O.FixedMembership F M) {q : Records.Qualification σ} {a b : B}
    (hmix : MixedAnswers F (O.Rel a b)) (hset : Entailed (Records.qualify F q) (O.Rel a b)) :
    ¬ ∃ g : (B → Prop) → Prop, ∀ s, F s → (q s ↔ g (O.mem s)) := by
  rintro ⟨g, hg⟩
  have hq : Records.qualify F q = Records.qualify F (fun s => g (O.mem s)) := by
    funext s; apply propext
    exact ⟨fun h => ⟨h.1, (hg s h.1).mp h.2⟩, fun h => ⟨h.1, (hg s h.1).mpr h.2⟩⟩
  rw [hq] at hset
  rcases membership_record_keeps_mixed O hF g hmix with h | h
  · obtain ⟨-, ⟨s, hs, hn⟩⟩ := h
    exact hn (hset.2 s hs)
  · exact h hset.1

/-! ### Shared subsets -/

/-- Overlap is exactly a shared bearer. -/
theorem overlap_iff (S T : σ → B → Prop) (s : σ) :
    Overlap S T s ↔ ∃ m, S s m ∧ T s m := Iff.rfl

/-- If the first subset lies inside the whole, a shared bearer is a member. Nothing about the
relation follows. -/
theorem overlap_member {S T : σ → B → Prop} {s : σ} (hS : ∀ x, S s x → O.mem s x)
    (h : Overlap S T s) : ∃ m, S s m ∧ T s m ∧ O.mem s m :=
  let ⟨m, hm, hm'⟩ := h; ⟨m, hm, hm', hS m hm⟩

/-! ### Comparison with the inherited membership incidence -/

/-- **Overlap is the inherited label lift of identity.** Reading subsets as labels of a membership
incidence `Mi : B → G → Prop` (inherited `Cascade.Coarsening.Incidences`), two labels share a
bearer exactly when the inherited `LabelSteps` lift of the identity relation joins them. The lift
of the organizational relation, `LabelSteps Mi rel`, is a different query; overlap does not supply
it (`Examples.overlap_no_rel`). -/
theorem overlap_iff_labelSteps_eq {G : Type v} (Mi : B → G → Prop) (g h : G) :
    (∃ m, Mi m g ∧ Mi m h) ↔ Cascade.Coarsening.Incidences.LabelSteps Mi Eq g h :=
  ⟨fun ⟨m, hg, hh⟩ => ⟨m, m, hg, rfl, hh⟩, fun ⟨x, _, hg, hxy, hh⟩ => ⟨x, hg, hxy ▸ hh⟩⟩

/-! ### Follow-through: routes through a shared bearer -/

/-- A subset is **internally route-connected** in an account: any two distinct members of it are
joined by a Book I route of the relation read without direction, through any bearers. -/
def OrgFrame.RouteConnected (s : σ) (S : B → Prop) : Prop :=
  ∀ x y, S x → S y → x ≠ y → BookI.OneStep.Route (BookI.OneStep.Connected (O.rel s)) x y

/- Source and dependency record (routine v0.1.2, step 3). Uses Mathlib `Relation.TransGen.trans`
and Book I `OneStep.Route`/`Connected`; no organizational concept does essential work, so the
general rule is Book I-statable (natural home `OneStep`) and is proved locally pending placement.
The members-only form (`RouteVia (Connected r) mem`) waits on the missing Book I lemma
`OneStep.routeVia_trans`. Demonstrated on CP08 (`route_between_sites`). -/

/-- **Route through a shared bearer.** If two subsets are each internally route-connected and
share the bearer `m`, every member of the first reaches every member of the second by a route of
the undirected relation (or is the same bearer). -/
theorem route_of_overlap {s : σ} {S T : B → Prop} (hS : O.RouteConnected s S)
    (hT : O.RouteConnected s T) {m : B} (hmS : S m) (hmT : T m) {a b : B} (ha : S a) (hb : T b) :
    a = b ∨ BookI.OneStep.Route (BookI.OneStep.Connected (O.rel s)) a b := by
  by_cases ham : a = m
  · subst ham
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (hT a b hmT hb hab)
  · by_cases hmb : m = b
    · subst hmb; exact Or.inr (hS a m ha hmS ham)
    · by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr (Relation.TransGen.trans (hS a m ha hmS ham) (hT m b hmT hb hmb))

end General

/-! ## Mathematical controls at one abstract grain -/

namespace Examples

/-- Three bearers at one abstract grain. -/
inductive Bx | p | q | r
  deriving DecidableEq

/-- Two accounts. -/
inductive Ax | one | two
  deriving DecidableEq

/-- **The separating pair.** Both accounts have the same whole and the same members (all three
bearers). In account `one` the relation joins `p` to `q`; in account `two` it joins `p` to `r`. -/
def sep : OrgFrame Ax Bx where
  mem := fun _ _ => True
  rel := fun s x y => match s with
    | .one => x = .p ∧ y = .q
    | .two => x = .p ∧ y = .r

/-- The compatible family: both accounts. -/
def Fsep : Ax → Prop := fun _ => True

theorem sep_fixed : sep.FixedMembership Fsep (fun _ => True) := fun _ _ => rfl

theorem sep_ends : sep.EndsAreMembers Fsep := fun _ _ _ _ _ => ⟨trivial, trivial⟩

/-- **Separating control.** Same whole, same members, different relation: `p`–`q` is mixed and
not determined by membership, while co-membership of `p` and `q` is entailed. -/
theorem membership_not_determine_relation :
    Entailed Fsep (sep.CoMember .p .q) ∧ MixedAnswers Fsep (sep.Rel .p .q) ∧
      ¬ Determination.DeterminesOn Fsep sep.mem (sep.Rel .p .q) ∧ sep.rel .one ≠ sep.rel .two := by
  have h := rel_not_determined_of_split sep sep_fixed (s₁ := .one) (s₂ := .two) trivial trivial
    (a := .p) (b := .q) ⟨rfl, rfl⟩ (fun h => by cases h.2)
  refine ⟨comember_entailed sep sep_fixed ⟨.one, trivial⟩ trivial trivial, h.1, h.2, fun he => ?_⟩
  have : sep.rel .two .p .q := he ▸ (⟨rfl, rfl⟩ : sep.rel .one .p .q)
  cases this.2

/-- Possible is weaker than entailed: `p`–`q` is possible on the family and not entailed. -/
theorem possible_not_entailed :
    Grain.Possible Fsep (sep.Rel .p .q) ∧ ¬ Entailed Fsep (sep.Rel .p .q) :=
  ⟨⟨.one, trivial, rfl, rfl⟩, fun ⟨_, h⟩ => by have := (h .two trivial).2; cases this⟩

/-- **All four statuses on one fixed-membership frame**: `p`–`q` on `{one}` is entailed, `q`–`p`
on `{one, two}` is excluded, `p`–`q` on `{one, two}` is mixed, and the empty family is
inconsistent. -/
theorem four_statuses :
    Entailed (fun s => s = Ax.one) (sep.Rel .p .q) ∧ Excluded Fsep (sep.Rel .q .p) ∧
      MixedAnswers Fsep (sep.Rel .p .q) ∧ Inconsistent (fun _ : Ax => False) := by
  refine ⟨⟨⟨.one, rfl⟩, fun s hs => by subst hs; exact ⟨rfl, rfl⟩⟩,
    ⟨⟨.one, trivial⟩, fun s _ h => ?_⟩, membership_not_determine_relation.2.1,
    fun ⟨_, h⟩ => h⟩
  cases s <;> cases h.1

/-- **Pooling is not an account.** The Book I pooled summary (`Summaries.Pooled`, the union of the
accounts' relations) relates `p` to both `q` and `r`, a combination that holds in no compatible
account of the separating pair. -/
theorem pooled_relation_not_an_account :
    Summaries.Pooled Fsep sep.rel .p .q ∧ Summaries.Pooled Fsep sep.rel .p .r ∧
      ¬ ∃ s, Fsep s ∧ sep.rel s .p .q ∧ sep.rel s .p .r := by
  refine ⟨⟨.one, trivial, rfl, rfl⟩, ⟨.two, trivial, rfl, rfl⟩, ?_⟩
  rintro ⟨s, -, h₁, h₂⟩
  cases s
  · cases h₂.2
  · cases h₁.2

/-- One account, no relation at all, every bearer a member. -/
def bare : OrgFrame Unit Bx where
  mem := fun _ _ => True
  rel := fun _ _ _ => False

/-- **Overlap warrants no relation.** The subsets `{p, q}` and `{q, r}` of members overlap at `q`,
and no two bearers are related, not even to the shared bearer. -/
theorem overlap_no_rel :
    Overlap (fun (_ : Unit) (x : Bx) => x = .p ∨ x = .q) (fun _ (x : Bx) => x = .q ∨ x = .r) () ∧
      ∀ x y, ¬ bare.rel () x y :=
  ⟨⟨.q, Or.inr rfl, Or.inl rfl⟩, fun _ _ h => h⟩

/-- **Overlap without internal connectedness gives no route.** -/
theorem overlap_no_route : ¬ BookI.OneStep.Route (BookI.OneStep.Connected (bare.rel ())) .p .r := by
  intro h
  cases h with
  | single h => exact h.elim id id
  | tail _ h => exact h.elim id id

/-- A chain `p — q — r` in one account. -/
def chain : OrgFrame Unit Bx where
  mem := fun _ _ => True
  rel := fun _ x y => (x = .p ∧ y = .q) ∨ (x = .q ∧ y = .r)

/-- **The route through the shared bearer is not a direct relation.** In the chain, `{p, q}` and
`{q, r}` are each route-connected and share `q`; `p` reaches `r`, and `p` is not related to `r` in
either direction. -/
theorem route_not_direct :
    BookI.OneStep.Route (BookI.OneStep.Connected (chain.rel ())) .p .r ∧
      ¬ BookI.OneStep.Connected (chain.rel ()) .p .r := by
  have hS : chain.RouteConnected () (fun x => x = .p ∨ x = .q) := by
    intro x y hx hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Relation.TransGen.single (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact Relation.TransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact absurd rfl hxy
  have hT : chain.RouteConnected () (fun x => x = .q ∨ x = .r) := by
    intro x y hx hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Relation.TransGen.single (Or.inl (Or.inr ⟨rfl, rfl⟩))
    · exact Relation.TransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact absurd rfl hxy
  refine ⟨?_, ?_⟩
  · rcases route_of_overlap chain hS hT (m := .q) (Or.inr rfl) (Or.inl rfl) (a := .p) (b := .r)
      (Or.inl rfl) (Or.inr rfl) with h | h
    · cases h
    · exact h
  · rintro (h | h)
    · rcases h with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · cases h₂
      · cases h₁
    · rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · cases h₁
      · cases h₁

end Examples

end CascadeGen9.BookII.Organization
