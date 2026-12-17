import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Patterns
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Organization

/-!
# Book II · Relations, organizational patterns and open complete accounts (2March02 candidate)

STATUS: 2March02 Steward construction, proposed, **not seated**. Developed against the exact
2March01 portable baseline (Book I r6 + Book II F1a). Additive: `Organization` is unchanged and is
used, not restated. General rules that need only Book I concepts are in the proposed Book I module
`CascadeGen9.Books.I.Patterns` and are called from here. (2March04 interface migration: the module was
`CascadeGen9.Books.I.Laws`; `LawOn` is now `MatchesOn` and the four control names `law_not_query`,
`no_law_control`, `law_bearing_control`, `mixed_law_control` are now `pattern_not_query`,
`no_pattern_control`, `pattern_bearing_control`, `mixed_pattern_control`; statements unchanged under the
map. r6 `Records.law_excludes_antecedent` keeps its name.)

## Question

When organization is represented by account-indexed membership and bearer-to-bearer relations, what
can separately stated organizational patterns and warranted record qualifications make us infer about
another relation while complete organization accounts remain possible?

**Book II boundary.** This module works inside the scoped bearer-level representation recorded in
the Book II boundary note (maintained home: the Book II plan in common `CURRENT.md`). It installs no
incidence, end, port, contact, spatial position or mechanism, and reads no bearer relation as one.

## Five things kept apart

1. **A relation value in one complete account**: `R.rel n s a b` — in account `s`, the relation named
   `n` holds from `a` to `b`. A `RelFrame` carries several *named* relations; every application states
   each name's interpretation and direction. Nothing about a name (symmetry, transitivity,
   functionality, exclusivity, reachability, support, causation) is assumed by the frame.
2. **An organizational pattern**: an account predicate relating at least two independently represented
   relation facts of the same account (`Composes`, `Excludes`, `Functional`, `Converse`; the 2March01
   well-formedness premise `OrgFrame.EndsAreMembers` is used in the same role). A pattern is a *premise*:
   `Patterns.MatchesOn F L` says it holds throughout a family, and its warrant lies outside the mathematics.
   On an inhabited family `MatchesOn` is the same proposition as `Entailed` (`Patterns.matchesOn_iff_entailed`):
   pattern and query differ in role and warrant, not type. A pattern can hold in some compatible accounts and
   not in others; then it is not `MatchesOn` the family.
3. **A record qualification** `q` from an observation read under a stated reading (Book I
   `Records`; `Patterns.Reading`). Adopting a pattern that fails somewhere also restricts a family by the same
   Book I operation (`Records.qualify`); what separates the two is warrant and behaviour under
   information change: withdrawing or reinterpreting a record leaves an adopted pattern in place (§5).
4. **A query** about a relation or a combination of relations, evaluated per account.
5. **The Book I verdict** over the surviving family (`Entailed`, `Excluded`, `MixedAnswers`,
   `Inconsistent`).

## Results

* **Pattern-mediated inference** (§2) through `Patterns.entailed_of_pattern` and
  `Records.law_excludes_antecedent`: composition (`composes_entailed`, with per-account witnesses
  allowed to vary), exclusivity (`excludes_excluded`), functionality (`functional_excluded`), converse
  (`converse_entailed`), a scoped pattern (`composes_conditional`). Each needs the pattern premise and the
  antecedent facts *in the same account*.
* **Joint-account discipline** (§3): the joint profile summary (each account's membership with all of
  its named relations together) carries every verdict of every profile query; this is the pinned
  `Cascade.Grain.hide_*_iff` read through the profile map (`jointSummary_adequate_*`). The per-relation
  pooled summary is not certified: two families with the same pooled relations for every name, the
  composition pattern holding throughout both, differ on entailment of the pattern's consequent
  (`pooled_not_adequate`); pooled premises with the pattern throughout can coexist with an excluded
  consequent (`Examples.pooled_premises_false_conclusion`). The settled-edges summary is sound for
  the pattern's entailment (`composes_entailed_of_common`) but cannot carry a conclusion whose witnesses
  vary (`Examples.common_hides_varying_witness`). The exact boundary for any summary is Book I
  `Summaries.adequate_iff_factors`; the results here are sufficient conditions and separating
  counterexamples, not a least summary.
* **Separating controls at one stated grain** (§4): no-pattern, pattern-bearing, open-organization,
  mixed-pattern, inconsistency; each with the non-identities showing the pattern is not its conclusion.
* **Information change** (§5): adding a record is restriction (`Records.qualify_le`); withdrawing a
  record is not, and can reopen (`Records.reopen_not_restriction`); reinterpreting a record under a
  changed reading is neither; expanding the bearer register preserves queries about listed
  bearers but not quantified ones; merging relation names and coarsening the bearer grain can each
  break a pattern (`Examples.merge_breaks_functional`, `Examples.coarsen_breaks_composes`).
* **Adequacy sentinel** (§6): bearer-level adequacy for a richer query is Book I determination by the
  bearer-level description (`BearerAdequate`); a conflating pair refutes it (Book I
  `Determination.not_determinesOn_of_pair`); mixed verdicts are not inadequacy
  (`Examples.mixed_but_adequate`); settled bearer-level verdicts do not certify adequacy
  (`Examples.settled_bearer_not_adequate`); a pair separated by a declared finer bearer grain is not a
  genuine witness (`separated_by_finer_not_witness`, `Examples.coarse_apparent_join`).

No axiom is added; no `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.Relations

open Cascade.QuestionStatus
open CascadeGen9.BookI
open CascadeGen9.BookII.Organization

universe u v w x

/-! ## §1 Frames with several named relations, and organizational patterns -/

/-- **Organization with several named relations at a stated grain.** For each account `s`: the
members of the one whole (`mem s`) and, for each relation name `n`, a binary relation between
bearers (`rel n s`). Names are uninterpreted here. -/
structure RelFrame (σ : Type u) (B : Type v) (ι : Type w) where
  mem : σ → B → Prop
  rel : ι → σ → B → B → Prop

section General

variable {σ : Type u} {B : Type v} {ι : Type w} (R : RelFrame σ B ι)

/-- The 2March01 frame of one named relation: every 2March01 result applies to it. -/
def RelFrame.frame (n : ι) : OrgFrame σ B := ⟨R.mem, R.rel n⟩

/-- **Relation query.** In account `s`, the relation named `n` holds from `a` to `b`. -/
def RelFrame.Rel (n : ι) (a b : B) : σ → Prop := fun s => R.rel n s a b

theorem RelFrame.rel_frame (n : ι) (a b : B) : R.Rel n a b = (R.frame n).Rel a b := rfl

/-- **Composition pattern (named premise).** In an account, `n₁` from `x` to `y` and `n₂` from `y` to
`z` give `n₃` from `x` to `z`. With `n₁ = n₂ = n₃` it is transitivity. -/
def RelFrame.Composes (n₁ n₂ n₃ : ι) : σ → Prop :=
  fun s => ∀ x y z, R.rel n₁ s x y → R.rel n₂ s y z → R.rel n₃ s x z

/-- **Exclusivity pattern.** In an account, `n₁` from `x` to `y` excludes `n₂` from `x` to `y`. -/
def RelFrame.Excludes (n₁ n₂ : ι) : σ → Prop :=
  fun s => ∀ x y, R.rel n₁ s x y → ¬ R.rel n₂ s x y

/-- **Functionality pattern.** In an account, `n` relates each bearer to at most one bearer. Bearer
identity is relative to the stated grain: the same pattern can hold at one grain and fail at a coarser
one, or under a merged vocabulary (§5). -/
def RelFrame.Functional (n : ι) : σ → Prop :=
  fun s => ∀ x y y', R.rel n s x y → R.rel n s x y' → y = y'

/-- **Converse pattern.** In an account, `n₁` from `x` to `y` gives `n₂` from `y` to `x`. With
`n₁ = n₂` it is symmetry. -/
def RelFrame.Converse (n₁ n₂ : ι) : σ → Prop :=
  fun s => ∀ x y, R.rel n₁ s x y → R.rel n₂ s y x

/-! ## §2 Pattern-mediated inference (each step calls the Book I source) -/

/- Source and dependency record (routine v0.1.2, step 3). Forward use of a per-account pattern:
missing from Book I r6 and pinned Cascade as a general theorem (specialized forms: Book I
`Grain.across_forward` for a property carried along one step, `Attribution.transfer_of_attributedOn`
for attribution); Book I-statable; placed in the proposed Book I module as `Patterns.entailed_of_pattern`.
Contrapositive use: existing `Records.law_excludes_antecedent`, called. Book II content: the
antecedent is a conjunction of two relation facts of one account and the consequent a separate
relation query. Populated use: the D1 case module of this commission. -/

/-- **Composition.** With the composition pattern throughout `F`, if every account contains *its own*
intermediate bearer `m` with `n₁` from `a` to `m` and `n₂` from `m` to `c`, then `n₃` from `a` to `c`
is entailed. The witness may differ from account to account. -/
theorem RelFrame.composes_entailed {F : σ → Prop} {n₁ n₂ n₃ : ι}
    (hpat : Patterns.MatchesOn F (R.Composes n₁ n₂ n₃)) {a c : B}
    (h : Entailed F (fun s => ∃ m, R.rel n₁ s a m ∧ R.rel n₂ s m c)) :
    Entailed F (R.Rel n₃ a c) :=
  Patterns.entailed_of_pattern (fun s hs ⟨m, h₁, h₂⟩ => hpat s hs a m c h₁ h₂) h

/-- **Composition, possibility form.** An account of `F` containing both antecedent facts contains
the consequent. -/
theorem RelFrame.composes_possible {F : σ → Prop} {n₁ n₂ n₃ : ι}
    (hpat : Patterns.MatchesOn F (R.Composes n₁ n₂ n₃)) {a m c : B}
    (h : Grain.Possible F (fun s => R.rel n₁ s a m ∧ R.rel n₂ s m c)) :
    Grain.Possible F (R.Rel n₃ a c) :=
  Patterns.possible_of_pattern (fun s hs h' => hpat s hs a m c h'.1 h'.2) h

/-- **Exclusivity.** With the exclusivity pattern throughout `F`, an entailed `n₁` from `a` to `b`
excludes `n₂` from `a` to `b`. -/
theorem RelFrame.excludes_excluded {F : σ → Prop} {n₁ n₂ : ι} (hpat : Patterns.MatchesOn F (R.Excludes n₁ n₂))
    {a b : B} (h : Entailed F (R.Rel n₁ a b)) : Excluded F (R.Rel n₂ a b) :=
  Records.law_excludes_antecedent (P := R.Rel n₂ a b) (Q := fun s => ¬ R.rel n₁ s a b)
    (fun s hs h₂ h₁ => hpat s hs a b h₁ h₂) (Records.negate_excluded.mpr h)

/-- **Functionality.** With the functionality pattern throughout `F`, an entailed `n` from `a` to `b`
excludes `n` from `a` to any other bearer. -/
theorem RelFrame.functional_excluded {F : σ → Prop} {n : ι} (hpat : Patterns.MatchesOn F (R.Functional n))
    {a b c : B} (hbc : b ≠ c) (h : Entailed F (R.Rel n a b)) : Excluded F (R.Rel n a c) :=
  Records.law_excludes_antecedent (P := R.Rel n a c) (Q := fun s => ¬ R.rel n s a b)
    (fun s hs hc hb => hbc (hpat s hs a b c hb hc)) (Records.negate_excluded.mpr h)

/-- **Converse.** With the converse pattern throughout `F`, an entailed `n₁` from `a` to `b` entails
`n₂` from `b` to `a`. -/
theorem RelFrame.converse_entailed {F : σ → Prop} {n₁ n₂ : ι} (hpat : Patterns.MatchesOn F (R.Converse n₁ n₂))
    {a b : B} (h : Entailed F (R.Rel n₁ a b)) : Entailed F (R.Rel n₂ b a) :=
  Patterns.entailed_of_pattern (fun s hs h₁ => hpat s hs a b h₁) h

/-- **A scoped pattern gives only the conditional.** If the composition pattern holds where `K` holds (the
scoped pattern holding throughout), the antecedent pair entails `K → n₃ a c`. -/
theorem RelFrame.composes_conditional {F K : σ → Prop} {n₁ n₂ n₃ : ι}
    (hpat : Patterns.MatchesOn F (fun s => K s → R.Composes n₁ n₂ n₃ s)) {a m c : B}
    (h : Entailed F (fun s => R.rel n₁ s a m ∧ R.rel n₂ s m c)) :
    Entailed F (fun s => K s → R.Rel n₃ a c s) :=
  Patterns.conditional_entailed (fun s hs hk h' => hpat s hs hk a m c h'.1 h'.2) h

/-! ## §3 Joint-account discipline: preservation conditions and separating counterexamples -/

/-- The **joint profile** of an account: its membership together with all of its named relations. -/
def RelFrame.profile (s : σ) : (B → Prop) × (ι → B → B → Prop) := (R.mem s, fun n => R.rel n s)

/-- The **joint summary** of a family: the image of the family under the joint profile. -/
def RelFrame.JointSummary (F : σ → Prop) : Set ((B → Prop) × (ι → B → B → Prop)) :=
  R.profile '' {s | F s}

/-- The **pooled summary**: for each name, the union of the accounts' relations (Book I
`Summaries.Pooled`). -/
def RelFrame.PooledSummary (F : σ → Prop) : ι → B → B → Prop :=
  fun n => Summaries.Pooled F (R.rel n)

/-- A **profile query**: a per-account query that depends on the account only through its joint
profile. Every relation query and every Boolean combination of relation and membership facts of one
account is one. -/
def RelFrame.ProfileQuery (Φ : (B → Prop) × (ι → B → B → Prop) → Prop) : σ → Prop :=
  fun s => Φ (R.profile s)

/- Source and dependency record. The four verdict transfers are the pinned
`Cascade.Grain.hide_entailed_iff`, `hide_excluded_iff`, `hide_mixedAnswers_iff`,
`hide_inconsistent_iff` applied to the profile map; certification is Book I
`Summaries.adequate_of_factors`. Both called. Book II content: the profile keeps membership and *all*
named relations of an account together, which is what a pattern-mediated query consumes. -/

theorem RelFrame.jointSummary_adequate_entailed (𝒜 : Set (σ → Prop))
    (Φ : (B → Prop) × (ι → B → B → Prop) → Prop) :
    Summaries.Adequate 𝒜 R.JointSummary (fun F => Entailed F (R.ProfileQuery Φ)) :=
  Summaries.adequate_of_factors 𝒜 R.JointSummary _ (fun S => Entailed S Φ) fun F =>
    (Cascade.Grain.hide_entailed_iff R.profile {s | F s} Φ).symm

theorem RelFrame.jointSummary_adequate_excluded (𝒜 : Set (σ → Prop))
    (Φ : (B → Prop) × (ι → B → B → Prop) → Prop) :
    Summaries.Adequate 𝒜 R.JointSummary (fun F => Excluded F (R.ProfileQuery Φ)) :=
  Summaries.adequate_of_factors 𝒜 R.JointSummary _ (fun S => Excluded S Φ) fun F =>
    (Cascade.Grain.hide_excluded_iff R.profile {s | F s} Φ).symm

theorem RelFrame.jointSummary_adequate_mixed (𝒜 : Set (σ → Prop))
    (Φ : (B → Prop) × (ι → B → B → Prop) → Prop) :
    Summaries.Adequate 𝒜 R.JointSummary (fun F => MixedAnswers F (R.ProfileQuery Φ)) :=
  Summaries.adequate_of_factors 𝒜 R.JointSummary _ (fun S => MixedAnswers S Φ) fun F =>
    (Cascade.Grain.hide_mixedAnswers_iff R.profile {s | F s} Φ).symm

theorem RelFrame.jointSummary_adequate_inconsistent (𝒜 : Set (σ → Prop)) :
    Summaries.Adequate 𝒜 R.JointSummary (fun F => Inconsistent F) :=
  Summaries.adequate_of_factors 𝒜 R.JointSummary _ (fun S => Inconsistent S) fun F =>
    (Cascade.Grain.hide_inconsistent_iff R.profile {s | F s}).symm

/-- **Settled edges are sound for the pattern's entailment.** On an inhabited family with the
composition pattern throughout, if `n₁` from `a` to `m` and `n₂` from `m` to `c` are each common to every
account (Book I `Summaries.Common`), then `n₃` from `a` to `c` is entailed. -/
theorem RelFrame.composes_entailed_of_common {F : σ → Prop} {n₁ n₂ n₃ : ι}
    (hpat : Patterns.MatchesOn F (R.Composes n₁ n₂ n₃)) (hne : ∃ s, F s) {a m c : B}
    (h₁ : Summaries.Common F (R.rel n₁) a m) (h₂ : Summaries.Common F (R.rel n₂) m c) :
    Entailed F (R.Rel n₃ a c) :=
  R.composes_entailed hpat ⟨hne, fun s hs => ⟨m, h₁ s hs, h₂ s hs⟩⟩

end General

/-! ## §4 Separating controls at one stated grain

**Grain.** Four bearers `a b c d` registered at one abstract grain; `a b c` are members of the one
whole in every account, `d` only in accounts `one` and `two` (the whole's identity is a premise).
Three relation names `n₁ n₂ n₃`, uninterpreted. Five complete accounts; the facts are exactly:

| account | `n₁ a b` | `n₂ b c` | `n₃ a c` | `n₁ c d` | `n₁ b c` | `n₂ c a` | `d` member |
|---|---|---|---|---|---|---|---|
| `one`   | ✓ | ✓ | ✓ | ✓ | · | · | ✓ |
| `two`   | ✓ | ✓ | ✓ | · | · | · | ✓ |
| `three` | ✓ | ✓ | · | · | · | · | · |
| `four`  | ✓ | ✓ | ✓ | · | ✓ | ✓ | · |
| `five`  | ✓ | ✓ | ✓ | · | · | · | · |

The pattern under test is `Composes n₁ n₂ n₃`. It holds in `one`, `two`, `five`; it fails in `three` at
the queried instance and in `four` at another instance (`n₁ b c`, `n₂ c a`, no `n₃ b a`). The scope
`K` of the scoped pattern is "`d` is a member" (a represented membership fact), true in `one`, `two`.
Hence the matching accounts, the accounts with `n₃ a c`, and `K` are three different sets
(`pattern_not_query`). Tables are Boolean so that every finite check is by `decide`. -/

namespace Examples

/-- Four bearers at one abstract grain. -/
inductive Bx | a | b | c | d
  deriving DecidableEq

/-- Finite quantification over the four bearers (for `decide`). -/
instance Bx.decForall {p : Bx → Prop} [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .a ∧ p .b ∧ p .c ∧ p .d)
    ⟨fun ⟨ha, hb, hc, hd⟩ x => by cases x <;> assumption, fun h => ⟨h _, h _, h _, h _⟩⟩

/-- Three relation names. -/
inductive Nm | n₁ | n₂ | n₃
  deriving DecidableEq

/-- Five complete accounts. -/
inductive Ax | one | two | three | four | five
  deriving DecidableEq

/-- Membership table. -/
def memB : Ax → Bx → Bool
  | .one, _ => true
  | .two, _ => true
  | _, .d => false
  | _, _ => true

/-- Relation table. -/
def relB : Nm → Ax → Bx → Bx → Bool
  | .n₁, .one, .a, .b => true
  | .n₁, .one, .c, .d => true
  | .n₁, .four, .a, .b => true
  | .n₁, .four, .b, .c => true
  | .n₁, .one, _, _ => false
  | .n₁, .four, _, _ => false
  | .n₁, _, .a, .b => true
  | .n₂, .four, .c, .a => true
  | .n₂, _, .b, .c => true
  | .n₃, .three, _, _ => false
  | .n₃, _, .a, .c => true
  | _, _, _, _ => false

/-- The frame. -/
abbrev T : RelFrame Ax Bx Nm := ⟨fun s x => memB s x = true, fun n s x y => relB n s x y = true⟩

instance (s : Ax) : Decidable (T.Composes .n₁ .n₂ .n₃ s) := by
  unfold RelFrame.Composes; infer_instance

instance (n : Nm) (x y : Bx) (s : Ax) : Decidable (T.Rel n x y s) := by
  unfold RelFrame.Rel; infer_instance

/-- The scope of the scoped pattern: `d` is a member. -/
abbrev K : Ax → Prop := fun s => T.mem s .d

/-- The compatible family before any pattern: all five accounts. -/
def F₀ : Ax → Prop := fun _ => True

/-- The matching family: the accounts satisfying the composition pattern. -/
def FL : Ax → Prop := Records.qualify F₀ (T.Composes .n₁ .n₂ .n₃)

theorem composes_iff (s : Ax) : T.Composes .n₁ .n₂ .n₃ s ↔ (s = .one ∨ s = .two ∨ s = .five) := by
  cases s <;> decide

theorem FL_iff (s : Ax) : FL s ↔ (s = .one ∨ s = .two ∨ s = .five) :=
  ⟨fun h => (composes_iff s).mp h.2, fun h => ⟨trivial, (composes_iff s).mpr h⟩⟩

/-- **The pattern is not its conclusion, and the scope is neither.** Account `four` has `n₃ a c` and
violates the pattern; account `five` satisfies the pattern and lies outside the scope `K`. -/
theorem pattern_not_query :
    T.Rel .n₃ .a .c .four ∧ ¬ T.Composes .n₁ .n₂ .n₃ .four ∧
      T.Composes .n₁ .n₂ .n₃ .five ∧ ¬ K .five ∧ T.Rel .n₃ .a .c .five ∧
      FL ≠ Records.qualify F₀ (T.Rel .n₃ .a .c) ∧ K ≠ T.Rel .n₃ .a .c := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun h => ?_, fun h => ?_⟩
  · have : FL .four := by rw [h]; exact ⟨trivial, by decide⟩
    exact absurd ((FL_iff _).mp this) (by decide)
  · have : K .five := by rw [h]; decide
    exact absurd this (by decide)

/-- The antecedent pair holds jointly in every compatible account. -/
theorem antecedent_entailed : Entailed F₀ (fun s => T.rel .n₁ s .a .b ∧ T.rel .n₂ s .b .c) :=
  ⟨⟨.one, trivial⟩, fun s _ => by cases s <;> decide⟩

/-- **No-pattern control.** The two relations `n₁ a b` and `n₂ b c` hold together in every compatible
account, and `n₃ a c` is mixed: jointly present relations do not by themselves settle a third. The
composition pattern is not a consequence of the represented relations: it fails in `three` and `four`. -/
theorem no_pattern_control :
    Entailed F₀ (fun s => T.rel .n₁ s .a .b ∧ T.rel .n₂ s .b .c) ∧
      MixedAnswers F₀ (T.Rel .n₃ .a .c) ∧ ¬ Patterns.MatchesOn F₀ (T.Composes .n₁ .n₂ .n₃) :=
  ⟨antecedent_entailed, ⟨⟨.one, trivial, by decide⟩, ⟨.three, trivial, by decide⟩⟩,
    fun h => absurd (h .three trivial) (by decide)⟩

/-- **Pattern-bearing control.** On the accounts satisfying the separately stated composition pattern, the
same represented relations entail `n₃ a c` (through `composes_entailed`). The pattern is a premise on
which accounts are admissible, warranted outside the mathematics; it is not derived from the
relations, and the matching family is not the family qualified by the query (`pattern_not_query`). -/
theorem pattern_bearing_control :
    Patterns.MatchesOn FL (T.Composes .n₁ .n₂ .n₃) ∧ Entailed FL (T.Rel .n₃ .a .c) ∧
      FL ≠ Records.qualify F₀ (T.Rel .n₃ .a .c) := by
  have hpat : Patterns.MatchesOn FL (T.Composes .n₁ .n₂ .n₃) := fun s hs => hs.2
  exact ⟨hpat, T.composes_entailed hpat ⟨⟨.one, (FL_iff _).mpr (Or.inl rfl)⟩,
    fun s hs => ⟨.b, antecedent_entailed.2 s hs.1⟩⟩, pattern_not_query.2.2.2.2.2.1⟩

/-- **Open-organization control.** After the pattern settles `n₃ a c`, two complete accounts survive
(`one`, `two`) and disagree on another relation, `n₁ c d`, which is mixed; membership of `d` is also
mixed (`five`). -/
theorem open_organization_control :
    Entailed FL (T.Rel .n₃ .a .c) ∧ FL .one ∧ FL .two ∧ T.rel .n₁ .one .c .d ∧
      ¬ T.rel .n₁ .two .c .d ∧ MixedAnswers FL (T.Rel .n₁ .c .d) ∧
      MixedAnswers FL (fun s => T.mem s .d) := by
  have h1 : FL .one := (FL_iff _).mpr (Or.inl rfl)
  have h2 : FL .two := (FL_iff _).mpr (Or.inr (Or.inl rfl))
  have h5 : FL .five := (FL_iff _).mpr (Or.inr (Or.inr rfl))
  exact ⟨pattern_bearing_control.2.1, h1, h2, by decide, by decide,
    ⟨⟨.one, h1, by decide⟩, ⟨.two, h2, by decide⟩⟩, ⟨⟨.one, h1, by decide⟩, ⟨.five, h5, by decide⟩⟩⟩

/-- **Mixed-pattern control.** The unscoped pattern holds in some compatible accounts and not in others
(mixed), so it is not `MatchesOn F₀`. Its scoped form `K → Composes` holds throughout. The honest verdict
is the conditional `K → n₃ a c` (entailed) with `n₃ a c` itself mixed. Applying the unscoped pattern
globally, i.e. restricting to its matching accounts, would report `n₃ a c` entailed; that restriction is
not supplied by a pattern that varies. -/
theorem mixed_pattern_control :
    MixedAnswers F₀ (T.Composes .n₁ .n₂ .n₃) ∧ ¬ Patterns.MatchesOn F₀ (T.Composes .n₁ .n₂ .n₃) ∧
      Patterns.MatchesOn F₀ (fun s => K s → T.Composes .n₁ .n₂ .n₃ s) ∧ MixedAnswers F₀ K ∧
      Entailed F₀ (fun s => K s → T.Rel .n₃ .a .c s) ∧ MixedAnswers F₀ (T.Rel .n₃ .a .c) ∧
      Entailed (Records.qualify F₀ (T.Composes .n₁ .n₂ .n₃)) (T.Rel .n₃ .a .c) := by
  have hscoped : Patterns.MatchesOn F₀ (fun s => K s → T.Composes .n₁ .n₂ .n₃ s) := by
    intro s _; cases s <;> decide
  exact ⟨⟨⟨.one, trivial, by decide⟩, ⟨.three, trivial, by decide⟩⟩, no_pattern_control.2.2, hscoped,
    ⟨⟨.one, trivial, by decide⟩, ⟨.five, trivial, by decide⟩⟩,
    T.composes_conditional hscoped antecedent_entailed, no_pattern_control.2.1, pattern_bearing_control.2.1⟩

/-- Record "no `n₃` from `a` to `c`" (abstract qualification). -/
abbrev qNo₃ : Records.Qualification Ax := fun s => ¬ T.rel .n₃ s .a .c

/-- Record "`d` is not a member" (abstract membership qualification). -/
abbrev qNoD : Records.Qualification Ax := fun s => ¬ T.mem s .d

/-- **Inconsistency control.** (i) On the matching family the record "no `n₃ a c`" leaves no
compatible account: the pattern forces `n₃ a c` from the entailed pair. (ii) The same record without the
pattern leaves account `three`: inhabited, `n₃ a c` excluded. (iii) On the matching family the membership
record "`d` is not a member" leaves account `five`, and `n₁ c d` is excluded *through* the named
well-formedness pattern `EndsAreMembers` of 2March01 (endpoints of `n₁` are members) — an exclusion in
an inhabited family, not an inconsistency. -/
theorem inconsistency_control :
    Inconsistent (Records.qualify FL qNo₃) ∧
      (Excluded (Records.qualify F₀ qNo₃) (T.Rel .n₃ .a .c) ∧
        ¬ Inconsistent (Records.qualify F₀ qNo₃)) ∧
      (Patterns.MatchesOn FL (fun s => ∀ x y, T.rel .n₁ s x y → T.mem s x ∧ T.mem s y) ∧
        Excluded (Records.qualify FL qNoD) (T.Rel .n₁ .c .d) ∧
        ¬ Inconsistent (Records.qualify FL qNoD)) := by
  have hends : Patterns.MatchesOn FL (fun s => ∀ x y, T.rel .n₁ s x y → T.mem s x ∧ T.mem s y) := by
    intro s _; cases s <;> decide
  have h5 : Records.qualify FL qNoD .five := ⟨(FL_iff _).mpr (Or.inr (Or.inr rfl)), by decide⟩
  refine ⟨Patterns.pattern_record_inconsistent (P := fun s => T.rel .n₁ s .a .b ∧ T.rel .n₂ s .b .c)
      (fun s hs h => hs.2 .a .b .c h.1 h.2) ⟨⟨.one, (FL_iff _).mpr (Or.inl rfl)⟩,
        fun s hs => antecedent_entailed.2 s hs.1⟩ (fun _ h => h),
    Patterns.record_excluded_inhabited (fun _ h => h) ⟨.three, trivial, by decide⟩, hends,
    Records.law_excludes_antecedent (P := T.Rel .n₁ .c .d) (Q := fun s => T.mem s .d)
      (fun s hs h => (hends s hs.1 .c .d h).2) ⟨⟨_, h5⟩, fun s hs => hs.2⟩,
    fun h => h ⟨_, h5⟩⟩

/-! ### Joint-account controls -/

/-- Two accounts, each with one of the two antecedent facts. -/
def relSplit : Nm → Bool → Bx → Bx → Prop
  | .n₁, true, x, y => x = .a ∧ y = .b
  | .n₂, false, x, y => x = .b ∧ y = .c
  | _, _, _, _ => False

def S : RelFrame Bool Bx Nm := ⟨fun _ _ => True, relSplit⟩

/-- **Pooled premises, false conclusion.** The composition pattern holds in both accounts; the pooled
summary contains `n₁ a b` and `n₂ b c`; yet `n₃ a c` is excluded, because no account contains both
premises. (Book I precedent for a single step: `Grain.Examples.across_separate_not_joint`.) -/
theorem pooled_premises_false_conclusion :
    Patterns.MatchesOn (fun _ => True) (S.Composes .n₁ .n₂ .n₃) ∧
      S.PooledSummary (fun _ => True) .n₁ .a .b ∧ S.PooledSummary (fun _ => True) .n₂ .b .c ∧
      Excluded (fun _ : Bool => True) (S.Rel .n₃ .a .c) := by
  refine ⟨?_, ⟨true, trivial, rfl, rfl⟩, ⟨false, trivial, rfl, rfl⟩,
    ⟨⟨true, trivial⟩, fun s _ h => by cases s <;> exact h⟩⟩
  intro s _ x y z h₁ h₂
  cases s
  · exact h₁.elim
  · exact h₂.elim

/-- Accounts for the pooled-summary counterexample: `none` holds `n₁ a b`, `n₂ b c`, `n₃ a c`;
`some true` holds `n₁ a b`, `n₃ a c`; `some false` holds `n₂ b c`. -/
def relP : Nm → Option Bool → Bx → Bx → Bool
  | .n₁, none, .a, .b => true
  | .n₂, none, .b, .c => true
  | .n₃, none, .a, .c => true
  | .n₁, some true, .a, .b => true
  | .n₃, some true, .a, .c => true
  | .n₂, some false, .b, .c => true
  | _, _, _, _ => false

abbrev P : RelFrame (Option Bool) Bx Nm := ⟨fun _ _ => True, fun n s x y => relP n s x y = true⟩

end Examples

/-- **The pooled summary is not certified for the pattern's consequent.** The split family
`{some true, some false}` and the joint family `{none}` have the same pooled relation for every name;
the composition pattern holds throughout both; `n₃ a c` is entailed on the joint family (through the
pattern, from its joint antecedent pair) and not on the split family. So no decision on the pooled
summary can give the verdict. -/
theorem pooled_not_adequate :
    let Fsplit : Option Bool → Prop := fun s => s ≠ none
    let Fjoint : Option Bool → Prop := fun s => s = none
    Examples.P.PooledSummary Fsplit = Examples.P.PooledSummary Fjoint ∧
      Patterns.MatchesOn Fsplit (Examples.P.Composes .n₁ .n₂ .n₃) ∧
      Patterns.MatchesOn Fjoint (Examples.P.Composes .n₁ .n₂ .n₃) ∧
      Entailed Fjoint (Examples.P.Rel .n₃ .a .c) ∧ ¬ Entailed Fsplit (Examples.P.Rel .n₃ .a .c) ∧
      ¬ Summaries.Adequate Set.univ Examples.P.PooledSummary
        (fun F => Entailed F (Examples.P.Rel .n₃ .a .c)) := by
  intro Fsplit Fjoint
  have hpool : Examples.P.PooledSummary Fsplit = Examples.P.PooledSummary Fjoint := by
    funext n x y
    apply propext
    simp only [RelFrame.PooledSummary, Summaries.Pooled, Fsplit, Fjoint]
    cases n <;> cases x <;> cases y <;> decide
  have hpat : ∀ s, Examples.P.Composes .n₁ .n₂ .n₃ s := by
    intro s; simp only [RelFrame.Composes]; cases s with
    | none => decide
    | some b => cases b <;> decide
  have hj : Entailed Fjoint (Examples.P.Rel .n₃ .a .c) :=
    Examples.P.composes_entailed (fun s _ => hpat s)
      ⟨⟨none, rfl⟩, fun s hs => ⟨.b, by subst hs; exact ⟨rfl, rfl⟩⟩⟩
  have hs : ¬ Entailed Fsplit (Examples.P.Rel .n₃ .a .c) := fun h =>
    absurd (h.2 (some false) (by simp [Fsplit])) (by unfold RelFrame.Rel; decide)
  exact ⟨hpool, fun s _ => hpat s, fun s _ => hpat s, hj, hs,
    fun had => hs ((had Fsplit trivial Fjoint trivial hpool).mpr hj)⟩

namespace Examples

/-- Accounts with varying intermediate: in `true` the route is `a →n₁ b →n₂ c`; in `false` it is
`a →n₁ d →n₂ c`; `n₃ a c` holds in both. -/
def relVary : Nm → Bool → Bx → Bx → Prop
  | .n₁, true, x, y => x = .a ∧ y = .b
  | .n₂, true, x, y => x = .b ∧ y = .c
  | .n₁, false, x, y => x = .a ∧ y = .d
  | .n₂, false, x, y => x = .d ∧ y = .c
  | .n₃, _, x, y => x = .a ∧ y = .c

def V : RelFrame Bool Bx Nm := ⟨fun _ _ => True, relVary⟩

/-- **Settled edges cannot carry a conclusion whose witnesses vary.** With the composition pattern
throughout, `n₃ a c` is entailed through a per-account intermediate, but no intermediate `m` has both
`n₁ a m` and `n₂ m c` common to the family. -/
theorem common_hides_varying_witness :
    Patterns.MatchesOn (fun _ => True) (V.Composes .n₁ .n₂ .n₃) ∧
      Entailed (fun _ : Bool => True) (V.Rel .n₃ .a .c) ∧
      ¬ ∃ m, Summaries.Common (fun _ : Bool => True) (V.rel .n₁) .a m ∧
        Summaries.Common (fun _ : Bool => True) (V.rel .n₂) m .c := by
  have hpat : Patterns.MatchesOn (fun _ => True) (V.Composes .n₁ .n₂ .n₃) := by
    intro s _ x y z h₁ h₂
    cases s
    · obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨-, rfl⟩ := h₂; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨-, rfl⟩ := h₂; exact ⟨rfl, rfl⟩
  refine ⟨hpat, V.composes_entailed hpat ⟨⟨true, trivial⟩, fun s _ => ?_⟩, ?_⟩
  · cases s with
    | false => exact ⟨.d, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    | true => exact ⟨.b, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · rintro ⟨m, h₁, -⟩
    have ht := (h₁ true trivial).2
    have hf := (h₁ false trivial).2
    rw [ht] at hf
    cases hf

/-! ## §5 Information change: five operations kept apart

Source record. Adding a record: Book I `Records.qualify_le` (restriction). Withdrawing: Book I
`Records.reopen_not_restriction`. Reinterpreting: Book I-statable `Patterns.Reading`/`Patterns.reinterpret`
(proposed placement). These are called directly. Register expansion and vocabulary/grain change are
Book II operations on frames. An adopted pattern is unaffected by withdrawing or reinterpreting a record:
in `withdrawal_control` the record is withdrawn from the matching family `FL` and the pattern stays. -/

/-- **Reinterpretation is neither restriction nor withdrawal.** One observed value `()`; two reading
patterns over the accounts of §4. Under the first the value means "`d` is a member"; under the second,
"`n₁ b c` holds". The query `n₁ c d` goes from mixed to excluded, the query `d` member from entailed
to excluded, and neither resulting family is a restriction of the other. -/
theorem reinterpretation_control :
    let read : Patterns.Reading Unit Ax := fun _ s => T.mem s .d
    let read' : Patterns.Reading Unit Ax := fun _ s => T.rel .n₁ s .b .c
    let p := Patterns.reinterpret F₀ read read' ()
    MixedAnswers p.1 (T.Rel .n₁ .c .d) ∧ Excluded p.2 (T.Rel .n₁ .c .d) ∧
      Entailed p.1 (fun s => T.mem s .d) ∧ Excluded p.2 (fun s => T.mem s .d) ∧
      ¬ Records.IsRestriction p.1 p.2 ∧ ¬ Records.IsRestriction p.2 p.1 := by
  intro read read' p
  refine ⟨⟨⟨.one, ⟨trivial, by decide⟩, by decide⟩, ⟨.two, ⟨trivial, by decide⟩, by decide⟩⟩,
    ⟨⟨.four, trivial, by decide⟩, fun s hs => ?_⟩, ⟨⟨.one, trivial, by decide⟩, fun s hs => hs.2⟩,
    ⟨⟨.four, trivial, by decide⟩, fun s hs => ?_⟩, fun h => ?_, fun h => ?_⟩
  · have h2 := hs.2; revert h2; cases s <;> decide
  · have h2 := hs.2; revert h2; cases s <;> decide
  · exact absurd (h .four ⟨trivial, by decide⟩).2 (by decide)
  · exact absurd (h .one ⟨trivial, by decide⟩).2 (by decide)

/-- **Withdrawal control.** On the matching family, the membership record "`d` is not a member"
excludes `n₁ c d` (through `EndsAreMembers`); withdrawing it reopens `n₁ c d` (mixed again) while the
pattern stays in place, and the change is not a restriction. -/
theorem withdrawal_control :
    Excluded (Records.qualify FL qNoD) (T.Rel .n₁ .c .d) ∧ MixedAnswers FL (T.Rel .n₁ .c .d) ∧
      Patterns.MatchesOn FL (T.Composes .n₁ .n₂ .n₃) ∧
      ¬ Records.IsRestriction (Records.qualify FL qNoD) FL :=
  ⟨inconsistency_control.2.2.2.1, open_organization_control.2.2.2.2.2.1, pattern_bearing_control.1,
    Records.reopen_not_restriction inconsistency_control.2.2.2.1
      ⟨.one, (FL_iff _).mpr (Or.inl rfl), by decide⟩⟩

end Examples

section Register

variable {σ : Type u} {B : Type v} {B' : Type x} {ι : Type w}

/-- **Bearer-register expansion.** `R'` extends `R` along the embedding `e` of the listed bearers when,
in every account, membership and every named relation among listed bearers agree. (Relational analog
of Book I `Reference.Transports` along a correspondence, Reference §5.) The family of accounts is
unchanged; only the bearers a query can range over grow. -/
def Extends (R : RelFrame σ B ι) (R' : RelFrame σ B' ι) (e : B → B') : Prop :=
  ∀ s, (∀ x, R'.mem s (e x) ↔ R.mem s x) ∧ ∀ n x y, R'.rel n s (e x) (e y) ↔ R.rel n s x y

/-- **Queries about listed bearers transport exactly.** -/
theorem extends_rel {R : RelFrame σ B ι} {R' : RelFrame σ B' ι} {e : B → B'} (h : Extends R R' e)
    (n : ι) (a b : B) : R'.Rel n (e a) (e b) = R.Rel n a b :=
  funext fun s => propext ((h s).2 n a b)

end Register

namespace Examples

/-- The §4 frame on an expanded register: one additional bearer (`none`), related by `n₁` from `d`
in account `two` only. -/
abbrev T' : RelFrame Ax (Option Bx) Nm :=
  ⟨fun s x => match x with
    | some x => memB s x = true
    | none => True,
   fun n s x y => match x, y with
    | some x, some y => relB n s x y = true
    | some .d, none => n = .n₁ ∧ s = .two
    | _, _ => False⟩

/-- **Register expansion is neither restriction nor withdrawal.** Every query about listed bearers
keeps its verdict, but the quantified query "`d` has no `n₁`-successor" changes from entailed (listed
register) to mixed (expanded register) over the same family of accounts. -/
theorem register_expansion_control :
    Extends T T' some ∧ Entailed F₀ (fun s => ∀ y, ¬ T.rel .n₁ s .d y) ∧
      MixedAnswers F₀ (fun s => ∀ y, ¬ T'.rel .n₁ s (some .d) y) := by
  refine ⟨fun s => ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩,
    ⟨⟨.one, trivial⟩, fun s _ y => ?_⟩, ⟨⟨.one, trivial, fun y h => ?_⟩,
      ⟨.two, trivial, fun h => h none ⟨rfl, rfl⟩⟩⟩⟩
  · revert y; cases s <;> decide
  · rcases y with _ | y
    · exact absurd h.2 (by decide)
    · revert h; revert y; decide

end Examples

section Vocabulary

variable {σ : Type u} {B : Type v} {ι : Type w} {κ : Type x}

/-- **Merging relation names** along `f : ι → κ`: the coarse relation named `k` holds when some fine
relation mapped to `k` holds. -/
def RelFrame.merge (R : RelFrame σ B ι) (f : ι → κ) : RelFrame σ B κ :=
  ⟨R.mem, fun k s x y => ∃ n, f n = k ∧ R.rel n s x y⟩

/-- **Coarsening the bearer grain** along `g : B → G`: membership is the image, and each relation is
Mathlib `Relation.Map` of the fine relation along `g` (the label lift). -/
def RelFrame.coarsen {G : Type x} (R : RelFrame σ B ι) (g : B → G) : RelFrame σ G ι :=
  ⟨fun s X => ∃ x, R.mem s x ∧ g x = X, fun n s => Relation.Map (R.rel n s) g g⟩

end Vocabulary

namespace Examples

/-- Two fine relation names merged into one: `n₁` from `a` to `b` and `n₂` from `a` to `c`. -/
def M : RelFrame Unit Bx Nm :=
  ⟨fun _ _ => True, fun n _ x y => match n with
    | .n₁ => x = .a ∧ y = .b
    | .n₂ => x = .a ∧ y = .c
    | .n₃ => False⟩

/-- **A pattern does not survive merging names.** Each fine name is functional; the merged name is not. -/
theorem merge_breaks_functional :
    M.Functional .n₁ () ∧ M.Functional .n₂ () ∧ ¬ (M.merge (fun _ => ())).Functional () () := by
  refine ⟨fun x y y' h h' => h.2.trans h'.2.symm, fun x y y' h h' => h.2.trans h'.2.symm, fun h => ?_⟩
  have := h .a .b .c ⟨.n₁, rfl, rfl, rfl⟩ ⟨.n₂, rfl, rfl, rfl⟩
  cases this

end Examples

/-! ## §6 Adequacy sentinel

A *richer organization* is an account of any type `ρ` together with its bearer-level description
`π : ρ → D` (membership and named relations, as represented). The richer type is abstract: no
incidence or other structure is installed.

**Scope.** `BearerAdequate` is the Book II reading of Book I `Determination.DeterminesOn`: the
bearer-level description determines the richer query on the richer family. The commission's clause
"differ on an admissible qualification's or operation's effect" is covered by choosing the query: a
qualification `q` on richer accounts is itself the query, and an operation `O` with query `χ` gives the
query `χ ∘ O` (cf. Book I `Determination.change_descends_of_commute`); no separate definition is
made. The clause "cannot be separated merely by correcting a missing warrant" is evidence-level and is
not formalized; it is applied in prose to each case. The clause "or by choosing a finer existing bearer
grain" is formalized relative to a *declared* finer description `π'` through which `π` factors
(`GenuineWitness`); that `π'` is the finest available is an evidence premise, not a theorem.

**Use discipline (review C, 2M02-D1).** Apply the sentinel on the *record-qualified* richer family:
a pair whose second member contradicts an observation is not admissible. A declared `π'` equal to
`π` makes the finer-grain clause vacuous (`genuineWitness_self`), so it must be argued, not assumed.
A richer account that differs from another only by a scalar the description omits (a length, a
height, a clearance) shows that the query is not stated in the bearer vocabulary; it is not by
itself a collapsed organizational distinction. -/

section Sentinel

variable {ρ : Type u} {D : Type v} {D' : Type w}

/-- **Bearer-level adequacy for a richer query** `ψ` on a richer family `G`: Book I
`Determination.DeterminesOn G π ψ`, read with `π` the bearer-level description. -/
def BearerAdequate (G : ρ → Prop) (π : ρ → D) (ψ : ρ → Prop) : Prop :=
  Determination.DeterminesOn G π ψ

/-- **Adequacy is a bearer-level answer key on the family.** The forward direction calls Book I
`Determination.hasAnswerKey_of_determinesOn` and restates its subtype key on the family
(2March03 integration; previously re-derived). -/
theorem bearerAdequate_iff_key {G : ρ → Prop} {π : ρ → D} {ψ : ρ → Prop} :
    BearerAdequate G π ψ ↔ ∃ φ : D → Prop, ∀ r, G r → (ψ r ↔ φ (π r)) := by
  constructor
  · intro h
    -- 2March03 integration: the forward direction calls Book I
    -- `Determination.hasAnswerKey_of_determinesOn` (review C (f)); only the subtype is unpacked.
    obtain ⟨φ, hφ⟩ := Determination.hasAnswerKey_of_determinesOn h
    exact ⟨φ, fun r hr => by rw [show ψ r = φ (π r) from hφ ⟨r, hr⟩]⟩
  · rintro ⟨φ, hφ⟩
    rw [BearerAdequate, Determination.determinesOn_iff]
    intro r t hr ht he
    rw [hφ r hr, hφ t ht, he]

/-- **A genuine witness pair** against the represented description `π`, relative to a declared finer
bearer-level description `π'` already available: `π` factors through `π'` on the family, the two
richer organizations agree at `π'` (hence at `π`), and they differ on the query. -/
def GenuineWitness (G : ρ → Prop) (π : ρ → D) (π' : ρ → D') (ψ : ρ → Prop) (r₁ r₂ : ρ) : Prop :=
  (∃ f : D' → D, ∀ r, G r → π r = f (π' r)) ∧
    G r₁ ∧ G r₂ ∧ π' r₁ = π' r₂ ∧ ψ r₁ ∧ ¬ ψ r₂

/-- A genuine witness agrees at the represented description. -/
theorem GenuineWitness.agree {G : ρ → Prop} {π : ρ → D} {π' : ρ → D'} {ψ : ρ → Prop} {r₁ r₂ : ρ}
    (h : GenuineWitness G π π' ψ r₁ r₂) : π r₁ = π r₂ := by
  obtain ⟨⟨f, hf⟩, h₁, h₂, he, -, -⟩ := h
  rw [hf r₁ h₁, hf r₂ h₂, he]

/-- **A genuine witness refutes adequacy at the represented and at the declared finer description**
(Book I `Determination.not_determinesOn_of_pair`, called). -/
theorem GenuineWitness.not_adequate {G : ρ → Prop} {π : ρ → D} {π' : ρ → D'} {ψ : ρ → Prop}
    {r₁ r₂ : ρ} (h : GenuineWitness G π π' ψ r₁ r₂) :
    ¬ BearerAdequate G π ψ ∧ ¬ BearerAdequate G π' ψ :=
  ⟨Determination.not_determinesOn_of_pair h.2.1 h.2.2.1 h.agree h.2.2.2.2.1 h.2.2.2.2.2,
   Determination.not_determinesOn_of_pair h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩

/-- **With `π' = π` the finer-grain clause is vacuous**: every pair agreeing at `π` that differs on
the query is a "genuine witness". -/
theorem genuineWitness_self {G : ρ → Prop} {π : ρ → D} {ψ : ρ → Prop} {r₁ r₂ : ρ}
    (h₁ : G r₁) (h₂ : G r₂) (he : π r₁ = π r₂) (hψ₁ : ψ r₁) (hψ₂ : ¬ ψ r₂) :
    GenuineWitness G π π ψ r₁ r₂ :=
  ⟨⟨id, fun _ _ => rfl⟩, h₁, h₂, he, hψ₁, hψ₂⟩

/-- **A pair separated by the declared finer bearer grain is not a genuine witness.** -/
theorem separated_by_finer_not_witness {G : ρ → Prop} {π : ρ → D} {π' : ρ → D'} {ψ : ρ → Prop}
    {r₁ r₂ : ρ} (hsep : π' r₁ ≠ π' r₂) : ¬ GenuineWitness G π π' ψ r₁ r₂ :=
  fun h => hsep h.2.2.2.1

end Sentinel

namespace Examples

/-- **Mixed is not inadequacy.** Richer accounts `Bool` whose bearer-level description is the
identity: the query "`true`" is determined by the description (adequate) and mixed on the family.
Missing evidence leaves a verdict open; it does not show that the representation collapsed a
distinction. -/
theorem mixed_but_adequate :
    BearerAdequate (fun _ : Bool => True) id (fun r => r = true) ∧
      MixedAnswers (fun _ : Bool => True) (fun r => r = true) :=
  ⟨(bearerAdequate_iff_key).mpr ⟨fun r => r = true, fun _ _ => Iff.rfl⟩,
    ⟨⟨true, trivial, rfl⟩, ⟨false, trivial, by decide⟩⟩⟩

/-- **Settled bearer-level verdicts do not certify adequacy.** Two richer organizations with one and
the same bearer-level description (constant `π`): every bearer-level query is entailed or excluded,
yet the richer query is mixed and not determined. -/
theorem settled_bearer_not_adequate :
    (∀ φ : Unit → Prop, Entailed (fun _ : Bool => True) (fun r => φ ((fun _ => ()) r)) ∨
        Excluded (fun _ : Bool => True) (fun r => φ ((fun _ => ()) r))) ∧
      MixedAnswers (fun _ : Bool => True) (fun r => r = true) ∧
      ¬ BearerAdequate (fun _ : Bool => True) (fun _ => ()) (fun r => r = true) := by
  refine ⟨fun φ => ?_, ⟨⟨true, trivial, rfl⟩, ⟨false, trivial, by decide⟩⟩,
    Determination.not_determinesOn_of_pair (s := true) (t := false) trivial trivial rfl rfl
      (by decide)⟩
  by_cases h : φ ()
  · exact Or.inl ⟨⟨true, trivial⟩, fun _ _ => h⟩
  · exact Or.inr ⟨⟨true, trivial⟩, fun _ _ => h⟩

/-- Fine bearers for the coarse-grain control: `a`, two distinct `b`-side bearers `b₁ b₂`, and `c`. -/
inductive Fb | a | b₁ | b₂ | c
  deriving DecidableEq

/-- The coarse label map: `b₁` and `b₂` both go to `b`. -/
def gF : Fb → Bx
  | .a => .a | .b₁ => .b | .b₂ => .b | .c => .c

/-- Two fine organizations: in `true`, `n₁ a b₁` and `n₂ b₁ c` (a joint at one bearer); in `false`,
`n₁ a b₁` and `n₂ b₂ c` (two different bearers). -/
def relFine : Nm → Bool → Fb → Fb → Prop
  | .n₁, _, x, y => x = .a ∧ y = .b₁
  | .n₂, true, x, y => x = .b₁ ∧ y = .c
  | .n₂, false, x, y => x = .b₂ ∧ y = .c
  | .n₃, _, _, _ => False

def Fine : RelFrame Bool Fb Nm := ⟨fun _ _ => True, relFine⟩

/-- **A pattern does not survive coarsening the bearer grain.** In account `false` the fine composition
pattern holds (no fine pair composes), but the coarse relations compose through the common label `b`
without the coarse consequent. -/
theorem coarsen_breaks_composes :
    Fine.Composes .n₁ .n₂ .n₃ false ∧ ¬ (Fine.coarsen gF).Composes .n₁ .n₂ .n₃ false := by
  refine ⟨?_, fun h => ?_⟩
  · intro x y z h₁ h₂
    obtain ⟨-, rfl⟩ := h₁; obtain ⟨h, -⟩ := h₂; cases h
  · obtain ⟨x, y, hr, -, -⟩ := h .a .b .c ⟨.a, .b₁, ⟨rfl, rfl⟩, rfl, rfl⟩ ⟨.b₂, .c, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact hr

/-- **Apparent join under a coarser grain.** At the coarse grain the two fine organizations have the
same description (both show `n₁ a b` and `n₂ b c`), but the fine query "some bearer joins `n₁` from
`a` to `n₂` to `c`" holds in one and not the other. The pair refutes adequacy of the *coarse*
description and is separated by the declared finer bearer grain already available (`Fine.profile`),
so it is not a genuine witness against bearer-level representation. -/
theorem coarse_apparent_join :
    let ψ : Bool → Prop := fun s => ∃ m, Fine.rel .n₁ s .a m ∧ Fine.rel .n₂ s m .c
    (Fine.coarsen gF).profile true = (Fine.coarsen gF).profile false ∧
      ψ true ∧ ¬ ψ false ∧
      ¬ BearerAdequate (fun _ => True) (Fine.coarsen gF).profile ψ ∧
      BearerAdequate (fun _ => True) Fine.profile ψ ∧
      ¬ GenuineWitness (fun _ => True) (Fine.coarsen gF).profile Fine.profile ψ true false := by
  intro ψ
  have hprof : (Fine.coarsen gF).profile true = (Fine.coarsen gF).profile false := by
    simp only [RelFrame.profile, RelFrame.coarsen, Fine]
    refine Prod.ext rfl ?_
    funext n X Y
    apply propext
    cases n with
    | n₁ => rfl
    | n₃ => rfl
    | n₂ =>
      constructor
      · rintro ⟨x, y, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨.b₂, .c, ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨.b₁, .c, ⟨rfl, rfl⟩, rfl, rfl⟩
  have h₁ : ψ true := ⟨.b₁, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have h₂ : ¬ ψ false := by
    rintro ⟨m, ⟨-, rfl⟩, h⟩
    cases h.1
  have hsep : Fine.profile true ≠ Fine.profile false := by
    intro he
    have := congrFun (congrFun (congrFun (congrArg Prod.snd he) .n₂) .b₁) .c
    have h' : relFine .n₂ false .b₁ .c := cast this ⟨rfl, rfl⟩
    cases h'.1
  refine ⟨hprof, h₁, h₂, Determination.not_determinesOn_of_pair trivial trivial hprof h₁ h₂, ?_,
    separated_by_finer_not_witness hsep⟩
  rw [bearerAdequate_iff_key]
  exact ⟨fun p => ∃ m, p.2 .n₁ .a m ∧ p.2 .n₂ m .c, fun _ _ => Iff.rfl⟩

end Examples

end CascadeGen9.BookII.Relations
