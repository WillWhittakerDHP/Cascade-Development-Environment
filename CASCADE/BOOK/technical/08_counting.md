# Reference 8 — Counting declared descriptions

How many declared descriptions satisfy a formula across the admissible family.  The counting mathematics
is complete for its class and backs two polar routes; the count itself is reserved, not a setting of
`Cascade.ask` (`GENERATED/reserved.md`).

<!-- BEGIN GENERATED: moduledoc Cascade.DescriptionCount -->
### Cascade.DescriptionCount — counting declared descriptions

**What is counted.**  `countOf I φ W` is the number of **declared descriptions** `x < I.nDesc`
such that the formula `φ`, with its bound description `v 0` read as `x`, holds in the
interpretation `W`.  It is a count of descriptions — of indices of the input's description table —
and nothing else:

* it is **not a number of bearers**: two descriptions that refer to the same furnace both count,
  so a description count of 2 is compatible with one furnace
  (`Cascade.DescriptionCount.Examples.two_descriptions_one_bearer`);
* it is **not a census of candidates**: a candidate bearer is one possible referent of a
  description, which need not be its referent in a given admissible interpretation, and whose
  existence is not asserted by being a candidate
  (`Cascade.DescriptionCount.Examples.candidates_are_not_present_bearers`);
* a number of **distinct bearers present in an admissible interpretation** would need an account
  of co-reference (a quotient of descriptions by identity of referent), of presence and existence,
  and of bearers that no description refers to (`Cascade.unreferred_invisible`).  That account is
  not developed in these books; no theorem here is about it.

`PossibleCount I φ k` says that some admissible interpretation has description count `k`.

**Results.**

* **The interval theorem** (`possibleCount_interval`).  On a free family that passes the global
  guard, with an acyclic organization and a unary reference formula `φ`, the possible description
  counts are exactly the interval `[countLo I φ, countHi I φ]`: `countLo` counts the descriptions
  all of whose candidates satisfy `φ`, `countHi` those some of whose candidates do.  Its
  combinatorial core is `choice_count_interval`.
* **Polar quantifiers are threshold predicates of the count** (`someQ_iff_count`,
  `allQ_iff_count`), but the polar verdicts do not determine the possible counts
  (`Cascade.DescriptionCount.Examples.polar_does_not_determine_count`).
* **Outside the class the interval is wrong.**  Correlations — a constraint coupling two
  descriptions, attributes of a shared bearer — break it
  (`Cascade.DescriptionCount.Examples.interval_wrong_when_coupled`).
* **Two exact procedures** (`possibleCounts`, through `Cascade.Answer.dispatch`): the interval
  procedure on its class, and an enumeration over the answer sets of the `which` family
  (`Inquiry.whichFamily`) for any well-formed input, capped in the number of descriptions and
  in the states of each search.  Both are proved against `Exact`, which fixes the published
  representation: the possible counts **in increasing order, without repetition, each at most
  `nDesc`** (`Exact`, `exact_functional`).

**Status in the language.**  The description count is a mathematical development and a pair of
certified procedures for researchers.  It is **not** a question of `Cascade.ask`: `Cascade.Ask` has
no counting constructor, and no question of the reference language asks "how many things?".
<!-- END GENERATED: moduledoc Cascade.DescriptionCount -->


## Exposition

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.

### Counting descriptions

This chapter is mathematics about the core setting.  It is **not** a question of `Cascade.ask`.

#### What is counted

`Cascade.DescriptionCount.countOf I φ W` is the number of **declared descriptions** of which φ (in
its bound description `v 0`) holds in the interpretation W, and `Cascade.DescriptionCount.PossibleCount
I φ k` says that some admissible interpretation has count k.  Three things must not be confused:

1. a **declared description** — an entry of the input's description table, which may refer to a
   bearer;
2. a **candidate bearer** — one possible referent of a description, which need not be its referent
   in a given admissible interpretation and whose existence is not asserted by being a candidate;
3. a **distinct bearer present in an admissible interpretation** — which would need an account of
   co-reference, presence and existence.

The count is of the first kind only.  Two descriptions whose only candidate is the same furnace both
satisfy "in the furnace room", so the only possible description count is 2, while in every
admissible interpretation the two descriptions refer to one bearer
(`Cascade.DescriptionCount.Examples.two_descriptions_one_bearer`).  A description with two candidate
bearers may refer to nothing while neither candidate exists, or to one of them while the other
exists unreferred (`Cascade.DescriptionCount.Examples.candidates_are_not_present_bearers`).

#### The interval theorem

**Theorem** (`Cascade.DescriptionCount.possibleCount_interval`).  On a free family that passes the
global guard, with an acyclic organization and a unary reference formula φ, the possible description
counts are exactly the integers from `countLo` — the number of descriptions all of whose
candidates satisfy φ — to `countHi` — the number some of whose candidates do.

Its combinatorial core is `Cascade.DescriptionCount.choice_count_interval`: choosing one value per
position from nonempty lists, the achievable numbers of positions satisfying a predicate form that
interval.

#### Thresholds are not counts

The verdicts of "does some description satisfy φ?" and "does every one?" are functions of the set of
possible counts (`technical/01_answering.md`), but not conversely: two inputs can give both questions the same verdicts
and have different possible counts (`Cascade.DescriptionCount.Examples.polar_does_not_determine_count`).

#### Outside the class

Correlation breaks the interval.  With two descriptions constrained to co-refer or both to refer to
nothing, the interval admits one description in the region, and no admissible interpretation has
that count (`Cascade.DescriptionCount.Examples.interval_wrong_when_coupled`); attributes of a shared
bearer make the counts of "attribute true" `{0, 2}` (executed, `Cascade.DescriptionCount.Examples`).

#### Two procedures and the published answer

The published answer (`Cascade.DescriptionCount.CountAnswer`) is `noAdmissible` or the list of
possible counts.  Its contract `Cascade.DescriptionCount.Exact` fixes the representation: the list
holds exactly the possible counts, **strictly increasing, without repetition, each at most the
number of declared descriptions**, so the exact answer is unique
(`Cascade.DescriptionCount.exact_functional`); the same members out of order or repeated are not it
(`Cascade.DescriptionCount.Examples.unordered_rejected`,
`Cascade.DescriptionCount.Examples.duplicates_rejected`).  Two procedures are proved against it: the
interval procedure on its class (`Cascade.DescriptionCount.intervalCounts_exact`), and an
enumeration over the possible answer sets of the `which` question for any well-formed input, capped
in descriptions and in the states of each search (`Cascade.DescriptionCount.familyCounts_exact`,
from `Inquiry.whichFamily_correct`).  `Cascade.DescriptionCount.possibleCounts` dispatches them
(`Cascade.DescriptionCount.possibleCounts_exact`); where both answer, they agree
(`Cascade.DescriptionCount.possibleCounts_agree`).

#### Status

The description count is a mathematical development with certified procedures.  Adopting
"how many declared descriptions satisfy φ?" as a question of the language would be a separate
decision; `Cascade.Ask` has no counting constructor.  A count of **distinct bearers** is not
developed: it needs a quotient of descriptions by co-reference, an account of presence and
existence, and an account of bearers that no description refers to (`Cascade.unreferred_invisible`).
