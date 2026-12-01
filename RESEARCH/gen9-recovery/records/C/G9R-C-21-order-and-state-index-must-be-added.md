---
id: G9R-C-21
title: Family statuses carry no order, and link records read jointly need a state index — why the next book must add structure
kind: later-book-intention
status: deferred
classification: later-book
books: [III]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean:131-166", "work/2March08/STEWARD_ACCOUNT.md:56-60", "work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md:28,34", "work/2March09/STEWARD_ACCOUNT.md:20,182-203", "commissions/2March07/authority/1M09_GOVERNOR_ASSESSMENT.md:8-10"]
recovery_records: [C-42, C-43]
n_evidence: [Cascade.Answer.Field, Cascade.Family.expand_field, Cascade.Family.expand_needs_premise, Cascade.Standin.interval_needs_independence, Cascade.Sufficiency.one_shot_is_revision]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
**Three explanations of a changed relational verdict** (2March08). (i) One distinction, two static accounts: a register
relation entailed, connection mixed. (ii) A coarser distinction that forgets links identifies the two accounts. (iii)
Ordered change. The third is not expressible from family statuses: `entailed_reindex`, `excluded_reindex`,
`mixed_reindex`, `inconsistent_reindex` (each status is invariant under any bijection of the account index),
`status_swap`, `no_order_in_family`. A before/after reading needs added order.

**An adverse case** (2March09, case 1.5; no assessment recorded). Claim under test, from 1March09 `ReadLinks`: if two
link records with coherent readings each warrant a link and every coherent pair routes, the route is entailed on the
inhabited joint family. Adverse pattern: the two records were taken before and after an intervention that changed an
opening; combining them entails a route the original description explicitly denies. The warrants and the coherence
relation carry no state index. The conditional survives formally (a coherence relation excluding cross-state pairs
blocks the misuse). Recurring first discrepancy across that batch: the record-to-premise translation — the tying
premise was implicit, time-scoped or stipulated.

## Present assessment against Version N (2026-12-01)
The reindexing lemmas are immediate in N: the field is the image of the family (`Cascade.Answer.Field`), and an image
does not see how the family is indexed. N states the consequence as scope: "No theory of state and change: families can
be paired with successors under a supplied transition contract; nothing more is claimed about time" (Book I §16.3), and
Book II: "how a change happens over time is not this book's subject". The one thing N proves is that pairing with
successors is an expansion (`Cascade.Family.expand_field`, with `expand_needs_premise`: exact only if every member has a
successor). So Gen 9's finding is established as a boundary, and N has gone one step further by saying what a supplied
transition does to present answers.

The adverse case is not about Books I–II mathematics failing; it is about a missing index in the *supply*. N has the
shape of the repair without the time: in `Cascade.Standin.Presence` an alternative pairs a structure with a condition
on worlds, and `interval_needs_independence` proves that when edge presence and a world condition are correlated the
two cannot be combined independently. Two link records from different states are such a correlated pair: each edge is
present only in its own state. Reading them jointly as one account is the product error.
`Cascade.Sufficiency.one_shot_is_revision` is the Book I relative: evidence that removes one situation and admits
another is a revision, not a restriction.

Why later-book: stating "the opening changed between the two records" needs an order on observations, which neither
book has and which N explicitly hands forward (Book I §16.4: later work "supplies whatever meanings — structure,
definitional laws and constraints, types, time — its questions need").

## Residual question and next discriminator
For the book that adds time: (1) a link warrant should be a pair (state, link), and coherence should be defined only
within a state; the Gen 9 conditional is then true as stated and the adverse case is excluded by typing, not by a side
premise. (2) Minimal Lean discriminator available now, over N: two stand-in alternatives with disjoint world conditions,
each with one known edge; the union family has no member containing both edges, so "route through both" is determined
*no*, while the pooled graph answers *yes*. It is `Cascade.Excursion.Correlated.union_not_exact` with the correlation
named "state". (3) Whether the static part of this — records carry a scope under which they hold — should already be
required in Book II inputs is a question for the Owner; Gen 9's batch says the tying premise was missing in practice
more often than any mathematical premise.
