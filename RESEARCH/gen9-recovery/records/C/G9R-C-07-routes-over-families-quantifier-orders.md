---
id: G9R-C-07
title: Routes over a family of accounts — possible, every, particular; pooled routes need a directed family, not a greatest member
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/I/Lifting.lean:109-262,469-490", "work/2March05/lean_candidate/CascadeGen9/Books/II/Relations.lean:189-247,436-480,512-522", "work/2March03/STEWARD_ACCOUNT.md:107-128", "work/2March04/review/STAGE2_REVIEW.md:205"]
recovery_records: [C-11, C-13]
n_evidence: [Cascade.Family.pair_field_strict, Cascade.Decomposition.corr_cross_query, Cascade.Agreement.field_eq_of_image, Cascade.Agreement.image_eq_iff_fields, Cascade.Agreement.Separating.marginals_not_joint, Cascade.Excursion.Correlated.union_not_exact, Cascade.Excursion.Correlated.no_top, Cascade.Excursion.union_exact_of_top, Cascade.Excursion.possible_iff_top, Cascade.Excursion.absent_iff_bot, Organization.Lift.UnmetWitnesses.witnesses_do_not_meet, Organization.Grain.co_not_lift]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
For a family `F` of accounts with step relations `acc w`, three readings of "there is a route from `a` to `b`":
`PossibleRoute` (some account has one), `EveryRoute` (`F` inhabited and every account has one), `ParticularRoute` (one
list of intermediates works in every account). `empty_family`: on an empty family all three fail while the unguarded
universal holds.

Pooling. `JointlyDominated F acc := ∀ w₁ w₂ ∈ F, ∃ w ∈ F, acc w₁ ≤ acc w ∧ acc w₂ ≤ acc w`. Under it a route in the
pooled relation is a possible route (`possibleRoute_of_pooled`). Without it: three coarse legs each possible, a pooled
fine route exists, no account has it (`legs_in_different_accounts`, `split_not_dominated`). The joint profile
`profile '' F` is an adequate summary for every profile query; the pooled relation is not (`pooled_not_adequate`:
`{some true, some false}` and `{none}` pool alike and differ on an entailment); a conclusion can be entailed through a
per-account intermediate while no intermediate is common (`common_hides_varying_witness`). With records, the pair
(record value, reachability) is adequate for possible/every route after any record value, and bare reachability is not.

Reviewer residual (2March04): the prose said a pooled route is possible "only under" `JointlyDominated`. It is
sufficient; necessity was not shown.

## Present assessment against Version N (2026-12-01)
The joint-versus-pooled discipline is established throughout N: `Cascade.Family.pair_field_strict`,
`Cascade.Decomposition.corr_cross_query`, `Cascade.Agreement.field_eq_of_image` with `image_eq_iff_fields` (the image
under the joint view is exactly an adequate summary), `Cascade.Agreement.Separating.marginals_not_joint`. The route form
is `Cascade.Excursion.Correlated.union_not_exact`: two outsides each refuse a route their union allows. "A value is not
a witness" (Book I §10.1, `Organization.Lift.UnmetWitnesses.witnesses_do_not_meet`, `Organization.Grain.co_not_lift`)
is `common_hides_varying_witness`. The empty-family guard is built into `Field.Determined`.

One Gen 9 statement is stronger than N's. N's positive result is `Cascade.Excursion.union_exact_of_top`: the union of a
family's excursions is exact when the family has a *greatest member*. Gen 9's `JointlyDominated` asks only that the
family be *directed* under inclusion. For a finite inhabited family the two coincide; for an infinite family directed is
strictly weaker (an increasing chain with no maximum), and it still suffices because a route uses finitely many steps.
So N's hypothesis can be weakened, by the Gen 9 proof.

The reviewer's residual has a definite answer: directedness is not necessary. Two accounts with one edge each,
`{a→b}` and `{c→d}`, on four distinct points: every pooled route is a single edge and is possible, and no account
contains both edges. (Hand check; not run in Lean.)

N has no three-way naming of the quantifier orders. `ParticularRoute` is the `∃∀` form; N's nearest statement is the
difference between question-by-question and joint conservativity
(`Organization.Redescription.Joint.Atomic.single_not_joint`), which is the same phenomenon one level up.

## Residual question and next discriminator
(1) Lean target over N: replace the top-member hypothesis of `Cascade.Excursion.union_exact_of_top` by directedness of
`Fm` under pointwise inclusion; prove; keep `Correlated.no_top` as the counterexample for the undirected case.
(2) The exact condition for "every pooled route is possible" is, by definition, that each pooled route lies in one
member. Is there a condition on the family that is checkable without enumerating routes and weaker than directedness?
The two-edge example shows any such condition must look at composability of edges across members, i.e. at pairs of
members whose edges share an endpoint. Conjecture worth one attempt: directedness restricted to members that share a
vertex in the support of their edges is sufficient.
