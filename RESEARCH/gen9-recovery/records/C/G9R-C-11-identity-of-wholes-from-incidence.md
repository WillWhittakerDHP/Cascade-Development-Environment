---
id: G9R-C-11
title: Two shared members — robustness of overlap, and identity of wholes under "two members lie together in at most one whole"
kind: recovered-result
status: open
classification: conservative-extension
books: [II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/II/Incidence.lean:161-178,239-253,789-800", "work/2March04/review/STAGE1_ANSWER.md:110-130", "work/2March04/review/STAGE2_REVIEW.md:173-174"]
recovery_records: [C-18]
n_evidence: [Organization.Incidence.Extensional, Organization.Incidence.EmptyWholes.not_extensional, Organization.Incidence.factors_through_fib_iff, Organization.Language.extensional_iff_not_sat, Organization.Incidence.NestClosed, Organization.Incidence.polarity_gc]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
`Overlap2 w w' := ∃ a ≠ b, a, b ∈ w ∩ w'`. `overlap2_robust`: for any `x` some shared member differs from `x` — the
overlap survives the removal of any one member. `PairDetermines := ∀ a ≠ b, a, b ∈ w → a, b ∈ w' → w = w'` (the axiom
of a partial linear space). `eq_of_overlap2`: under it `Overlap2 w w' → w = w'`. One shared member gives no such
conclusion (`one_shared_distinct_under_pattern`).

Reviewer (independent derivation): under inherited (transitive) membership any subwhole with two members violates
`PairDetermines`, so the rule is coherent only with immediate membership. A control was requested and never added.
"Withdrawal" of a member was not modelled; three readings were named (delete a membership fact, delete the member, pass
to a sub-account).

## Present assessment against Version N (2026-12-01)
N has one identity criterion for wholes: `Organization.Incidence.Extensional` (the contents map is injective), with
`EmptyWholes.not_extensional` as the failure and `Organization.Language.extensional_iff_not_sat` showing it needs
negation and a universal quantifier. `factors_through_fib_iff` says which questions contents can answer.

`PairDetermines` is a different, stronger kind of criterion: identity from a *fragment* of the contents. It is not in N.
Their relation is easy and unstated: under `PairDetermines` two wholes with the same contents and at least two members
are equal, so `PairDetermines` gives extensionality on wholes of size ≥ 2 and says nothing about smaller ones; N's
counterexample to extensionality (two empty wholes) is compatible with `PairDetermines`.

The reviewer's incoherence is a precise statement in N's vocabulary: `PairDetermines` and
`Organization.Incidence.NestClosed` cannot both hold when some proper subwhole has two members. N keeps immediate and
inherited membership apart, so the hypothesis has somewhere to live.

`Overlap2` and its robustness are new vocabulary over N; `ShareM` is the one-witness case. No N answer changes.

Why this may matter more now: N's open question 12 (Reference 9 §9.4, "Distinct bearers") and the Gen 9 Owner concern
about identifying candidates across accounts both ask for identity criteria that do not presuppose names.
`PairDetermines` is the only such criterion either project has written down for wholes.

## Residual question and next discriminator
Lean targets over `Organization.Incidence`: (a) `PairDetermines I → ∀ w w', fib I w = fib I w' → (∃ a b, a ≠ b ∧ I a w ∧ I b w) → w = w'`;
(b) `PairDetermines I → NestClosed I child → child w v → (∃ a b, a ≠ b ∧ I a v ∧ I b v) → w = v`, the reviewer's control,
which forces every two-member subwhole to equal its parent; (c) the general form: for which `k` does "any `k` members
lie together in at most one whole" hold, and is the least such `k` a useful invariant of an incidence (it is the
polarity closure of `Organization.Incidence.polarity_gc` being determined by `k`-subsets). Withdrawal remains
unmodelled; N's restriction/expansion algebra acts on families, not on one incidence.
