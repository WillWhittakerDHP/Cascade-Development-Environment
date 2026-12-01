---
id: G9R-C-03
title: Matchings — admissible, possible and warranted pairs; what N has, what the recovery file adds, what remains
kind: recovered-result
status: partially-resolved
classification: genuine-opportunity
books: [II]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["commissions/2March01/authority/OWNER_DIRECTION.md:13", "commissions/2March01/basis/RESEARCH_QUEUE_EXCERPT.md:6-8", "commissions/2March01/COMMISSION.md:114-122"]
recovery_records: [C-06]
n_evidence: [Organization.Lift.Matching, Organization.Lift.matching_iff_hall, Organization.Lift.nbhd, Organization.Lift.Bicover.bicover_no_matching, Organization.Lift.matching_compVia, Organization.Lift.MatchingComposition.matching_cov_not_matching, Organization.Lift.MatchingComposition.composite_matching_no_factor, Cascade.Answer.Field]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Matchings.lean"]
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
The Owner's opening direction for the 2March series (2026-11-18) named a matching branch. Queue items 16 and 19 fixed its
content: for two position sets under a one-to-one constraint, keep apart (i) a pair admissible under local constraints,
(ii) a pair occurring in some compatible complete arrangement, (iii) a pair occurring in every compatible complete
arrangement, with arrangements indexed by account. Item 19 claimed that a graph pooled from individually possible
pairings can admit a complete matching no compatible account supports. Hall's theorem was to be used only where its
finite premises were present. No draw supplied positions with a one-to-one constraint, and Gen 9 proved nothing here.

## Present assessment against Version N (2026-12-01)
**What N has.** Existence of a matching inside one relation.
`Organization.Lift.Matching R U V` is a bijection of `U` onto `V` inside `R`.
`Organization.Lift.matching_iff_hall` is Hall's criterion for an injective `f : A → B` on a whole finite carrier (imported
from Mathlib). `Bicover.bicover_no_matching` shows two-sided coverage does not give a matching.
`matching_compVia`, `MatchingComposition.matching_cov_not_matching` and `composite_matching_no_factor` settle composition
through a middle region. N has nothing about a pair across a family of matchings.

**What the lead's file adds** (`Gen9Recovery/Matchings.lean`, read, not rebuilt by me). A compatible account is a
bijection; a family is a set of them. `Possible` and `Warranted` are N's answer field and `Field.Determined` of the
question "what is `a` paired with?" (`possible_iff_field`, `warranted_iff_determined`). Grades separate:
`DeadPair.admissible_not_possible`; `Traced.warranted_and_open` (one pair in every complete matching while two complete
matchings survive — item 16). Item 19 is proved: `Rotations.pooled_invents` (the three rotations of three ends pool to
every pair, and a transposition is a complete matching no account supports). Two positive results Gen 9 did not have:
`pooled_within` (when the family is all complete matchings inside a relation, pooling invents nothing) and
`warranted_pooled` (a warranted pair survives pooling). `within_nonempty_iff_matching` links to N's `Matching`.

**What remains.**
1. No criterion for the grades. For a finite relation: `(a, b)` is possible iff `R` with `a` and `b` deleted still
   satisfies Hall; `(a, b)` is warranted iff a matching exists and deleting the pair `(a, b)` alone destroys every
   matching. Neither is stated over `Organization.Lift.nbhd`.
2. `Rotations.not_within` shows a family need not be `within R`. The exact condition is closure under pooling
   (`Γ = pooled Γ`); it is implicit in the file and not stated as an iff.
3. Hall in N covers an injective map of a whole carrier. A version for `Matching R U V` on subsets, and the link from
   the injective criterion to the bijective definition, are absent (see "possible deficiency" below).
4. The Owner's direction tied matching to orientation: which end is which. Nothing connects a warranted pair to an
   orientation of an occurrence (`Organization.Occurrence.upstream_reverse_conv` is N's only orientation result).

**Possible deficiency in N, for Owner adjudication.** Book II §4.1 describes the fourth lift as "a matching — an
injective assignment of related partners" and says Hall's theorem "is the exact criterion for an injective matching of a
finite carrier". The Lean definition `Organization.Lift.Matching` is a *bijection of `U` onto `V`*, and
`matching_iff_hall` characterises a different object (an injective total map `A → B`, no subsets, no surjectivity). No N
theorem relates the two. The prose is true of `matching_iff_hall` and is not a criterion for the declared lift.

## Residual question and next discriminator
Lean targets over N's definitions: (a) `Matching R Set.univ Set.univ ↔ Fintype.card A = Fintype.card B ∧ Hall R` for
finite carriers; (b) `Possible (within R) a b ↔ R a b ∧ Hall (R restricted off a, b)`; (c)
`Γ = within R for some R ↔ Γ = pooled Γ` for a family of bijections. (c) decides whether a family of accounts can be
replaced by a relation of admissible pairs, which is the question item 19 was really asking.
