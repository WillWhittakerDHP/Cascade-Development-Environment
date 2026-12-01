---
id: G9R-A-18
title: Reach through tokens: Horn completeness, index erasure, and exclusion only over a closed family
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["series/MathTest/MathTest08/workers/C/ACCOUNT_C.md:22-88,111-187", "series/MathTest/MathTest08/STEWARD_ACCOUNT.md:24-27", "commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:347-355"]
recovery_records: [A13, H08, H09, J03]
n_evidence: [Cascade.Language.Rule.forall_iff, Cascade.Language.interval_exists_iff, Cascade.Supply.absence_not_negative, Cascade.Supply.completeness_closes, Cascade.Family.hull_not_complete, Cascade.Family.twoSearch_exact_iff, Cascade.Relational.zoom_exact_iff, Cascade.Relational.push_tc_exact_iff, Form.Pres.possNo_iff]
recovery_lean: []
depends_on: [G9R-A-15]
importance: medium
---
## Historical observation (Gen 9)
Steward worker (MathTest08). Tokens `step c x y`, `reach c x y` over an index `c`, rules reflexivity, step ⇒ reach, reach∘step ⇒ reach and (added after a defect found by a development driver) reach∘reach ⇒ reach. `horn_complete_reach`: rule entailment of a reach token equals semantic entailment over all organizations satisfying the observation. Without the transitivity rule `{reach x y, reach y z} ⊬ reach x z`. `step_incomplete`: completeness fails for *step* tokens when the observation contains reach tokens (on a two-place carrier an observed reach forces the step): a carrier-size effect. Indexed entailment is single-context reach of the least recording organization; erased-index entailment is mixed reach; they agree everywhere iff erasure is exact (second draft R9: iff single-context reach is reflexive and transitive). Negative side: over all organizations no token question is ever excluded (`open_never_excluded`); over a declared family, reach is excluded iff some member satisfies the observation and every such member has a no-exit set containing the source and omitting the target (`closed_excluded_iff_noExit`); a closed family's induced `Con` is the `Con` of no information system on the full token type (`closed_no_infoSys`).
Membership tokens: with `mem`, `reg` and derived `shared`, `overlap`, entailment coincides with block intersection of recorded membership; "evidential compatibility is not shared membership". MathTest09 later classed the supplied `reg` tokens as a convenience definition.
Second-draft unifications (A13): for a map, group-connectedness ⇔ fibre-connectedness and soundness ⇔ reach-exactness; every coarse route is the image of a fine route iff no step is introduced and routes lift.
Unresolved by the worker: whether a closed class can be justified for an actual house; a token-side expression of "only through X"; the characterization of entailed steps.

## Present assessment against Version N (2026-12-01)
The positive side is N's Horn necessity at the least member (`Cascade.Language.Rule.forall_iff`) with reachability rules as the rule set; the statement for reach tokens is an instance once the rules are written as `Cascade.Language.Rule`s. "Open never excludes, closed can" is N's interval supply: a tuple outside the *possible* set is known not to hold, missing supply is not negation, and only a completeness claim closes (`interval_exists_iff`, `Supply.absence_not_negative`, `completeness_closes`); for presentations, a *no* needs the bottom completion and a boundary claimed closed (`Form.Pres.possNo_iff`). The index-erasure splice is the incompleteness of the hull for a correlated family (`Family.hull_not_complete`, `twoSearch_exact_iff`). The A13 unifications are `Cascade.Relational.zoom_exact_iff` (which is the iff Gen 9 had as R7) and `push_tc_exact_iff` (the weaker exchange condition for closures).
Not in N: `closed_excluded_iff_noExit` as a criterion (exclusion of reach over a family by a common cut); the carrier-size incompleteness of step tokens; R9's "erasure exact iff single-context reach is reflexive and transitive" as a theorem about an indexed family of relations. H09's token membership layer is superseded: N's incidence is an interpretation of a signature and overlap is a positive existential formula, with no registration tokens.

## Residual question and next discriminator
1. Lean target: over a family `F` of step relations on one carrier, "target unreachable from source in every member" iff every member has a forward-closed set containing the source and omitting the target (trivial per member); the non-trivial question is when one *common* set works, which is the hull's lower search: exactly when `⋃₀ F`'s reach equals the union of members' reach on that pair. State it with `Cascade.Family.hull`.
2. R9 over N: for an indexed family, the erased union's reach equals the union of per-index reach iff the union of per-index reach relations is transitive. Small; connects Gen 9's "context" vocabulary to N's hull.
3. The worker's open question whether a closed class is ever justified for an actual house is N's §16.2 condition of use, unchanged.
