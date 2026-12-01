---
id: G9R-B-08
title: Summaries that save work — Gen 9's missing interface summary is established in N; what remains is exact summaries of correlated families
kind: recovered-result
status: resolved-in-N
classification: established-in-N
books: [I, II]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["work/1March04/lean_candidate/CascadeGen9/Books/I/Summaries.lean:100-102,136-137", "work/1March04/deliverables/COMPOSITION_RESULTS.md:18-25", "work/1March06/deliverables/SUMMARY_MATRIX.md:1-21", "work/1March06/lean_candidate/Joins.lean:201-270", "work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:154-178", "work/1March06/review/stage2/REVIEW_STAGE2_RF.md:137-148", "work/1March09/placement/staged/CURRENT.md:186-196"]
recovery_records: [B-18, B-21, B-01]
n_evidence: [Cascade.Sufficiency.SuffOn, Cascade.Sufficiency.cache_sound_iff, Cascade.Agreement.field_eq_of_image, Cascade.Agreement.image_eq_iff_fields, Cascade.Family.hull_not_complete, Cascade.Family.twoSearch_exact_iff, Cascade.Excursion.route_congr_summary, Cascade.Excursion.Correlated.union_not_exact, Cascade.Excursion.possible_iff_top, Cascade.Excursion.absent_iff_bot, Form.glue_exact, Form.reuse_of_summary, Cascade.Assembly.irect_iff, Cascade.Assembly.rect_iff_product, Cascade.Assembly.amalg_iff_exchange, Cascade.Family.pair_field_strict]
recovery_lean: []
depends_on: [G9R-B-01]
importance: medium
---
## Historical observation (Gen 9)
Owner-directed adequacy criterion (inventory I19) and directive part 5. `Adequate 𝒜 sm Qy` (equal summaries ⇒ equal query on the class) ⇔ the query factors through the summary. Three route queries over a family of accounts: `PossibleRoute` (some account), `EveryRoute` (each account has some route), `ParticularRoute` (one route in every account). Pooled union of edges is adequate for none (`pooled_false_route`: `s→m` in one account, `m→t` in the other); the common intersection is exact for `ParticularRoute` (`particularRoute_iff_common_path`) and loses `EveryRoute`; `ReachSummary` (set of per-account reachability relations) is adequate for Possible and Every — but, per the reviewer, it is "the per-account answer table … the route analogue of the indicator triviality". Safe joins: `product_eq_joint_iff` (product of images = joint image ⇔ `Rectangular`), `natJoin_eq_iff_mvd`. Never built: the reviewer-required compositional summary ("reachability between interface nodes of the glue equals the transitive closure of the union of the component summaries"), an interface-restricted summary with an "interface leak" control. The Owner's item 37 (Book III growth concern) names summary adequacy as the intended tool.

## Present assessment against Version N (2026-12-01)
Everything Gen 9 proved is in N, and the two things Gen 9 could not build are N theorems.
* adequacy = factoring: `Cascade.Sufficiency.SuffOn`, `cache_sound_iff`, `Cascade.Agreement.image_eq_iff_fields`;
* `pooled_false_route` is `Cascade.Family.hull_not_complete` (the same three edge sets) and, at an interface, `Cascade.Excursion.Correlated.union_not_exact`; `twoSearch_exact_iff` says exactly when union and intersection suffice;
* the compositional/interface summary: the excursion theorem (`Cascade.Excursion.route_congr_summary`: same inside steps and same excursions ⇒ same bounded route answers; sealing is the "interface leak" premise, `Cascade.Excursion.Unsealed.steps_not_summary` its control) and `Form.glue_exact` / `Form.reuse_of_summary` for fully specified pieces;
* three quantifiers: possibility at a greatest member (`possible_iff_top`), absence at a least member (`absent_iff_bot`); `ParticularRoute` is a route in the intersection, i.e. the hull's lower end;
* safe joins: `Cascade.Assembly.irect_iff` (a family of pairs is the compatible join of its projections iff closed under recombination at equal interface values) is `natJoin_eq_iff_mvd` with the shared attribute as interface; `rect_iff_product` is `product_eq_joint_iff`. N also supplies the unification Gen 9 noted but never made: rectangularity, MVD and amalgamation are one condition (`amalg_iff_exchange`).

## Residual question and next discriminator
(1) An exact, smaller-than-the-family summary for a *correlated* family of outsides when no top or bottom exists. N says only that union is not exact; Gen 9's `ReachSummary` (keep the set of per-member summaries) is exact but saves nothing. Open in both; N lists "necessary reuse conditions" as open (technical/09 §9.4 item 6). A discriminator: for a family of excursion summaries, characterize the least quotient of the family through which all bounded route questions between interface vertices factor (it is `Cascade.Agreement.view` of the family for that question language; the question is when it is small). (2) `EveryRoute` (∀ account ∃ route) versus `ParticularRoute` (∃ route ∀ account) over N's presentations: the leaf-claim setting separates common from independent witnesses (`Form.LeafClaim.holds_shared_imp_independent`) but routes across completions are only decided as possible-yes / possible-no; "one named route present in every completion" is not an N question type. Whether it should be is a Book II question. (3) Owner item 37 (growth in Book III): N now offers concrete tools (excursion summaries, amalgamation, tree messages) that did not exist when the concern was written; evaluator D owns the item.
