---
id: G9R-D-26
title: 'Quotient maps from record classes to answer classes; composition under successive changes'
kind: opportunity
status: partially-resolved
classification: obtainable-from-N
books: [I]
origin: unclear
origin_date: 2026-11-12
gen9_sources: ["sources/planning/Post_ASI_Pre_Gen9_Plan.md:708-738", "FUTURE_PLANNING.md:33", "sources/planning/FUTURE_PLANNING.md:94"]
recovery_records: [D-47]
n_evidence: [Cascade.Observation.resolves_iff_factor, Cascade.Observation.restates_iff_coarsest, Cascade.Observation.Resolves.trans, Cascade.Agreement.factors_iff, Cascade.Agreement.respects_iff_descends, Cascade.Agreement.image_of_descends]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Assistant-authored handoff of Cascade 3.0.0 follow-on mathematics, kept at Will's request ("Please keep these
suggestions on that document"); standing in Gen 9: "opportunities, not compulsory preliminary projects". For a
family ι : I → E, record ρ, question q, with r = ρ ∘ ι and a = q ∘ ι: construct the canonical map [i]_r ↦ [i]_a
between kernel classes; prove computation on representatives, surjectivity, identity and composition laws; the map
from answer classes to answer values is injective; among setoids compatible with the answer, ker a is the largest.
With `RecordTracks`, obtain maps between record classes of the original and changed family and prove that the maps
for successive changes compose. Distinction to keep: "A determined question and a live fiber answering the current
observation are different jobs." Not executed.

## Present assessment against Version N (2026-12-01)
N has the content as kernel inclusions on a family and not as maps of quotient types. Existence of the class map is
`resolves_iff_factor` (needs `Nonempty A`; uses choice). "ker a is coarsest" is `restates_iff_coarsest`, stated for
observations. Descent of a change to the view is `respects_iff_descends` with `image_of_descends`, for an
endo-operation and a language view; iterates are in the lead's `respects_run`. The kept distinction is kept:
`Resolves` quantifies over outcomes; the live fibre is a restricted family's field.

## Residual question and next discriminator
Three routine items, none changing an N answer: (i) `Quotient (ker r) → Quotient (ker a)` with its computation rule,
surjectivity onto realised classes, and injectivity of the answer-value map (Mathlib `Quotient.map'`); (ii) the
composition law: if f and g respect agreement with descents F and G, then g ∘ f descends to G ∘ F on realised
views (one line from `respects_iff_descends`, but absent); (iii) the two-carrier case, where N would use a
`Cascade.Supply` trace rather than an endo-map. Worth doing only if a later book wants class maps as objects, for
example for the Cascade 4.0.0 correspondence (G9R-D-04).
