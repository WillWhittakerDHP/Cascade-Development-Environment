---
id: G9R-A-05
title: Same bearer with identity open: criterion, product obstruction, warrants, and the missing evidence
kind: recovered-result
status: partially-resolved
classification: established-in-N
books: [I]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest06/basis/returns/MathTest04/STEWARD_ACCOUNT.md:9-32,120-128,175", "series/MathTest/MathTest04/MathTest04.lean:44-213", "series/MathTest/MathTest05/MathTest05.lean:34-63,220-300", "commissions/MathTest06/basis/governor/BEARER_STRATEGY_TESTS.md:38-48,68-85"]
recovery_records: [A01, C01, C02, C04, D04, D05, E01, E02]
n_evidence: [Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.Reference.corefA_refl_iff, Cascade.Reference.strictA_conflict_forbids_coref, Cascade.Assembly.rect_iff_product, Cascade.Agreement.Separating.marginals_not_joint, Cascade.Abstraction.nonidentifiable, Cascade.Observation.resolves_iff_factor, Cascade.Answer.Field.determined_iff, Cascade.coref_merge_conflict, Cascade.coref_split_consistent, Organization.Occurrence.SameSite.occurrence_witness_fitting]
recovery_lean: []
depends_on: []
importance: high
---
## Historical observation (Gen 9)
MathTest04 (Steward; question posed by the Governor with the Owner's approval). `F ⊆ X × X` the jointly admissible referent pairs. `Same` entailed iff `F ≠ ∅` and `F ⊆` diagonal; same-and-open iff moreover the first marginal is not a singleton. On a product `S × T`, `Same` is entailed iff `S = T = {x}`: a product never has sameness entailed with identity open. A keyed rejoin at a fixed key is a product (`rfl`), so a shared name, label or key cannot support same-without-which; a common registration `{(r o, r o) : o ∈ U}` can, but (MathTest09) only by writing one map twice. Common bearer is strictly weaker than common origin (`coBearer_without_coOrigin`). The empty family "determines" every question under a constant record while its status is inconsistent (`constRecord_determines_empty`).
MathTest05: `SameOpen` as a verdict pair; a retained record determines the common bearer iff no fibre is same-open; matched-feature warrant: matching values of a feature injective on the candidate set entail sameness, and a non-injective feature admits two subjects.
Governor tests: report applicability before answer; guard co-reference by an actual present common bearer (two absent subjects must not count as one); store subject and organization possibilities jointly (`{(A,A),(B,B)}` versus `{(A,B),(B,A)}`).
Coverage limit, twice observed: no drawn case warranted same-with-open-identity from actual evidence; it appeared only in stipulated controls. Suggested: draw cases with co-production evidence (one instrument, one test event).

## Present assessment against Version N (2026-12-01)
N establishes the core. Co-reference is a relation inside one interpretation, certain co-reference with open bearer is a theorem (`Cascade.Reference.CorefOpen.coref_certain_bearer_open`), and the guard is built into the definition: `corefA W d d ↔ W.ref d ≠ none` (`corefA_refl_iff`), so a description that denotes nothing co-refers with nothing. Applicability-before-answer is N's polar question with presupposition and the third value *inapplicable*. The empty-family defect cannot arise: a determined field requires a member (`Cascade.Answer.Field.determined_iff`). The product obstruction is `Cascade.Assembly.rect_iff_product` together with the diagonal/antidiagonal separation (`Agreement.Separating.marginals_not_joint`); identity as determination by a description is `Observation.resolves_iff_factor` and `Abstraction.nonidentifiable`. Identity and distinctness evidence acting on descriptions: `Cascade.coref_merge_conflict`, `coref_split_consistent`. Co-bearer versus co-origin corresponds to N's one-witness versus one-occurrence versus one-fitting (`Organization.Occurrence.SameSite.occurrence_witness_fitting`).
What differs: N supplies co-reference as a constraint (`Fml.coref`); it has no theorem saying *which evidence* can warrant it. Gen 9's exact statement "identification is the only route through separate records; a shared key gives a product, hence never same-open" is not an N declaration, though it is a two-line corollary of `rect_iff_product`. The matched-feature warrant is obtainable but unstated. Values "plural" and the mixing of "none" with distinct unlisted bearers under one "other" token have no N counterpart beyond the listing marker of Book II §3.3.
The empirical limit stands and N repeats it (technical/09 §9.3 "Empirical adequacy").

## Residual question and next discriminator
1. Corollary to state over N: if `Γ ⊆ X × X` is `Cascade.Assembly.Rect` and `p ↦ p.1 = p.2` is determined true on `Γ`, then `Prod.fst` is determined on `Γ`. This is the product obstruction; it tells a user that a coref constraint in an N input is never derivable from separately supplied candidate lists.
2. Open, empirical (Steward suggestion, never run): find actual records whose evidence yields a sub-diagonal, non-identifying family without stipulation. Until then every `coref` constraint in an N input is added supply and should be tagged so in `Cascade.askScoped`.
3. Distinct-bearer counting is N's own open item (BOOK/GENERATED/reserved.md, technical/09 §9.4 item 12); Gen 9's `SameOpen` fibre criterion is a candidate ingredient for the quotient by co-reference.
