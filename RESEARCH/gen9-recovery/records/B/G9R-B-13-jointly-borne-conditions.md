---
id: G9R-B-13
title: Conditions borne jointly by several bearers; joint attribution through member and collective laws
kind: open-question
status: open
classification: needs-new-construction
books: [I, II]
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["work/BookI_Full_Checkpoint03/checkpoint/CP-B1-03_candidate.md:66,144", "work/1March04/deliverables/BOOK_I_CANDIDATE.md:76-86", "work/1March04/deliverables/COMPOSITION_RESULTS.md:5-16", "commissions/1March06/basis/BOOK_I_HANDOFF_r6.md:15-17", "work/1March04/review/REVIEW_STAGE2.md:28,100-102", "work/1March01/STEWARD_ACCOUNT.md:96,122", "work/1March06/E1_APPLICATIONS.md:16"]
recovery_records: [B-32, B-10]
n_evidence: [Cascade.World, Cascade.Reference.corefA, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.Agreement.Separating.marginals_not_joint, Organization.Lift.Ex, Organization.Lift.All, Organization.Lift.Cov, Form.LeafClaim.holds_shared_imp_independent, Cascade.Support.Alternatives.alternatives]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Two layers. (a) Proved (1March04–05): for two occurrences, the diagonal, crossed and full families have equal marginal candidate sets while `SameBearer` is Entailed / Excluded / Mixed; `Excluded SameBearer ⇔ Entailed DistinctBearers` only when both occurrences are covered. `JointPossibility` assigns a *set* of subjects per occurrence; `JointAttributedOn F o T`. Law consumption: a member law at the occurrence transfers to each member of `T`; a collective law gives a conclusion about the set as a whole. Control `same_bearers_member_transfer_separates`: two families with the same possible bearers `{ca, cb}`, both satisfying the law — the conclusion about `ca` is Mixed on the alternatives family and Entailed on the jointly-attributed family: "Joint attribution, not the bearer set or the law, licenses the transfer." (b) Open (CP03, proposed row B1-R37): witness, distinction and reading interfaces were never stated over `JointPossibility`; one condition jointly borne by several constituents has no record interface. Kept distinct from apportioned degree (graded responsibility — out of scope throughout) and from overdetermination (two sufficient causes).

## Present assessment against Version N (2026-12-01)
Layer (a) for single bearers is in N: co-reference as a partial equivalence, certain co-reference with the bearer open, and the diagonal/antidiagonal separation. The covered-ness caveat is N's "a description that denotes nothing co-refers with nothing, not even itself".
Layer (b) is not in N. An N interpretation gives each description at most one bearer (`Cascade.World`, `ref : ℕ → Option ℕ`); "these two valves jointly are the restriction" is not a denotation. The three readings Gen 9 distinguished do have N shadows, none of them at the reference layer: alternatives = a description with two candidates; joint bearing = a description denoting a *whole* whose constituents are the bearers (Book II organizations), with the member/collective law distinction then being the `All` versus `Ex`/`Cov` lift of an attribute from participants to the whole; overdetermination = two supports (`Cascade.Support.Alternatives.alternatives`). The Gen 9 control says these must not be conflated, and N's vocabulary can keep them apart — but no N theorem relates a description-of-a-whole to its constituents' attributes (attributes belong to bearers; a whole is a blob, and technical/09 §9.4 item 1 leaves "are candidate bearers blobs?" undecided).

## Residual question and next discriminator
Decide by construction whether joint bearing needs set-valued reference or is adequately a description of a whole. Test: encode Gen 9's control in N twice — (i) one description with candidates `{ca, cb}`; (ii) one description denoting a whole with constituents `ca`, `cb` and a constraint "the attribute holds of the whole iff it holds of every constituent" (member law) or "of some" (collective reading). Expected: the question "does `ca` have the attribute?" is underdetermined in (i) and determined in (ii) under the member law. If (ii) needs the whole to be a bearer and a blob at once, the test hits §9.4 item 1 and that open question becomes owed. Graded/apportioned responsibility remains outside (no quantities in N).
