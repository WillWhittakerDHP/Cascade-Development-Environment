---
id: G9R-E-02
title: The Owner's five candidate meanings (account, witness, record, question, distinction) measured against N's description / bearer / attribution / policy grammar
kind: open-question
status: partially-resolved
classification: uncertain-placement
books: [I]
origin: Owner
origin_date: 2026-11-19
gen9_sources: ["commissions/Repeal_Checkpoints_Definitions01/COMMISSION.md:19-31", "commissions/Repeal_Checkpoints_Definitions01/basis/prepared/COMMISSION.md:13-25", "work/BookI_Full_Checkpoint03/review/DRAFT_FINDINGS_FOR_STAGE2.md:12-22", "work/Repeal_Checkpoints_Definitions01/impact/IMPACT_MAP.md:196-292", "work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:80-308"]
recovery_records: [E-50, B-05, E-53, E-57]
n_evidence: [Cascade.World, Cascade.reportHolds, Cascade.Policy, Cascade.Reference.InputA, Cascade.Reference.AdmissibleA, Cascade.Reference.unreferred_invisibleA, Cascade.Answer.WhichCorrect, Cascade.filter_changes_answer, Inquiry.Resolution.qualification_not_filter, Cascade.Family.restrict, Cascade.Reference.strictA_forces_denotation, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.Family.pair_field_strict]
recovery_lean: []
depends_on: [G9R-E-01, G9R-E-03, G9R-E-04]
importance: high
---
## Historical observation (Gen 9)
Owner (relayed in the Governor-written commission, as "rough candidate meanings … questions for formalization, not adopted definitions"): (1) **Account** — the full set of records and distinctions related to a candidate bearer (a property or one of its constituent wholes may be the candidate bearer). (2) **Witness** — a description of an attributable *real physical condition*; observations and reports are supplied evidence and may be mistaken; keep apart the condition, a description, an observation, its warrant, and a candidate-bearer attribution. (3) **Record** — a pairwise correlation of a candidate bearer and a witness. (4) **Question** — a qualification for inclusion in a distinguished subset of records. (5) **Distinction** — a selection operation on the relevant function, selecting for the witness while restricting the candidate bearer. Requested: the weakest coherent structure in which the five work together, tested on joint compatibility, overlapping distinctions, omitted candidates, one condition with several bearers, several records on one bearer, witness identity and repeated reports, and the apparent account/distinction cycle.

Gen 9 findings (agents): the formal types did not match (an "account" was one whole possibility; no record type; a query acts on accounts). RCD-A1 built `RecordFrame` (`recs : Acct → Set (B × O)`), `accountOf R a b`, `Question := B × O → Prop`, `Selection` with `view` (omission) and `admits` (exclusion); reviews found accounts contain no distinctions, `Question` is vacuously any account predicate, and a `Selection` is only a rectangle.

## Present assessment against Version N (2026-12-01)
N was not written against these five meanings and uses none of the five words as defined terms. A tested (not assumed) dictionary:
- N **description** (declared, with a closed candidate list, possibly "nothing") ↔ Gen 9 *occurrence with candidate subjects*. N **interpretation** `Cascade.World` (`ref : description → Option bearer`, `ex`, `val : attribute → bearer → Bool`) ↔ Gen 9's formal account / RCD `funFrame` (`Acct := O → B`), with at most one referent per description.
- Meaning (2): N separates exactly the five things the Owner lists — condition = an attribute value of a bearer in an interpretation; description; report (`Cascade.reportHolds`); warrant = the source's `Cascade.Policy` and, at reply level, supplied premise statuses; attribution = candidate list plus `ref`. See G9R-E-04 for how far this answers "real, reports fallible".
- Meaning (3): in one interpretation, the pair (referent of the report's description, the report). N has no type of such pairs; the family of interpretations carries them jointly, and N proves the family is not recoverable from pooled pairs (`Cascade.Family.pair_field_strict`), which is RCD's `pooled_loses_joint`.
- Meaning (4): closest N object is the `which κ p` question — a qualification `κ` selecting, within each interpretation, which declared descriptions are attended to, answered per description (`Cascade.Answer.WhichCorrect`). It selects descriptions, not bearer–witness pairs. The omission/exclusion split RCD found (`view` vs `admits`) is N's "a qualification inside a question is a parameter, not a filter" (`Cascade.filter_changes_answer`, `Inquiry.Resolution.qualification_not_filter`) versus `Cascade.Family.restrict`.
- Meaning (5): no N declaration is "a selection … selecting for the witness while restricting the candidate bearer". Nearest effects: accepting a strict report restricts the family and thereby the possible referents (`Cascade.Reference.strictA_forces_denotation`); the pinned Cascade 3.0.0 `readAt` (G9R-E-01 candidate 2).
- Meaning (1): **no counterpart**. N has no bearer-indexed object "everything recorded about b"; a formula sees an interpretation only through referents (`Cascade.Reference.unreferred_invisibleA`), and bearers are bare tokens not identified across interpretations (Book I §3.1), so "the account of bearer b across the family" is not even well-posed in N without an identity premise.
My assessment: N realizes meanings 2–4 in substance under other names, leaves 5 as a source question (G9R-E-01), and deliberately does not have 1.

## Residual question and next discriminator
(i) Does the Owner want meaning (1) as an object? A definable candidate over N: for description `d`, the *profile* of `d` = the joint view (referent, attribute values of the referent, truth of each report on `d`); "account of a candidate bearer b" = the restriction of the family to `ref d = some b` read through that view. Lean target: show questions about `d` factor through the profile (`Cascade.Agreement.factors_iff`) — a corollary of `Cascade.Reference.fsemA_local`-type locality — and exhibit the failure when two descriptions are coupled. (ii) The "cycle" (an account containing distinctions whose operation needs accounts) does not arise in N because questions are maps on interpretations, not members of them; whether that dissolves or evades the Owner's concern is for the Owner. (iii) Do not relabel N terms with the Owner's five words without his decision.
