# B3-A14 — Inquiry equivalence under withdrawal and revision

Book III · Phase A · Cross-book inquiry foundations · Continuing questions from A02, A07, A09 and A10

[Repository README](../../README.md) · [Phase A advice](../../GUIDANCE/PHASE_A.md)

## The open question

**What must two inquiries have in common for them to remain indistinguishable under subsequent inquiry operations, and what is the mathematical content of a representation sufficient for revision?**

Our interest arose in thinking about a persistent bearer whose conditions change. A new observation may create a new record for that same bearer, while withdrawal of an earlier record changes the grounds of inquiry without necessarily changing the bearer or the historical occurrence of that observation. The difficulty is not peculiar to state: the standing of evidence concerning existence, identity or organization can change too. Perhaps Book I needs a richer account of attribution than one sufficient for answering a question at a particular moment.

Consider two inquiries with the same present answers about a condition p. One has a single report r; the other has r and an independent report s. Withdraw r. If no other grounds are available, the first may cease to establish p while the second continues to establish it. A third inquiry may have s only as a derivative of r, and may behave differently from the independently corroborated inquiry. These examples are separating witnesses, not the limits of the subject. We want to understand the positive mathematics of sufficient support, not merely recover the familiar negative result.

## Mathematical tensions

A current answer space, a family of admissible interpretations, a history of assertions, and the grounds on which assertions are admitted need not preserve the same distinctions. What ought to count as the same inquiry if withdrawal, reinstatement, new evidence, correction, changes of interpretation, or changes of question are possible? Some of these operations may have different domains or require supplied correspondences between report identities; an equivalence meaningful for one operation vocabulary may fail for another.

For a surjective presentation q:X→Y and a total deterministic operation f on X, an induced operation on Y exists precisely when equality under q is preserved by f. The elementary criterion is a useful comparison, not an answer to the Cascade question. What are the appropriate rich objects, observations and operations? What becomes of the criterion for partial, relational or supplied operations, including the distinction between unavailable operations and available operations with no admissible outcomes?

Future-answer equivalence and operation-stable refinements already have a mathematical foothold in A09 and A10. Can a representation realizing that equivalence be constructed in a way that illuminates evidence and attribution, rather than merely naming all possible futures? Which kinds of support, shared witnesses, independent corroboration and alternative justifications must survive abstraction? Is any useful finite or compositional representation available under meaningful hypotheses, and what prevents it otherwise? The scope of the operations and questions matters to any proposed minimality.

There may be several appropriate notions of inquiry equivalence, rather than a single canonical one. A result about static inference, historical recoverability or executable revision must be understood at its own scope. The larger implication for Book I is whether adequacy for operations belongs alongside adequacy for present inquiry, and how that distinction relates to the existing candidate–attribution and partition/answer-space mathematics.

## Mathematical setting

The relevant starting points in CascadeResearch include:

- `2026-12-02-b3-pa-e02-withdrawal` (withdrawal, support and reinstatement), `2026-12-02-b3-pa-e07-dependence-among-entries-corroboration` and `2026-12-01-n-oq-per-report-retraction`.
- `2026-12-04-a10-withdrawal-union-distributivity-obstruction`, `2026-12-04-a10-future-equivalence-coarsest-stable-observation`, and `2026-12-04-a09-canonical-future-answer-map`.
- `2026-12-02-summaries-under-revision`, `2026-12-02-b3-pa-d07-sufficient-records-summaries-growth` and the related provenance and observation obligations.

The [A02 return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/599b2a463fcc63cbd3cee33917dac87a3d9702f8/COMMISSIONS/B3-A02/attribution), [A09 return and review](../B3-A09/REVIEW.md), [A10 return and review](../B3-A10/REVIEW.md), and [research source guide](../../RESEARCH/SOURCES.md) provide the earlier mathematics and its qualifications. Relevant ideas from belief revision, truth maintenance, observational equivalence and congruences may illuminate the question, or reveal important mismatches.

The comparison foundation is adopted Cascade 1.0.0 (N-r2), tag v1.0.0, verified ordinary Lean 4.35.0 build; proposed reconstruction is welcome and remains distinct from adoption. This is a focused mathematical inquiry arising within Book III Phase A, even if its natural foundational home proves to be Book I. Its findings may inform A16 without determining that investigation's conclusions.
