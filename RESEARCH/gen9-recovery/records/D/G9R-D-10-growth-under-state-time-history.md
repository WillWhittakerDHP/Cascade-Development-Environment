---
id: G9R-D-10
title: 'Growth of the account under state, time and history; which correlations a summary must keep'
kind: open-question
status: open
classification: genuine-opportunity
books: [III]
origin: Owner
origin_date: 2026-11-19
gen9_sources: ["CURRENT.md:240", "commissions/2March08/inputs/Gen9_Hypothesis_Intake_v12.md:22-40"]
recovery_records: [D-12, D-50, B-07, C-46, E-65]
n_evidence: [Cascade.TreeFamily.Tree.feasibleAt_of_consistent, Cascade.Sufficiency.SuffOn, Cascade.Sufficiency.updated_field_recoverable_iff, Cascade.Decomposition.headsCost_le]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: [G9R-D-07, G9R-D-09]
importance: medium
---
## Historical observation (Gen 9)
Will (intake D): "I'm a little afraid that we might see a trend that expanding the account of state, time, and
history in Book III may have propositional or even exponential growth". Queue form: does adding state, time and
history multiply independent propositions, compatible configurations or histories; which correlations must a
query-relative summary retain. Advisor test (not Will's): find a separating pair of histories whose proposed summary
agrees while a consequential query differs. Untested; "not a proved compression result".

## Present assessment against Version N (2026-12-01)
N confirms the concern is real and locates it. Joint enumeration is worst-case exponential and N says so
(technical/09 §9.1); cyclic coupling and the cost of coupled families are its open questions 9 and 10. Growth is
avoided where the family is tree-structured: local consistency on tree edges gives global consistency
(`feasibleAt_of_consistent`), and a coupled chain's backward pass is bounded by Σ|fᵢ|·|fᵢ₊₁|
(`Cascade.Decomposition.headsCost_le`, a bound on the cost formula). A history with a one-step contract is a chain,
so the favourable case applies when the contract couples only adjacent stages and the question reads one stage.

The summary question has exact N tools: `SuffOn` and, under arriving evidence, `updated_field_recoverable_iff`. The
Advisor's separating-pair test is the negation of `SuffOn`. Over repeated commands the lead's `SuffAlong` and
`suffAlong_iff_refines` give the coarsest adequate summary.

## Residual question and next discriminator
State the family of n-step histories as an N tree family (a path) and show field computation at one stage costs
Σ over adjacent stages, not the product. Then find the first Book III feature that breaks the chain shape: a
constraint relating non-adjacent stages (persistence since an earlier observation), or a question reading two
stages (onset). Those are where the correlations a summary must keep are forced.
