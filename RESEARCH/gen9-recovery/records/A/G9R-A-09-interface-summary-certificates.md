---
id: G9R-A-09
title: Local summaries that certify answers across unenumerated completions; boundary certificate; failure modes
kind: recovered-result
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: Governor
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest06/basis/governor/BEARER_STRATEGY_TESTS.md:102-108", "series/MathTest/MathTest06/MathTest06.lean:479-506", "commissions/MathTest07/basis/returns/MathTest06/STEWARD_ACCOUNT.md:95-110", "commissions/MathTest07/basis/MATHTEST06_ASSESSMENT.md:8,13-17"]
recovery_records: [E03, F01, F05, J03]
n_evidence: [Cascade.Language.Completions.sandwich, Form.Pres.Open.Cut.amalg, Form.Pres.Open.Cut.field_inside_route, Form.Pres.ask_glue_reuse, Cascade.Standin.Summary.summary_exact, Cascade.Excursion.Correlated.union_not_exact, Cascade.Listed.oneSided_not_verdict, Cascade.Approximation.evalBounds_sound, Cascade.Family.hull_not_complete]
recovery_lean: []
depends_on: [G9R-A-01]
importance: high
---
## Historical observation (Gen 9)
Governor (2026-11-16): "Can a local interface summary certify an answer across admissible completions, including concealed or replaced members, while preserving the correlations a later observation needs?" The Governor noted that the interval trichotomy needs an interval hypothesis that a correlated family need not satisfy, and judged the missing piece to be "an evidence-to-summary construction and its guarantee".
Steward (MathTest06). `ExitsAt U R D := ∀ a b, a ∈ U → R a b → b ∉ U → b = D`. If `ExitsAt`, `s ∈ U`, `b ∉ U` and `R* s b` then `R* s D` (first exit). Family form `drain_entailed`: for organizations varying over a nonempty family with a subject that may vary with the organization, `ExitsAt` plus liveness (the subject reaches something outside `U`) entails reach to `D`. Liveness is a separate premise; an untraced exit defeats the certificate.
A rule-based six-fact summary agreed with the exact joint family on 32 settings. Governor probes then showed: (1) with extra evidence the exact status is entailed while the summary says mixed; (2) with an empty middle set the exact status is inconsistent while the summary can say entailed; (3) the reroute test could not check preservation of an older record's subject.

## Present assessment against Version N (2026-12-01)
The capability the Governor asked for is what N's Chapter 13 delivers for route questions: the verdict over all completions of a partial presentation, with unboundedly many undeclared leaves, from two evaluations (`Cascade.Language.Completions.sandwich`); amalgamation derived for sealed cuts and inside route fields through the enriched interface (`Form.Pres.Open.Cut.amalg`, `field_inside_route`); the unknown-interior summary of a route stand-in (`Cascade.Standin.Summary.summary_exact`). Both Governor failure modes are theorems or stated limits in N: a superset's answer is only one-sided and may not be upgraded on an empty family (`Cascade.Listed.oneSided_not_verdict`, `Approximation.evalBounds_sound` never hides inconsistency), a stored answer is reusable only when the global consistency checks are unchanged (`Form.Pres.ask_glue_reuse`, Book I §13.5), and summaries of a correlated family do not combine (`Excursion.Correlated.union_not_exact`, `Family.hull_not_complete`).
Not in N: the first-exit certificate as stated. N's nearest notion is a referent whose boundary is claimed closed (`closedB`, licensing) and the sealed split; N has no theorem "all exits of a region lead to D, and the subject leaves, so the subject reaches D" with the subject itself varying over the family. It is a short conservative lemma.
The "evidence-to-summary construction" remains outside N by N's own convention (a family is declared).

## Residual question and next discriminator
1. Lean target over N: first-exit lemma on `Cascade.Excursion` vocabulary (a region `In` whose only out-steps go to one vertex `D`), and its presentation form: a closed referent with exactly one licensed outgoing `possible` connection, plus a known connection leaving it, determines *yes* for "some leaf of it reaches D".
2. Longitudinal reuse (Governor probe 3) is untreated in both generations: see G9R-A-11.
3. Necessary reuse conditions are N's own open question (technical/09 §9.4 item 6); Gen 9's probes (1) and (2) are ready-made adverse tests for any proposed condition.
