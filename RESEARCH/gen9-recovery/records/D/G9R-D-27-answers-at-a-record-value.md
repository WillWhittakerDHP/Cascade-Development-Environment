---
id: G9R-D-27
title: 'Answers at a record value: empty, singleton, conflicting and uniformly inapplicable fibres'
kind: recovered-result
status: resolved-in-N
classification: established-in-N
books: [I]
origin: unclear
origin_date: 2026-11-12
gen9_sources: ["sources/planning/Post_ASI_Pre_Gen9_Plan.md:740-746", "FUTURE_PLANNING.md:33", "sources/planning/FUTURE_PLANNING.md:95"]
recovery_records: [D-48]
n_evidence: [Cascade.Observation.resolves_iff_outcomes, Cascade.Answer.Field.trichotomy, Cascade.Answer.Field.comp, Cascade.Agreement.field_eq_of_image, Cascade.Family.restrict]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/LaterBooks.lean"]
depends_on: []
importance: low
---
## Historical observation (Gen 9)
Same handoff as G9R-D-26. answersAt(b) = {a | ∃ i, r i = b ∧ q(ι i) = a}. Empty = no case at that record value;
singleton = identified answer; for three-valued questions distinguish a family varying between true and false from
one where the question is undefined in every compatible case. Prove `Determines` ⇔ all sections are subsingletons;
for a coarsening π ∘ rFine the answers at coarse value b are the union of answers at the fine values over b; pair
coverage preserves all sections. Proof plan only.

## Present assessment against Version N (2026-12-01)
Established. The section at b is `Field (restrict Γ fun m => obs m = b) q`. Its three cases are
`Field.trichotomy`. "Determines ⇔ subsingleton sections" is `resolves_iff_outcomes`, word for word. The undefined
case is N's *inapplicable*, which is an answer (Book I §2.2), so a section {inapplicable} is a singleton and a
section {yes, no} is not. Pair coverage is the trace law `Field.comp` with `field_eq_of_image`.

The coarsening lemma was not found in N and is proved in this recovery:
`Gen9Recovery.LaterBooks.field_coarse_iff : a ∈ Field (restrict Γ fun m => π (fine m) = b) q ↔ ∃ o, π o = b ∧ a ∈ Field (restrict Γ fun m => fine m = o) q`
(no axioms).

## Residual question and next discriminator
None of substance. If the coarsening lemma is wanted in N it is a three-line addition beside `resolves_iff_outcomes`.
