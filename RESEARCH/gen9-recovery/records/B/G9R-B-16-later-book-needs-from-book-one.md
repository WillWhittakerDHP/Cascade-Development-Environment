---
id: G9R-B-16
title: What Book I cases needed and Book I declared outside scope — quantities, accumulation, condition-indexed records, features under intervention, order, tolerance
kind: later-book-intention
status: deferred
classification: later-book
books: [III, IV, VI]
origin: Steward
origin_date: 2026-11-18
gen9_sources: ["work/1March04/deliverables/BOOK_I_HANDOFF.md:35-58", "work/1March04/STEWARD_ACCOUNT.md:50-56", "work/1March04/deliverables/BOOK_I_CANDIDATE.md:42-45,119-124", "work/1March06/STEWARD_ACCOUNT.md:119-128", "work/1March09/placement/staged/CROSS_BOOK_MAP.md:64-94", "work/1March04/review/REVIEW_STAGE2.md:29,44,129-144"]
recovery_records: [B-33, B-16, B-34]
n_evidence: [Cascade.Family.expand_all_questions_iff, Cascade.Observation.Resolves, Cascade.Family.interval_exact, Cascade.Bracket.Mono]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/NecessaryObservations.lean", "RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Steward handoffs, confirmed by evaluations and the cross-book map. Needed by cases and not representable in Gen 9's Book I, each with its first failing clause: (1) time-integrated quantities (volume = rate × time, dose) — "A later book needs a quantity and law layer"; (2) aggregates, averages, flow magnitudes; (3) interventions on bearer features and operating conditions, the counterfactual reading of a contrast; (4) position and geometry; (5) temporal or installation order; "no order of records is represented"; (6) toleranced likeness (exact equality only); (7) deontic questions and queries with no stated threshold; (8) provenance tags; (9) reverse routes under a changed physical state; (10) account-dependent law domain. Within Book I, premise slots were named: a record qualifies the state under *its* observation condition and carrying it elsewhere needs a persistence premise (`transfer_of_persistence`); persistence over a set of conditions does not settle onset (`persistence_on_not_onset`); range readings — for monotone `g` a threshold verdict is Entailed above the range, Excluded below, Mixed when the range straddles; reading a tolerance band as its nominal value overstates (`nominal_vs_range`). Paired contrast: under homogeneity (outcome a function of the feature pair) and alike-ness on the other features, a contrast locates the difference in the tested feature; if the tested feature *is* the outcome, homogeneity is trivially true. Cross-book routing in the source: state-dependent questions "reopen when Book III opens"; law warrants (e.g. conservation) are Book VI; readout versus conserving junction is Book IV.

## Present assessment against Version N (2026-12-01)
N's own negative list (Book I §16.3; Book II Scope and limits) agrees item for item: no state and change, no identity over time, no quantities, units, tolerances or probabilities, no causal law. (8) alone has moved: provenance is in N (G9R-B-15). None of this is owed by Books I–II.
Three Gen 9 results are nevertheless already N corollaries and need not wait:
* persistence as a premise slot — N's remark in §4.4: pairing each member with successors under a transition contract is an expansion, conservative iff every member has a successor (`expand_all_questions_iff`);
* range readings — a reading known only to an interval is a family that is an interval; a monotone threshold question is decided at the two ends (the bracket theorem; for sets `Cascade.Family.interval_exact`). Stating it for an ordered quantity is the first theorem a quantity layer would want, and the bracket theorem is order-generic (`Cascade.Bracket.Mono`);
* paired contrast — homogeneity is "the feature tuple resolves the outcome" (`Cascade.Observation.Resolves`), and "the contrast locates the difference in the tested feature" is the lead's `witness_differs` in `NecessaryObservations.lean`; the triviality limit is "a restating observation".

## Residual question and next discriminator
For the later books, in dependency order as Gen 9's cases suggest: quantities with interval readings (first target: the threshold trichotomy for a monotone law over an interval family, via the bracket theorem); accumulation (rate × time) needs state/time first; interventions on features (G9R-B-10). The trigger for magnitudes "fired" at Gen 9's CP03 (three of five fresh cases); that is evidence about priority, not an obligation on N.
