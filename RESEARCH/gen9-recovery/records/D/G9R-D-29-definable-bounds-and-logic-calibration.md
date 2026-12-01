---
id: G9R-D-29
title: 'Tightest definable bounds on a target; constructive strength of answer keys; checked sentence synthesis'
kind: opportunity
status: open
classification: needs-new-construction
books: [I]
origin: unclear
origin_date: 2026-11-12
gen9_sources: ["sources/planning/Post_ASI_Pre_Gen9_Plan.md:786-811", "FUTURE_PLANNING.md:39", "sources/planning/FUTURE_PLANNING.md:100-102"]
recovery_records: [D-53, D-54]
n_evidence: [Cascade.Approximation.field_attained, Cascade.Approximation.settled_iff, Cascade.Family.hull_gc, Cascade.Language.Table.sat_canon_iff, Cascade.Language.Ghost.no_defining_sentence, Cascade.Language.extremal_decision, Cascade.Observation.resolves_iff_factor]
recovery_lean: []
depends_on: []
importance: low
---
## Historical observation (Gen 9)
Same handoff as G9R-D-26, over Cascade 3.0.0's `RecordingModel`.
(1) On a listed carrier a profile is the set of satisfied requirements (reading, case) for the truth and
non-falsity readings, ordered by a transfer preorder. With L = requirements some sentence satisfies and
B = requirements every sentence satisfies, claim: definable profiles are exactly the upward-closed Q with
B ⊆ Q ⊆ L; the greatest definable profile inside a target P and the least containing it are given by an interior
and a closure. Test on `monoValB`.
(2) Prove `BackwardSchema ↔ (excluded middle ∧ unique choice)`; keep the weak-excluded-middle theorem for the
Unit/Bool restriction.
(3) Guard the synthesis `defW` with the decision `defDec`: prove the checked result is present iff the target is
definable and a returned formula is closed and denotes the target.
Proof plans only.

## Present assessment against Version N (2026-12-01)
(1) is not in N. N's bounds are on a family (`field_attained`, `settled_iff`: the pair of fields is exact
information) and its hull is a Galois connection between families of sets and intervals (`hull_gc`). Bounding a
target by *definable* sets is a different object. N's nearest material is the canonical query
(`sat_canon_iff`: a visible finite table is defined up to homomorphism by one positive existential sentence), the
negative `Ghost.no_defining_sentence`, and the statement in §16.3 that the general preservation theorem is not
proved.
(2) N does not calibrate its logic; its factorisation theorems use choice. Nothing in N or in a planned later book
depends on the calibration.
(3) `defW` and `defDec` are not N objects; N says its canonical query is "a sentence, not a procedure". Superseded
as stated.

## Residual question and next discriminator
Target over N: for a finite listed family of visible tables, is a set of members defined by a positive existential
sentence iff it is upward closed under homomorphism? If so the tightest definable bounds of a target are its upward
interior and upward closure, and a checked synthesis is the disjunction of canonical queries of the minimal
members. This would be a finite preservation theorem for N's semantics, in which homomorphic equivalence is
strictly finer than sentence agreement, so visibility hypotheses will be needed. The two-reading side conditions
B ⊆ Q ⊆ L need restating with N's three answer conditions.
