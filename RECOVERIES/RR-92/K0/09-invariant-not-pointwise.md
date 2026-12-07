---
id: rr92-k0-09-invariant-not-pointwise
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.invariant_not_pointwise
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exThree
    build: 1.0.1+lean4.36.0
concepts: [pointwise contract, pooling over the stratum, invariance criterion, separation]
relations:
  - depends_on: rr92-k0-06-invariance-criterion
    source: "Lean proof uses invariant_iff.mpr"
  - relates: rr92-k0-08-pointwise-contract-suffices
    source: "Book I §8.2: 'Both sides are computed member by member and then pooled over the stratum, so an answer possible at one member may be forced only at another.'"
---

# Invariance does not require a pointwise contract: an open member can realize only answers forced elsewhere

There is an invariant reading space that is not pointwise. Three members on an open contract:
members 0 and 1 are always admitted and answer `yes` and `no` respectively; member 2 is admitted
only when the slot holds and then answers `yes`. Member 2's admission depends on the reading, but
the only answer it can contribute, `yes`, is forced at member 0, so every completion-relative
reading has field `{yes, no}`.

This is the content of "pooling": the criterion is not local to a member.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2 — "so an answer possible at one member may be forced only at
  another"; Remark (pointwise contracts) — "invariance does not need that."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: the example is kept as K0 (not D) because it is a stated limit (the
  separation of pointwise from invariant); the prose description of `exThree`.
