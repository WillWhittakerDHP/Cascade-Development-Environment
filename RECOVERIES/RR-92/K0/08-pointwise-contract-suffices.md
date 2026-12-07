---
id: rr92-k0-08-pointwise-contract-suffices
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.Pointwise
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.pointwise_forced
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.pointwise_invariant
    build: 1.0.1+lean4.36.0
concepts: [pointwise contract, invariance criterion, sufficient condition]
relations:
  - depends_on: rr92-k0-06-invariance-criterion
    source: "Lean: pointwise_invariant := invariant_iff.mpr (pointwise_forced hp)"
  - relates: rr92-k0-09-invariant-not-pointwise
    source: "Book I §8.2 Remark (pointwise contracts): 'invariance does not need that'"
---

# A pointwise contract makes every space invariant

Call a reading space **pointwise** when, at every stratum member, any two readings within the
contract agree on whether the constraints hold and, where they hold, on the answer. A pointwise
space satisfies the criterion (every possible answer is forced, at the very member where it is
possible) and is therefore invariant.

Pointwiseness is a condition on the contract, not a kind of reading.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, *Remark (pointwise contracts)* — "When any two meanings
  within the contract agree at each member on the constraints and the answer — a condition on the
  contract, not a kind of reading — every reading is invariant".
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: grouping `Pointwise`, `pointwise_forced`, `pointwise_invariant` into one
  claim; noting that forcing happens at the same member (the proof's content).
