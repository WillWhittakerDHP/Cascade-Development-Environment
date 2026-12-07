---
id: rr92-k0-16-circular-faithfulness-unsound
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.SelfFaithful
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.selfFaithful_unsound
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exSelf
    build: 1.0.1+lean4.36.0
concepts: [faithfulness, circular test, stratum, unsound certification]
relations:
  - depends_on: rr92-k0-03-reading-space
    source: "Lean definitions Space.SelfFaithful, Space.Relative"
  - motivates: rr92-k0-25-adequacy-theorem
    source: "Book I §14.3: the potential stratum 'contains what the supplied meaning admits — so faithfulness is never judged on a family the supplied meaning has itself filtered, the circular test of §8.2'"
---

# Judging faithfulness only on the members a reading admits can certify a false field

Call a reading **self-faithful** when it lies within the contract at every member it itself admits.
There is a self-faithful reading that is not completion-relative and whose field differs from the
field of every completion-relative reading. In `exSelf` (members `Bool`, contract and constraint
both requiring the slot `true`, answer = member), the identity reading is outside the contract at
`false`, thereby excludes `false`, passes the circular test, and answers `{true}`; every relative
reading answers `{true, false}`.

Faithfulness must therefore be judged on a stratum fixed independently of the reading.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2 — "whether a reading respects the contract must be judged
  on the stratum, never only on the members the reading itself admits: that circular test can
  certify a false field." Applied in §14.3 ("the circular test of §8.2").
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: individuation; the explanation of the mechanism (an unfaithful reading
  hides its own unfaithfulness by excluding the member where it is unfaithful).
