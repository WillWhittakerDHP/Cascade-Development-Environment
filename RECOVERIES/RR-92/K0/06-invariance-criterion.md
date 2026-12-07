---
id: rr92-k0-06-invariance-criterion
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.Invariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.invariant_iff
    build: 1.0.1+lean4.36.0
concepts: [invariance criterion, completion-relative reading, possible answer, forced answer, open parameter, meaning supply]
relations:
  - depends_on: rr92-k0-04-relative-field-sandwich
    source: "Lean proof of Space.invariant_iff"
  - depends_on: rr92-k0-05-contested-answer
    source: "Lean proof of Space.invariant_iff"
  - motivates: rr92-k0-25-adequacy-theorem
    source: "Book I §14.3 Adequacy theorem: 'some verdict is adequate iff the reading space is invariant (the criterion of §8.2)'; Lean: Form.Joint.JInput.slotAdequacy checks the criterion via possibleB_iff/forcedB_iff"
---

# Invariance criterion: all completion-relative readings give one field iff every possible answer is forced

In any reading space, the following are equivalent:

1. every two completion-relative readings have the same answer field (`Invariant`);
2. every possible answer is forced at some stratum member.

Possibility and forcing are each decided member by member and pooled over the stratum, so the
criterion compares two pools; an answer may be possible at one member and forced only at another.
No assumption on the types, the stratum or the contract is needed (finiteness, decidability,
nonemptiness are all absent).

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, the boxed **Invariance criterion** — "All
  completion-relative readings give one answer field iff every possible answer is forced."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: the record is the Book's central theorem as stated; individuation keeps
  "the common field is the set of possible answers" (K0-07) and "contested" (K0-05) as separate
  records, although the Book prints them in one box, because each is cited separately downstream;
  the remark about absent hypotheses is a reading of the Lean statement. Its identification with
  the RR-06 fixed-image forcing criterion (`2026-12-04-b2a-supply-field-forcing`) is new (K1-05,
  N7) and is not asserted here.
