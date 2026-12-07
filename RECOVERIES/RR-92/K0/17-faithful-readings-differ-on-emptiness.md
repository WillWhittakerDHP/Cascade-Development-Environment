---
id: rr92-k0-17-faithful-readings-differ-on-emptiness
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.exEmpty
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exShift_differ
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exShift
    build: 1.0.1+lean4.36.0
concepts: [completion-relative reading, empty family, no admissible situation, answer field]
relations:
  - relates: rr92-k0-11-fixed-weaker-than-relative
    source: "Lean: exEmpty and fixedInvariant_not_invariant are both stated over exDiffer"
  - motivates: rr92-k0-06-invariance-criterion
    source: "Module doc of Cascade.Answer.Readings, 'Inclusions and separations', last bullet"
---

# Two contract-faithful readings of one space can disagree even on whether anything is admissible

In one reading space (`exDiffer`) one completion-relative reading gives an empty family while
another gives a nonempty one; in another (`exShift`: the constraint requires the slot, the answer is
the member) two completion-relative readings give nonempty families with disjoint fields `{true}`
and `{false}`. So the reading of an open parameter can move the verdict between *no admissible
situation* and an answer, and between two determined answers.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2 *Example* — "The completion-relative reading that chooses at
  each member the other meaning admits none, and gives the empty field". `exShift_differ` is named
  only in the module doc ("two nonempty families with different possible answers").
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: merging two examples into one stated limit ("readings can change emptiness
  and determined answers"); they are not in D because together they state the range of
  disagreement that the criterion rules out.
