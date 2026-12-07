---
id: rr92-k0-13-uniform-weaker-than-relative
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.UniformInvariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.invariant_uniformInvariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.uniformInvariant_not_invariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exHidden
    build: 1.0.1+lean4.36.0
concepts: [uniform reading, observation, completion-relative reading, conservative refusal, separation]
relations:
  - depends_on: rr92-k0-03-reading-space
    source: "Lean definitions Space.Factors, Space.UniformInvariant"
  - depends_on: rr92-k0-06-invariance-criterion
    source: "Lean: uniformInvariant_not_invariant uses invariant_iff"
---

# Completion-relative invariance strictly implies invariance over readings uniform through an observation

For every observation `π`, if all completion-relative readings give one field then so do all
relative readings that depend on a member only through `π`. The converse fails: in `exHidden`
(members are pairs (observable, hidden), the constraint ties the slot to the hidden coordinate,
constant answer), every reading uniform through the observable coordinate gives `{()}`, but a
non-uniform relative reading (the negated hidden bit) empties the family.

Consequence: a refusal under the completion-relative standard is **conservative** — it does not
show that no single rule, evaluated member by member through what it can observe, could answer.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, second bullet — "Completion-relative invariance implies
  invariance over uniform readings; that fails to imply completion-relative invariance".
  Conservativity: module doc of `Cascade.Answer.Readings` ("refusing under the completion-relative
  standard is then conservative, not a proof that no uniform rule could answer").
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: merging implication and strictness; carrying the conservativity reading
  (module doc) into the record as significance.
