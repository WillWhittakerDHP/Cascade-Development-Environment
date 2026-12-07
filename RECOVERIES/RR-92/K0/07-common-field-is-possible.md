---
id: rr92-k0-07-common-field-is-possible
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.field_eq_possible
    build: 1.0.1+lean4.36.0
concepts: [invariance criterion, possible answer, answer field]
relations:
  - depends_on: rr92-k0-06-invariance-criterion
    source: "Lean proof of Space.field_eq_possible uses Space.invariant_iff"
  - supports: rr92-k0-19-invariant-verdict
    source: "Lean proof of Space.verdict_of_invariant rewrites with field_eq_possible"
---

# Under invariance the common field is exactly the set of possible answers

If a reading space is invariant, then every completion-relative reading `M` has
`field M = {a | Possible a}`. In particular the common field can be computed without choosing any
reading: by pooling, over stratum members, the answers some reading within the contract realizes.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, Invariance criterion box — "The common field is then the
  set of possible answers".
- Mechanical metadata: declaration name, version, anchor.
- Intellectual content: separated from K0-06 because it is the computational consequence (what the
  answer *is*, not whether one exists) and is what `verdict_of_invariant` rests on.
