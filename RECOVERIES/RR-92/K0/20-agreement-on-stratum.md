---
id: rr92-k0-20-agreement-on-stratum
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.AgreeOn
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.AgreeOn.relative_iff
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.AgreeOn.field_eq
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.AgreeOn.invariant_iff
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.AgreeOn.verdict_eq
    build: 1.0.1+lean4.36.0
concepts: [agreement on the stratum, representation independence, reading space, invariance]
relations:
  - depends_on: rr92-k0-03-reading-space
    source: "Lean definition Space.AgreeOn"
  - supports: rr92-k0-22-equivalent-constraint-lists
    source: "Lean: suppliedRelative_repackage, crInvariant_repackage, crAdequate_repackage, jVerdict_repackage use AgreeOn.relative_iff / invariant_iff / verdict_eq"
  - supports: rr92-k0-24-off-needed-supply-immaterial
    source: "Lean: supply_congr returns an AgreeOn"
---

# Reading spaces that agree on their stratum have the same relative readings, fields, invariance and verdicts

Say two reading spaces over the same members, readings and answers **agree on their stratum** when
they have the same stratum and, at every stratum member and every reading, the same contract
condition, the same constraint condition and the same answer. Then: a reading is
completion-relative in one iff in the other; every reading has the same field in both; one is
invariant iff the other is; and (for polar answers) every reading has the same verdict in both.
What a space does off its stratum is never consulted.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 14, §14.4 Representation independence — "equivalent lists have
  reading spaces that agree on their stratum, hence the same supplied verdict, the same
  faithfulness, the same invariance and the same adequate verdicts." Lean docstring of `AgreeOn`:
  "What they do off the stratum is never consulted."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: grouping the four `AgreeOn` lemmas of the `Readings` module into one
  congruence claim (each alone is routine; together they state that the stratum is the *whole*
  domain of relevance of a reading space); the two `AgreeOn` lemmas proved in `Form.JointPotential`
  are kept separate (K0-21) because they concern the criterion's two sides rather than its outcome.
