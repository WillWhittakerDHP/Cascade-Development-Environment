---
id: rr92-k0-19-invariant-verdict
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.possibleVerdict
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.verdict_of_invariant
    build: 1.0.1+lean4.36.0
concepts: [polar verdict, possible answer, invariance]
relations:
  - depends_on: rr92-k0-07-common-field-is-possible
    source: "Lean proof of verdict_of_invariant"
  - supports: rr92-k0-25-adequacy-theorem
    source: "Lean: Form.Joint.JInput.exists_adequate_iff (←) uses Space.verdict_of_invariant"
---

# Under invariance every relative reading has the verdict of the possible answers

If a reading space with polar answers is invariant, every completion-relative reading's verdict
equals the verdict of the set of possible answers. In particular, whether there is no admissible
situation, a determined answer, or an underdetermined field is the same under every faithful
reading, and is computable from possibility alone.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: module doc of `Cascade.Answer.Readings`, last paragraph — "under invariance every
  relative reading has the verdict of the possible answers (`verdict_of_invariant`), and the three
  cases … are the same under every reading".
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: individuation; the "three cases" characterizations
  (`verdict_noAdmissible_iff`, `verdict_determined_iff`) are put in D as plumbing, their content
  being covered here.
