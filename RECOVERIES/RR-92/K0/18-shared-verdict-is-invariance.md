---
id: rr92-k0-18-shared-verdict-is-invariance
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.verdict
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.field_eq_of_verdict_eq
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.invariant_of_verdicts
    build: 1.0.1+lean4.36.0
concepts: [polar verdict, answer field, invariance, adequacy]
relations:
  - depends_on: rr92-k0-06-invariance-criterion
    source: "Lean: invariant_of_verdicts concludes Space.Invariant"
  - supports: rr92-k0-25-adequacy-theorem
    source: "Lean: Form.Joint.JInput.exists_adequate_iff (→) is proved by Space.invariant_of_verdicts"
---

# For polar answers, a verdict shared by every relative reading is invariance

For polar answers (yes / no / inapplicable), the verdict of a field — no admissible situation,
determined `a`, or underdetermined with its possible-answer set — determines the field
(`Verdict.ofPoss` forgets nothing). Hence if every completion-relative reading has one and the same
verdict, the reading space is invariant. "Adequacy of a verdict" and "invariance of the field"
therefore coincide for polar questions.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: module doc of `Cascade.Answer.Readings`, §"The exact criterion" — "A verdict shared
  by every relative reading is invariance (`invariant_of_verdicts`), since a polar verdict
  determines its field (`field_eq_of_verdict_eq`)." Book I §14.3 Adequacy theorem uses it.
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: merging the injectivity lemma with its consequence (the lemma alone is
  plumbing about `Verdict.ofPoss`); scope kept to reading spaces, not polar verdicts in general.
