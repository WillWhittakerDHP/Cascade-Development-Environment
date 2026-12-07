---
id: rr92-k0-25-adequacy-theorem
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Form.Joint.JInput.SuppliedRelative
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.CRAdequate
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.jVerdict_eq
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.exists_adequate_iff
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.jVerdict_of_adequate
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.stratum_insensitive
    build: 1.0.1+lean4.36.0
concepts: [adequacy, supplied reading, invariance criterion, potential stratum, joint question]
relations:
  - depends_on: rr92-k0-18-shared-verdict-is-invariance
    source: "Lean proof of exists_adequate_iff (→)"
  - depends_on: rr92-k0-19-invariant-verdict
    source: "Lean proof of exists_adequate_iff (←)"
  - depends_on: rr92-k0-10-vacuous-invariance
    source: "Book I §8.2 ('must also ask that the supplied reading be relative'); SuppliedRelative on both sides of exists_adequate_iff"
  - depends_on: rr92-k0-16-circular-faithfulness-unsound
    source: "Book I §14.3 ('the circular test of §8.2')"
  - relates: 2026-12-01-n-oq-joint-adequacy-cost
    source: "Book I technical 09 §9.4 item 15 and that record: the procedure deciding this standard expands slot instances"
---

# Adequacy of a joint verdict: with a relative supplied reading, some verdict is adequate iff the reading space is invariant, and it is the supplied verdict

For a joint question, the supplied verdict is the verdict of the supplied reading in the question's
reading space (`jVerdict_eq`). When the supplied reading is completion-relative, some verdict is
adequate (given by every completion-relative reading) iff the reading space is invariant, and then
the adequate verdict is the supplied verdict. Any stratum between the potential stratum and the
situations meeting the other conditions of admissibility gives the same faithful readings and the
same answer fields (`stratum_insensitive`).

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 14, §14.3, boxed **Adequacy theorem** — "When the supplied reading
  is relative, some verdict is adequate iff the reading space is invariant (the criterion of §8.2),
  and the adequate verdict is the supplied verdict." Book I §8.2 last line: "Chapter 14 applies the
  criterion to the meanings of domain words in joint questions."
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: included as the principal application of the Chapter 8 criterion (the
  Chapter 8 text points to it); bundling `stratum_insensitive` because the Book prints it inside
  the same box. The rest of Chapter 14 (essential instances, needed supply, the procedure) is not
  recovered.
