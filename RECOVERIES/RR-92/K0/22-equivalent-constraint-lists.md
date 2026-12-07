---
id: rr92-k0-22-equivalent-constraint-lists
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Form.Joint.JInput.ConsEquiv
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.crSpace
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.crSpace_agreeOn
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.jVerdict_repackage
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.suppliedRelative_repackage
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.crInvariant_repackage
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.crAdequate_repackage
    build: 1.0.1+lean4.36.0
concepts: [representation independence, constraint list, reading space of a joint question, adequacy, faithfulness]
relations:
  - depends_on: rr92-k0-20-agreement-on-stratum
    source: "Lean: the four *_repackage theorems are proved from crSpace_agreeOn with AgreeOn lemmas"
  - supports: rr92-k0-23-response-invariance
    source: "Lean: slotAdequacy_repackage uses crSpace_agreeOn and suppliedRelative_repackage"
---

# Semantically equivalent constraint lists give reading spaces that agree on their stratum, hence the same verdict, faithfulness, invariance and adequate verdicts

For a joint question, call two constraint lists **equivalent** when, at every situation meeting the
other conditions of admissibility (`Frame`), they hold together under every reading of the slot
instances. Then the reading spaces of the question under the two lists agree on their stratum
(same potential stratum, same essential instances and contract conditions, same constraints, same
answers), and consequently the two inputs have the same supplied (joint) verdict, the same
faithfulness of the supplied reading, the same completion-relative invariance, and the same
adequate verdicts.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 14, §14.4 Representation independence — "Two constraint lists are
  **equivalent** when they hold together under every reading of the slot instances at every
  situation meeting the other conditions of admissibility."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: grouping `crSpace_agreeOn` with its four consequences as one claim — this is
  where the Chapter 8 congruence (K0-20) is applied; the record stops at the semantic standard
  (procedure response is K0-23).
