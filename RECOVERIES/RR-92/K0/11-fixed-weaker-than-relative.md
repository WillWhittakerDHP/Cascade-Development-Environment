---
id: rr92-k0-11-fixed-weaker-than-relative
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.FixedInvariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.fixed_relative
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.invariant_fixedInvariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.fixedInvariant_not_invariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exDiffer
    build: 1.0.1+lean4.36.0
concepts: [family-fixed reading, completion-relative reading, invariance, separation]
relations:
  - depends_on: rr92-k0-03-reading-space
    source: "Lean: fixed_relative (a family-fixed reading is relative)"
  - depends_on: rr92-k0-06-invariance-criterion
    source: "Lean: fixedInvariant_not_invariant uses invariant_iff"
---

# Completion-relative invariance strictly implies family-fixed invariance

If all completion-relative readings give one field, then all family-fixed readings (one meaning at
every member) give one field — a family-fixed reading is relative. The converse fails: in
`exDiffer` (two members `true`/`false`, both readings within the contract everywhere, the
constraint at `x` holding exactly when the reading equals `x`, constant answer `()`), each fixed
reading admits exactly one member and gives `{()}`, while the relative reading choosing the *other*
value at each member admits nothing and gives `∅`; `()` is possible and forced nowhere.

So checking only rigid readings can certify an answer that a member-dependent reading of the same
contract overturns — here, even overturns into "no admissible situation".

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2 — "Completion-relative invariance implies invariance over
  family-fixed readings, and not conversely"; and the chapter's *Example* ("Two members, `true` and
  `false`; two meanings…").
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: merging the implication and its strictness into one claim (they form one
  comparison); the Book's worked example is the separating instance and is therefore kept here
  rather than in D.
