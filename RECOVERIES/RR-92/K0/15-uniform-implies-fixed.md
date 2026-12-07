---
id: rr92-k0-15-uniform-implies-fixed
kind: finding
grade: argued
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.fixed_factors
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.fixed_relative
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.UniformInvariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.FixedInvariant
    build: 1.0.1+lean4.36.0
concepts: [uniform reading, family-fixed reading, hierarchy of reading standards]
relations:
  - depends_on: rr92-k0-14-uniform-not-fixed
    source: "Book I §8.2, second bullet"
  - refines: rr92-k0-11-fixed-weaker-than-relative
    source: "Book I §8.2: 'Three kinds of reading … are separated by theorems, and each inclusion is strict.'"
  - refines: rr92-k0-13-uniform-weaker-than-relative
    source: "Book I §8.2, same passage"
---

# Invariance over uniform readings (through any observation) implies family-fixed invariance, strictly

For every observation `π`, if all relative readings uniform through `π` give one field, then all
family-fixed readings give one field, since every family-fixed reading is uniform through `π`.
Together with K0-11 and K0-13 this gives the chain
completion-relative invariance ⇒ uniform invariance (any `π`) ⇒ family-fixed invariance,
and the Book states that each inclusion is strict.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, second bullet — "since every family-fixed reading is
  uniform, uniform invariance implies family-fixed invariance in turn"; and "each inclusion is
  strict".
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: giving the Book's unformalized link its own record; noting that it has no
  declaration at 1.0.1.
- Grade note: `argued`. At 1.0.1 no declaration states `UniformInvariant π → FixedInvariant`, and
  the strictness of the lower link is witnessed in the library only degenerately (π = id, via
  `fixedInvariant_not_invariant`). This recovery proves both in `N/ReadingsRecovery.lean`
  (N.md N1, N4, and a non-injective witness N8); that is new support (class N) and does not raise
  this record's grade.
