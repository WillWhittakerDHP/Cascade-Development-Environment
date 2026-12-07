---
id: rr92-k0-14-uniform-not-fixed
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.fixed_factors
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.uniform_not_fixed
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exObs
    build: 1.0.1+lean4.36.0
concepts: [uniform reading, family-fixed reading, observation, one rule varying value]
relations:
  - depends_on: rr92-k0-03-reading-space
    source: "Lean definitions Space.Factors, Space.Fixed"
  - supports: rr92-k0-15-uniform-implies-fixed
    source: "Book I §8.2: 'since every family-fixed reading is uniform, uniform invariance implies family-fixed invariance in turn'"
---

# Family-fixed readings are uniform through every observation; a uniform reading need not be family-fixed

Every constant reading factors through every observation. Conversely, in `exObs` (members are
pairs, the contract ties the slot to the first coordinate) the only relative reading is the first
projection: it is uniform through an observation that forgets the second coordinate (so the
observation is not injective), takes both values, and no family-fixed reading exists.

"Uniform" means one rule evaluated member by member, not one value. The non-injectivity matters:
every reading factors through the identity, so `Factors id` alone would separate nothing.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, second bullet — "A reading **uniform through an
  observation** depends on a member only through what the observation shows of it, as one rule
  evaluated member by member would"; "every family-fixed reading is uniform". The separation
  `uniform_not_fixed` is named in the module doc, not in the Book's map.
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: grouping the inclusion and its strictness; the remark on why a
  non-injective observation is required (module doc).
