---
id: rr92-k0-01-missing-meaning-not-union
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Supply.missing_not_union
    build: 1.0.1+lean4.36.0
concepts: [meaning supply, open parameter, union reading, underdetermination, answer field]
relations:
  - motivates: rr92-k0-03-reading-space
    source: "Book I §8.1: 'A meaning is therefore treated as a parameter with its own space of readings' follows the two §8.1 facts"
---

# Reading a missing meaning as the union of its meanings can manufacture underdetermination

There is a family and a slot with two possible meanings such that, under each supplied meaning
separately, the question is **determined** on the family, while on the union reading — the
family of (meaning, situation) pairs, answering under the paired meaning — the question is
**underdetermined**. Concretely: one situation (`Unit`), meanings `σ : Bool`, question value `σ`;
each `σ` gives a nonempty family on which every member answers `σ`, while over `Bool × Unit` the
answers `true` and `false` both occur.

So "the meaning is missing" cannot be represented by pooling its candidate meanings into one
family without changing the verdict: the pooled verdict is not any supplied meaning's verdict.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.1 "A missing meaning is not a value" — "Reading a missing
  meaning as the union of its possible meanings manufactures underdetermination, although every
  supplied meaning might determine the answer."
- Mechanical metadata: declaration name, build, version, Book anchor.
- Intellectual content: individuation as a record separate from the reading-space machinery (it is
  the motivating impossibility, stated in `Cascade.Supply`, not `Readings`); the statement in terms
  of the pooled family `Bool × Unit`; the significance sentence. A relation to
  `2026-12-04-a07-expanded-supply` is proposed in K1.md (K1-07), not here, because no existing
  source states it.
- Grade note: the Lean states the existence instance exactly as written above (`Field.Determined`
  requires nonemptiness, so "determined" is not vacuous). The general slogan "a missing meaning is
  not a value" is interpretation, carried by the Book.
