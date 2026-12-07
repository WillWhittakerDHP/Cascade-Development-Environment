---
id: rr92-k0-04-relative-field-sandwich
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.Possible
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.Forced
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.possible_of_mem
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.mem_of_forced
    build: 1.0.1+lean4.36.0
concepts: [possible answer, forced answer, completion-relative reading, answer field, bounds]
relations:
  - depends_on: rr92-k0-03-reading-space
    source: "Lean: possible_of_mem and mem_of_forced are stated over Space.Relative and Space.field"
  - supports: rr92-k0-06-invariance-criterion
    source: "Lean: the proof of Space.invariant_iff (← direction) uses mem_of_forced and possible_of_mem"
---

# Every completion-relative field lies between the forced and the possible answers

Call `a` **possible** when some stratum member `x` and some reading `σ` within the contract at `x`
satisfy the constraints and give `a`; call `a` **forced** when at some stratum member every reading
within the contract there satisfies the constraints and gives `a`. Then for every
completion-relative reading `M`:

`{a | Forced a} ⊆ field M ⊆ {a | Possible a}`.

Both bounds are computed member by member and then pooled over the stratum; neither mentions any
particular reading.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2 — "An answer is **possible** when at some member some
  meaning within the contract satisfies the constraints and gives it, and **forced** when at some
  member every meaning within the contract satisfies the constraints and gives it."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: promotion of two Lean lemmas (`possible_of_mem`, `mem_of_forced`) the Book
  does not state separately into one "sandwich" claim, since it is the structural core of the
  criterion and is citable on its own (cf. Book I §7.3 inner/outer bounds); the definitions of
  Possible/Forced are grouped here rather than in K0-03 because they are only meaningful with this
  claim.
