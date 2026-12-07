---
id: rr92-k0-03-reading-space
kind: note
grade: argued
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.family
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.field
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.field_mem_iff
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.Relative
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.Fixed
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.Factors
    build: 1.0.1+lean4.36.0
concepts: [reading space, stratum, contract, completion-relative reading, family-fixed reading, uniform reading, open parameter]
relations:
  - depends_on: rr92-k0-01-missing-meaning-not-union
    source: "Book I §8.1"
  - depends_on: rr92-k0-02-meaning-supply-not-restriction
    source: "Book I §8.1"
---

# Reading spaces: a stratum, a contract, constraints and answers, read member by member

A **reading space** `Space X Sig A` over members `X`, readings (candidate meanings) `Sig` and
answers `A` consists of: a **stratum** `base : X → Prop` (the members on which readings are judged);
a **contract** condition `within x σ`; a **constraint** condition `cons x σ` (the premises that use
the word hold at `x` under `σ`); and an answer `ans x σ`. A **reading** is a function `M : X → Sig`
and may differ from member to member. Its family is `{x | base x ∧ cons x (M x)}` and its field is
`{a | ∃ x, base x ∧ cons x (M x) ∧ ans x (M x) = a}` (`field_mem_iff`). Three classes of readings
are distinguished:

- **completion-relative** (`Relative M`): `within x (M x)` at every stratum member;
- **family-fixed** (`Fixed σ`): the constant reading `σ` is within the contract at every stratum
  member;
- **uniform through an observation `π`** (`Factors π M`): `M = g ∘ π` for some `g`.

The claim of this record: these definitions carry exactly the vocabulary of Book I §8.1–8.2
("stratum", "within the contract", "constraints", "completion-relative", "family-fixed", "uniform
through an observation"), and admission is decided by the constraints alone — the contract
condition enters only through which readings count, never through the family of a given reading.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.1 last paragraph — "A **reading space** has a **stratum** of
  members on which readings are judged"; §8.2 first paragraph — "A **completion-relative reading**
  chooses, for each member of the stratum, a meaning within that member's contract".
- Mechanical metadata: declaration names, version, anchors.
- Intellectual content: the decision to give the *concept* its own record (the Book uses it across
  §8 and Ch. 14 without a single theorem about it); grouping the three reading classes here; the
  observation that `family M` does not consult `within` (a consequence of the definition, and the
  root of K0-16 on circular faithfulness).
- Grade note: `argued` — a correspondence between Book vocabulary and Lean definitions is an
  interpretation, not a theorem.
